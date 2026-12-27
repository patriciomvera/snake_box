import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1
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
private def s37406 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3547567) (lf 6125039693076896153626) (lf 57349)) (node (lf 30239321546787) (lf 136347495645195) (lf 30239321546787) (lf 30239321546787)) (node (lf 1613893) (lf 1116987273641672748) (lf 1613893) (lf 1613893)) (node (lf 135805726941383) (lf 6051162634893771505672) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 9740205152082650513412) (lf 3162479) (lf 8781397866791225835556) (lf 9740205152082650513412)) (node (lf 26941055131685) (lf 136350985551916) (lf 26941055131685) (lf 26941055131685)) (node (lf 57729259970569) (lf 9150666024534118629430) (lf 57729259970569) (lf 57729259970569)) (node (lf 13503521126143666995246) (lf 7010528434717234380808) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 9731940489) (lf 16644104312) (lf 7453277332776530870314) (lf 9731940489)) (node (lf 91882494649641645491159056) (lf 16643981402) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 7449747535) (lf 1080989262411497536) (lf 7449747535) (lf 7449747535)) (node (lf 2040055) (lf 7969687071156861091852) (lf 2040055) (lf 2040055))) (node (node (lf 18143888236557) (lf 100064618348598) (lf 7674737355146901635140) (lf 18143888236557)) (node (lf 16644513974) (lf 128649974513704) (lf 16644513974) (lf 16644513974)) (node (lf 136354006204616) (lf 9150666050922397696102) (lf 136354006204616) (lf 136354006204616)) (node (lf 3326229) (lf 7453232284685629177876) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1204357) (lf 3293515) (lf 7231916395095520575514) (lf 1204357)) (node (lf 8486322024707295297670) (lf 1117021358502264839) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 117111747322053) (lf 128649974513716) (lf 117111747322053) (lf 117111747322053)) (node (lf 62129454243881) (lf 7231790284410349322248) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1663115) (lf 3473785) (lf 7969822192339821985828) (lf 1663115)) (node (lf 103915460059277) (lf 12214517814) (lf 103915460059277) (lf 103915460059277)) (node (lf 972891882211819716) (lf 7822338323837052616762) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1974385) (lf 7969822176946659196936) (lf 1974385) (lf 1974385))) (node (node (lf 1812127763) (lf 9328558120) (lf 972870984980430890) (lf 1812127763)) (node (lf 12282388627) (lf 7527109337371195686940) (lf 12282388627) (lf 12282388627)) (node (lf 132505178579089) (lf 8855392028460266979400) (lf 132505178579089) (lf 132505178579089)) (node (lf 1121531563521802424) (lf 7305658327697637818380) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 8117288054694580748428) (lf 1116994971498381370) (lf 8781623065464292442182) (lf 8117288054694580748428)) (node (lf 105015911276699) (lf 1117009263874179112) (lf 105015911276699) (lf 105015911276699)) (node (lf 1777873) (lf 1103496267310956556) (lf 1777873) (lf 1777873)) (node (lf 3211553) (lf 7674755343157132083220) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1409359877) (lf 3359063) (lf 7305649331493499338784) (lf 1409359877)) (node (lf 57727112224777) (lf 10469720092) (lf 57727112224777) (lf 57727112224777)) (node (lf 1630279) (lf 125351037190196) (lf 1630279) (lf 1630279)) (node (lf 108807751456828358694338600) (lf 7010456377123196321800) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 112711552966797) (lf 327691) (lf 7010528451209908797478) (lf 112711552966797)) (node (lf 3288719403) (lf 15301640256) (lf 3288719403) (lf 3288719403)) (node (lf 128656552321162) (lf 1026930672914726976) (lf 128656552321162) (lf 128656552321162)) (node (lf 132507124990128) (lf 972852293282758664) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 117108525670547) (lf 94567060209708) (lf 1071953475720249392) (lf 117108525670547)) (node (lf 93696104730989123407855654) (lf 9150638988642703196188) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48933972254741) (lf 8855473093253559795784) (lf 48933972254741) (lf 48933972254741)) (node (lf 3162371) (lf 7674728317161321299980) (lf 3162371) (lf 3162371))) (node (node (lf 10805813393) (lf 128652189450304) (lf 10805813393) (lf 10805813393)) (node (lf 34638576148527) (lf 1080958476085526572) (lf 34638576148527) (lf 34638576148527)) (node (lf 15504007331) (lf 1103473179177041956) (lf 15504007331) (lf 15504007331)) (node (lf 3195179) (lf 7305631311597431685142) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13221666949) (lf 3424613) (lf 7674728328156437577760) (lf 13221666949)) (node (lf 90068884532267569981440010) (lf 15301640232) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1646665) (lf 100061598449718) (lf 1646665) (lf 1646665)) (node (lf 1071986469458493610) (lf 7674584199774221926408) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1187975) (lf 14228185172) (lf 7453340380972290916390) (lf 1187975)) (node (lf 16040452267) (lf 126457528238156) (lf 16040452267) (lf 16040452267)) (node (lf 121509793849485) (lf 1053958868151468096) (lf 121509793849485) (lf 121509793849485)) (node (lf 2023635) (lf 7969660049559096819724) (lf 2023635) (lf 2023635))) (node (node (lf 10134634630) (lf 9060220980) (lf 7969903268128231079992) (lf 10134634630)) (node (lf 9076653869361651925142) (lf 100059853537320) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48934106488855) (lf 9150666041026793046100) (lf 48934106488855) (lf 48934106488855)) (node (lf 3178765) (lf 7010456383720266088468) (lf 3178765) (lf 3178765))) (node (node (lf 1351717) (lf 1026932871938015243) (lf 1351717) (lf 1351717)) (node (lf 35737953509409) (lf 7822320301741961707564) (lf 35737953509409) (lf 35737953509409)) (node (lf 1099004218327990436) (lf 1103492971728814136) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3424565) (lf 7969822184643240591382) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 548869) (lf 3260741) (lf 7231844337501482516506) (lf 548869)) (node (lf 56628540203047) (lf 1053967666459263076) (lf 56628540203047) (lf 56628540203047)) (node (lf 55530505183301) (lf 100061329932340) (lf 55530505183301) (lf 55530505183301)) (node (lf 1108016365720846534) (lf 6789032397843495747592) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 900799099506311300) (lf 3342703) (lf 765702103586127908) (lf 900799099506311300)) (node (lf 11068262641749675245580) (lf 13422362676) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 57730333745161) (lf 102260621705274) (lf 57730333745161) (lf 57730333745161)) (node (lf 13503516619794991923246) (lf 7010555456314998652936) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10805715081) (lf 85771235524636) (lf 828755796904312874) (lf 10805715081)) (node (lf 131953275027628) (lf 136355548954736) (lf 131953275027628) (lf 131953275027628)) (node (lf 1712209) (lf 1117021358502264896) (lf 1712209) (lf 1712209)) (node (lf 2023607) (lf 7231844329804901122060) (lf 2023607) (lf 2023607))) (node (node (lf 1279039888305586188) (lf 1116992772206690358) (lf 909834883848290372) (lf 1279039888305586188)) (node (lf 2031801) (lf 109956934729768) (lf 2031801) (lf 2031801)) (node (lf 190221619118106) (lf 1103490769484300296) (lf 190221619118106) (lf 190221619118106)) (node (lf 3277079) (lf 792714905257377812) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1204359) (lf 3490125) (lf 7674674281662374150170) (lf 1204359)) (node (lf 57727112241189) (lf 1117024657037197323) (lf 57727112241189) (lf 57727112241189)) (node (lf 117111478853765) (lf 954873077803057204) (lf 117111478853765) (lf 117111478853765)) (node (lf 66528037642341) (lf 666607518621007880) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 42334217805837) (lf 3219847) (lf 7674728330355460833316) (lf 42334217805837)) (node (lf 130304007577765) (lf 109963645616186) (lf 130304007577765) (lf 130304007577765)) (node (lf 972891882211819656) (lf 954865381355978810) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 7584211025) (lf 7969849198544423469064) (lf 7584211025) (lf 7584211025))) (node (node (lf 14161191059) (lf 112155286634507) (lf 8781478938181588418608) (lf 14161191059)) (node (lf 31339638579237) (lf 954848888547180572) (lf 31339638579237) (lf 31339638579237)) (node (lf 16174948497) (lf 1053952271081717832) (lf 16174948497) (lf 16174948497)) (node (lf 2007229) (lf 765688909446594572) (lf 2007229) (lf 2007229))) (node (node (lf 8117414157133615890572) (lf 112155286831115) (lf 972891875701358672) (lf 8117414157133615890572)) (node (lf 855787295844221082) (lf 126450683035688) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14564335777) (lf 1103483073708097556) (lf 14564335777) (lf 14564335777)) (node (lf 3178789) (lf 972858890352525332) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483134469) (lf 3277145) (lf 7453232291282698944544) (lf 2483134469)) (node (lf 57728185999369) (lf 131951865233436) (lf 57728185999369) (lf 57728185999369)) (node (lf 56630687899719) (lf 1035953265466703924) (lf 56630687899719) (lf 56630687899719)) (node (lf 1630363545429098570) (lf 7231844327605877866504) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 7527046286980976582794) (lf 1105972) (lf 7305703377987562766374) (lf 7527046286980976582794)) (node (lf 3154468903) (lf 16643981376) (lf 3154468903) (lf 3154468903)) (node (lf 44535388921925) (lf 1117002666804314176) (lf 44535388921925) (lf 44535388921925)) (node (lf 974947) (lf 5682263784414951669772) (lf 974947) (lf 974947))) (node (node (lf 116558702747794) (lf 918828887084204043) (lf 855785091249979448) (lf 116558702747794)) (node (lf 101717107859607) (lf 1026915279751708712) (lf 101717107859607) (lf 101717107859607)) (node (lf 1531272257522401300) (lf 9150666034429723279432) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3252619) (lf 909804097522712588) (lf 3252619) (lf 3252619))) (node (node (lf 2885984291) (lf 136347495432203) (lf 2885984291) (lf 2885984291)) (node (lf 11732417495893667069982) (lf 837764092986343468) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1876069) (lf 1103490771363348516) (lf 1876069) (lf 1876069)) (node (lf 3375405) (lf 738672809240461334) (lf 3375405) (lf 3375405)))) (node (node (node (lf 188423) (lf 3359079) (lf 7674737335355692335136) (lf 188423)) (node (lf 129204227498147) (lf 16643981352) (lf 129204227498147) (lf 129204227498147)) (node (lf 40136939708425) (lf 1080963973643763766) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906726117) (lf 6272640657369000624136) (lf 15906726117) (lf 15906726117))) (node (node (lf 95667176423558) (lf 1138774) (lf 882796793409601574) (lf 95667176423558)) (node (lf 8781505959783715651750) (lf 125358553464916) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 121510062301325) (lf 125351037157440) (lf 121510062301325) (lf 121510062301325)) (node (lf 1728691) (lf 6493929530858903093260) (lf 1728691) (lf 1728691))) (node (node (lf 50031738740763) (lf 109955995041803) (lf 936849884542795832) (lf 50031738740763)) (node (lf 1515577) (lf 900822184887795752) (lf 1515577) (lf 1515577)) (node (lf 1777753) (lf 1117024657037197398) (lf 1777753) (lf 1777753)) (node (lf 3293453) (lf 7674539170375017906196) (lf 3293453) (lf 3293453))) (node (node (lf 55528894308389) (lf 1117004867103031372) (lf 55528894308389) (lf 55528894308389)) (node (lf 5033730115) (lf 8855337969871575646252) (lf 5033730115) (lf 5033730115)) (node (lf 61029942616135) (lf 1103512762938409016) (lf 61029942616135) (lf 61029942616135)) (node (lf 3359031) (lf 7674701301061115166742) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 286731) (lf 3227975) (lf 7305649328194964455450) (lf 286731)) (node (lf 88859811120685952352403462) (lf 1053968765702455398) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 97926681079912863791333380) (lf 1116994970222805044) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1108016365720617126) (lf 7969624018563054534664) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1138699) (lf 3424627) (lf 7453277329477995986980) (lf 1138699)) (node (lf 1351104630041640972) (lf 737332) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 110514274869385) (lf 7822320309438543102010) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175194343) (lf 7674638242969750470664) (lf 16175194343) (lf 16175194343))) (node (node (lf 14027071633) (lf 85771235803164) (lf 7674737340853250474026) (lf 14027071633)) (node (lf 131953275011216) (lf 1080949679992406044) (lf 131953275011216) (lf 131953275011216)) (node (lf 12396716465226540220432) (lf 918844281186779208) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 8121032761) (lf 6272631652368769122316) (lf 8121032761) (lf 8121032761))) (node (node (lf 103914386186389) (lf 900822189384204346) (lf 972885278631592004) (lf 103914386186389)) (node (lf 32439015923739) (lf 1053952271081603112) (lf 32439015923739) (lf 32439015923739)) (node (lf 1810637) (lf 1103463281961631756) (lf 1810637) (lf 1810637)) (node (lf 3195163) (lf 828743702276407316) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1335435) (lf 3293521) (lf 7969876230037792391194) (lf 1335435)) (node (lf 31338833174537) (lf 10469408796) (lf 31338833174537) (lf 31338833174537)) (node (lf 125907840311429) (lf 1035937872303685684) (lf 125907840311429) (lf 125907840311429)) (node (lf 66527500738601) (lf 7231799291609604079624) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 81000834017453136398098442) (lf 85771235328007) (lf 891802893152731172) (lf 81000834017453136398098442)) (node (lf 130303739076749) (lf 126456320278586) (lf 130303739076749) (lf 130303739076749)) (node (lf 58829174317131) (lf 1116994970223067194) (lf 58829174317131) (lf 58829174317131)) (node (lf 7584161841) (lf 882780300735184904) (lf 7584161841) (lf 7584161841))) (node (node (lf 12013756563) (lf 126453166161960) (lf 7674728336952530599984) (lf 12013756563)) (node (lf 1387137825643986964) (lf 1053928081825726492) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 6107603027) (lf 1053952271081750600) (lf 6107603027) (lf 6107603027)) (node (lf 134156258083004) (lf 7010591487311040937996) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 2080595991) (lf 9060401216) (lf 2080595991) (lf 2080595991)) (node (lf 12685107373) (lf 1117018059967332392) (lf 12685107373) (lf 12685107373)) (node (lf 7181475939) (lf 1103490770423824406) (lf 7181475939) (lf 7181475939)) (node (lf 3162407) (lf 7010456384819777716246) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9463472261) (lf 3440987) (lf 7305703374689027883040) (lf 9463472261)) (node (lf 32438613270563) (lf 12214255656) (lf 32438613270563) (lf 32438613270563)) (node (lf 98531217821735768226848774) (lf 1080992560946430004) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407546245291) (lf 720650714149552136) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 647185) (lf 12482723851) (lf 7231952430489609371686) (lf 647185)) (node (lf 7449468967) (lf 13422510152) (lf 7449468967) (lf 7449468967)) (node (lf 1495239061920104516) (lf 1035940071326974016) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 811059) (lf 6272559594774731063308) (lf 811059) (lf 811059))) (node (node (lf 1237015) (lf 1080958477629521964) (lf 7674728341350577111096) (lf 1237015)) (node (lf 105015642841239) (lf 100059182432296) (lf 105015642841239) (lf 105015642841239)) (node (lf 121510599237829) (lf 9150639015030982262860) (lf 121510599237829) (lf 121510599237829)) (node (lf 3449251) (lf 5903633724897170210836) (lf 3449251) (lf 3449251))) (node (node (lf 12013838499) (lf 109960491614280) (lf 12013838499) (lf 12013838499)) (node (lf 12819325103) (lf 954857684640202796) (lf 12819325103) (lf 12819325103)) (node (lf 1603338648727339044) (lf 134701181108260) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3178801) (lf 6494019608349008805910) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1237127) (lf 3309929) (lf 7969930276531855818784) (lf 1237127)) (node (lf 129205167055019) (lf 109962706092076) (lf 129205167055019) (lf 129205167055019)) (node (lf 57730333745223) (lf 8855337975369133785142) (lf 57730333745223) (lf 57730333745223)) (node (lf 16175177933) (lf 7231871349203642138632) (lf 16175177933) (lf 16175177933))) (node (node (lf 3288473613) (lf 15301640203) (lf 891803992664358950) (lf 3288473613)) (node (lf 62125695672361) (lf 136353669906516) (lf 62125695672361) (lf 62125695672361)) (node (lf 8707854109071898132676) (lf 136347495612480) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2007253) (lf 6051225687487578062860) (lf 2007253) (lf 2007253))) (node (node (lf 85232590957989897410068490) (lf 125351036878859) (lf 7969876249829001691198) (lf 85232590957989897410068490)) (node (lf 35737953558569) (lf 1080966172666970152) (lf 35737953558569) (lf 35737953558569)) (node (lf 66526426865737) (lf 1117021358502264922) (lf 66526426865737) (lf 66526426865737)) (node (lf 3244303) (lf 7010483405318030360596) (lf 3244303) (lf 3244303))) (node (node (lf 125905692565637) (lf 125353654517846) (lf 125905692565637) (lf 125905692565637)) (node (lf 14161584323) (lf 954857684774584364) (lf 14161584323) (lf 14161584323)) (node (lf 65428391780423) (lf 134703328591940) (lf 65428391780423) (lf 65428391780423)) (node (lf 3473723) (lf 7969876227838769135638) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 548899) (lf 3457353) (lf 7305658335394219212826) (lf 548899)) (node (lf 819750800901554310) (lf 1117019160754192486) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 125907571876035) (lf 5771886644) (lf 125907571876035) (lf 125907571876035)) (node (lf 57731273498697) (lf 6272559592575707807752) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 614411) (lf 3252619) (lf 7231952429390097743908) (lf 614411)) (node (lf 97318390292621) (lf 16107044916) (lf 97318390292621) (lf 97318390292621)) (node (lf 119311039013061) (lf 8486403096093294919738) (lf 119311039013061) (lf 119311039013061)) (node (lf 131407411994799) (lf 7231952413996934955016) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1543675923) (lf 1116978478823964700) (lf 7674755355251759988778) (lf 1543675923)) (node (lf 3557187619) (lf 85766202359836) (lf 3557187619) (lf 3557187619)) (node (lf 132505178579145) (lf 954873078205808712) (lf 132505178579145) (lf 132505178579145)) (node (lf 136905775325369) (lf 738667311682322444) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 103914654638221) (lf 1035930178205564986) (lf 8781560015069509140550) (lf 103914654638221)) (node (lf 105016045559979) (lf 1117004865827602472) (lf 105016045559979) (lf 105016045559979)) (node (lf 14832738461) (lf 1103483073171226636) (lf 14832738461) (lf 14832738461)) (node (lf 3326235) (lf 882786897804951572) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1597603) (lf 3424597) (lf 7969903251635556663322) (lf 1597603)) (node (lf 26940786647049) (lf 109961632350236) (lf 26940786647049) (lf 26940786647049)) (node (lf 8412634141899923931268) (lf 116554004594740) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 62129453998121) (lf 675614717875765256) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 112711552868493) (lf 10470088732) (lf 972867686445547556) (lf 112711552868493)) (node (lf 8707709976289488486540) (lf 13690830912) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 99740291179273090748661770) (lf 918844280247222336) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132507192107185) (lf 891787499989942280) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 46732801187861) (lf 136347495235595) (lf 7969885249331675054128) (lf 46732801187861)) (node (lf 31339772698647) (lf 8486403079600620503068) (lf 31339772698647) (lf 31339772698647)) (node (lf 14295916691) (lf 8634103157169387765832) (lf 14295916691) (lf 14295916691)) (node (lf 16510730430) (lf 7969822179145682452492) (lf 16510730430) (lf 16510730430))) (node (node (lf 10625612834976808796176) (lf 125351036977163) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1564735) (lf 1117024657037197352) (lf 1564735) (lf 1564735)) (node (lf 15369789635) (lf 1103472079396962336) (lf 15369789635) (lf 15369789635)) (node (lf 3309863) (lf 693636812966674454) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10000375941) (lf 3318163) (lf 828750299346173984) (lf 10000375941)) (node (lf 58827831861283) (lf 13690830888) (lf 58827831861283) (lf 58827831861283)) (node (lf 1035937878814244998) (lf 900819985864589366) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 131407411765419) (lf 6789140484234552836104) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 647199) (lf 1138752) (lf 7969822193439333613606) (lf 647199)) (node (lf 12819243183) (lf 131954818023496) (lf 12819243183) (lf 12819243183)) (node (lf 114912724082829) (lf 116554004594752) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007267) (lf 7231790286609372577804) (lf 2007267) (lf 2007267))) (node (node (lf 10256777044238822162438) (lf 1116987273641295883) (lf 7674737348549831868472) (lf 10256777044238822162438)) (node (lf 135802505322647) (lf 6040223784) (lf 135802505322647) (lf 135802505322647)) (node (lf 9003002018649834406036) (lf 1117009263874228308) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3227913) (lf 675621314945531924) (lf 3227913) (lf 3227913))) (node (node (lf 15235080355) (lf 1080973870792310856) (lf 15235080355) (lf 15235080355)) (node (lf 35738356228129) (lf 1035922479140831276) (lf 35738356228129) (lf 35738356228129)) (node (lf 125909316706469) (lf 1103496269055787046) (lf 125909316706469) (lf 125909316706469)) (node (lf 3309873) (lf 7674638250666331865110) (lf 3309873) (lf 3309873)))) (node (node (node (lf 40134926016521) (lf 3441003) (lf 6789149506826970382372) (lf 40134926016521)) (node (lf 8633913991695816810634) (lf 125355869110316) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 57729796874309) (lf 1026920777310224438) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906480301) (lf 7969741112153366380552) (lf 15906480301) (lf 15906480301))) (node (node (lf 5435957257) (lf 15704342539) (lf 1071947978162110502) (lf 5435957257)) (node (lf 62125695639569) (lf 16107044950) (lf 62125695639569) (lf 62125695639569)) (node (lf 8707854107422429315212) (lf 131948912263232) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8121147447) (lf 7010456379322219577356) (lf 8121147447) (lf 8121147447))) (node (node (lf 837755303000948874) (lf 131948911951883) (lf 891817186803892286) (lf 837755303000948874)) (node (lf 66524816023605) (lf 5771886632) (lf 66524816023605) (lf 66524816023605)) (node (lf 14564368585) (lf 8855491123045232099428) (lf 14564368585) (lf 14564368585)) (node (lf 3178773) (lf 720657311219318804) (lf 3178773) (lf 3178773))) (node (node (lf 125355399856260) (lf 136348770959446) (lf 125355399856260) (lf 125355399856260)) (node (lf 15235342531) (lf 1080958476085805100) (lf 15235342531) (lf 15235342531)) (node (lf 108203214755541699262988326) (lf 134704133898320) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3244351) (lf 891795196571336726) (lf 3244351) (lf 3244351)))))) (node (node (node (node (node (lf 90117) (lf 3178821) (lf 6272613645666841002010) (lf 90117)) (node (lf 30239724216359) (lf 136348770959450) (lf 30239724216359) (lf 30239724216359)) (node (lf 42336097181763) (lf 9150638997438796218412) (lf 42336097181763) (lf 42336097181763)) (node (lf 135805726941351) (lf 6124949611188743929864) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 9740205152083120300038) (lf 3244399) (lf 6494019616045590200356) (lf 9740205152083120300038)) (node (lf 26941055131661) (lf 12214255668) (lf 26941055131661) (lf 26941055131661)) (node (lf 57730333810761) (lf 900822184887844922) (lf 57730333810761) (lf 57730333810761)) (node (lf 110620845065368920025317422) (lf 7305676339897124077576) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10805715085) (lf 16643981323) (lf 792726999885283370) (lf 10805715085)) (node (lf 132503030849709) (lf 136354743648356) (lf 132503030849709) (lf 132503030849709)) (node (lf 5302214727) (lf 1080990361923141696) (lf 5302214727) (lf 5302214727)) (node (lf 16712130791) (lf 6272613637970259607564) (lf 16712130791) (lf 16712130791))) (node (node (lf 15944730714125) (lf 100059853537291) (lf 7969885260326791331908) (lf 15944730714125)) (node (lf 16644513974) (lf 131948912050216) (lf 16644513974) (lf 16644513974)) (node (lf 50033349713947) (lf 9150666053121420951658) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162391) (lf 747678908983590932) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1335429) (lf 3342667) (lf 7305703371390492999706) (lf 1335429)) (node (lf 26940786663461) (lf 1117021359509012586) (lf 26940786663461) (lf 26940786663461)) (node (lf 125907840344261) (lf 131948912050228) (lf 125907840344261) (lf 125907840344261)) (node (lf 66527500755017) (lf 7305577260705321746440) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1155085) (lf 3506553) (lf 828752498369429540) (lf 1155085)) (node (lf 130303739125901) (lf 128655075131446) (lf 130303739125901) (lf 130303739125901)) (node (lf 7969930299079227113608) (lf 918836584336949306) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7584211049) (lf 828737105206640648) (lf 7584211049) (lf 7584211049))) (node (node (lf 10134659219) (lf 100059182333963) (lf 7453313364872084783152) (lf 10134659219)) (node (lf 12550824099) (lf 8855274910680699322396) (lf 12550824099) (lf 12550824099)) (node (lf 16174948553) (lf 9150539933640156676168) (lf 16174948553) (lf 16174948553)) (node (lf 136905573990584) (lf 7453232280287582666764) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 8117414157133615939732) (lf 109960223064128) (lf 1071965570348154950) (lf 8117414157133615939732)) (node (lf 105015911211163) (lf 6040502312) (lf 105015911211163) (lf 105015911211163)) (node (lf 1777825) (lf 134699570495500) (lf 1777825) (lf 1777825)) (node (lf 3244321) (lf 7969903248337021779988) (lf 3244321) (lf 3244321)))) (node (node (node (lf 2483101701) (lf 3424599) (lf 738678306798600224) (lf 2483101701)) (node (lf 31339370061833) (lf 125354795368476) (lf 31339370061833) (lf 31339370061833)) (node (lf 47833655337027) (lf 126450683035700) (lf 47833655337027) (lf 47833655337027)) (node (lf 108807751488355205487591464) (lf 7305604282303086018568) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 6346382602072256233604) (lf 1138728) (lf 7305676356389798494246) (lf 6346382602072256233604)) (node (lf 3288719399) (lf 15435874368) (lf 3288719399) (lf 3288719399)) (node (lf 1053954476615417994) (lf 1035937872303685696) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1085498367919390896) (lf 8781623031379431981064) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 117108525670533) (lf 94562295316491) (lf 7305766438277950718008) (lf 117108525670533)) (node (lf 101717107957927) (lf 94562295316520) (lf 101717107957927) (lf 101717107957927)) (node (lf 1531272257522516036) (lf 9150620998433449492552) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3187075) (lf 882782499758440460) (lf 3187075) (lf 3187075))) (node (node (lf 10805805200) (lf 131948912050187) (lf 10805805200) (lf 10805805200)) (node (lf 96111964126363120197550110) (lf 1116987273641361452) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15772442819) (lf 1103475378200330276) (lf 15772442819) (lf 15772442819)) (node (lf 3244331) (lf 7674566193072293806102) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13221798021) (lf 3457381) (lf 7969876233336327274528) (lf 13221798021)) (node (lf 102816082665643) (lf 15435874344) (lf 102816082665643) (lf 102816082665643)) (node (lf 44535120453701) (lf 1026920777310011446) (lf 44535120453701) (lf 44535120453701)) (node (lf 1062978719843958954) (lf 7969732104954111623176) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1433745) (lf 14227767307) (lf 7305793449980110340134) (lf 1433745)) (node (lf 12819226791) (lf 136353133035596) (lf 12819226791) (lf 12819226791)) (node (lf 130305886871693) (lf 1080980466318344256) (lf 130305886871693) (lf 130305886871693)) (node (lf 2023603) (lf 666609717644263436) (lf 2023603) (lf 2023603))) (node (node (lf 12215050374) (lf 4295393291) (lf 909828286778523704) (lf 12215050374)) (node (lf 9076626847213796245654) (lf 100061598367784) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12618104419557713788998) (lf 131948912263254) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3195149) (lf 7231817312605183361044) (lf 3195149) (lf 3195149))) (node (node (lf 55528894275619) (lf 1053954470104891403) (lf 55528894275619) (lf 55528894275619)) (node (lf 4362477601) (lf 900814489246040108) (lf 4362477601) (lf 4362477601)) (node (lf 9003074083391570215076) (lf 1103496270263746616) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3473717) (lf 828744801788035094) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 155655) (lf 3342661) (lf 7305631313796454940698) (lf 155655)) (node (lf 88858040197222780681601030) (lf 1080989262411497483) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 55531042054213) (lf 1116992771199516724) (lf 55531042054213) (lf 55531042054213)) (node (lf 1108016365720846502) (lf 7010393326728413020168) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 109960357789828) (lf 3482023) (lf 6789194542823244169252) (lf 109960357789828)) (node (lf 1351106279510458404) (lf 13690830900) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 99135754527527676485877828) (lf 1026922976333267002) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 132507192090855) (lf 7231916385199915925512) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 11879456905) (lf 85766202163211) (lf 7453367404769078444074) (lf 11879456905)) (node (lf 1080961229026328720) (lf 85766202261532) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 62127843418185) (lf 1117024657037197376) (lf 62127843418185) (lf 62127843418185)) (node (lf 16577781943) (lf 7305631306099873546252) (lf 16577781943) (lf 16577781943))) (node (node (lf 88521223397525) (lf 1116992772475125814) (lf 8781560013969997512772) (lf 88521223397525)) (node (lf 1531963) (lf 109957203165224) (lf 1531963) (lf 1531963)) (node (lf 1558295504352788506) (lf 1103496267042521096) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3293463) (lf 7305739396888977145876) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1335431) (lf 3178833) (lf 7969822186842263846938) (lf 1335431)) (node (lf 31339370061863) (lf 1117024658312331376) (lf 31339370061863) (lf 31339370061863)) (node (lf 125907571875973) (lf 109956934729780) (lf 125907571875973) (lf 125907571875973)) (node (lf 62129454227529) (lf 6124994647185017716744) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 80999653353768227677749252) (lf 3416479) (lf 882795693897973796) (lf 80999653353768227677749252)) (node (lf 103915728511117) (lf 116560715481146) (lf 103915728511117) (lf 103915728511117)) (node (lf 972891882211803272) (lf 8855392020763685584954) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 7584210993) (lf 7305793433487435923464) (lf 7584210993) (lf 7584210993))) (node (node (lf 10403111059) (lf 125351036780555) (lf 7305766433879904206896) (lf 10403111059)) (node (lf 1387139475112869924) (lf 85767678853148) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1080978823225868432) (lf 1080973869248593992) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 1941725) (lf 7010555458514021908492) (lf 1941725) (lf 1941725))) (node (node (lf 2214846491) (lf 112159514787904) (lf 1071971067906293840) (lf 2214846491)) (node (lf 855787295844155546) (lf 136347495645224) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 120960776274080) (lf 1103489670777962516) (lf 120960776274080) (lf 120960776274080)) (node (lf 3195173) (lf 1071938082557460500) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630618117) (lf 3342681) (lf 7674593220167616217120) (lf 4630618117)) (node (lf 89464347826477860678582308) (lf 136349911810076) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 98530627489893313900199942) (lf 1080989262411497524) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1630363545429098538) (lf 7305631303900850290696) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 7527046286980775231620) (lf 1138740) (lf 7453277330577507614758) (lf 7527046286980775231620)) (node (lf 4228243499) (lf 112163608428616) (lf 4228243499) (lf 4228243499)) (node (lf 44535388921869) (lf 954875276826345536) (lf 44535388921869) (lf 44535388921869)) (node (lf 974931) (lf 5903624713299868942348) (lf 974931) (lf 974931))) (node (node (lf 116558232961156) (lf 1026915279751708683) (lf 8781505964177399201848) (lf 116558232961156)) (node (lf 135802102669479) (lf 1035922479140667432) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311307530437) (lf 8855392030659290234956) (lf 119311307530437) (lf 119311307530437)) (node (lf 3260675) (lf 936825695286984716) (lf 3260675) (lf 3260675))) (node (node (lf 2886000675) (lf 136348770959424) (lf 2886000675) (lf 2886000675)) (node (lf 11732412989545260630046) (lf 8412553061706957799468) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 57731139264581) (lf 1103492970386636836) (lf 57731139264581) (lf 57731139264581)) (node (lf 3457325) (lf 6789149499130388987926) (lf 3457325) (lf 3457325)))) (node (node (node (lf 319495) (lf 3457383) (lf 7969885240535582031904) (lf 319495)) (node (lf 129205167038635) (lf 11543150636) (lf 129205167038635) (lf 129205167038635)) (node (lf 48933703852103) (lf 1116992771199598646) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906726093) (lf 6494001586253917896712) (lf 15906726093) (lf 15906726093))) (node (node (lf 1187857) (lf 1106010) (lf 7453376409769309945894) (lf 1187857)) (node (lf 1450033) (lf 126458065109076) (lf 1450033) (lf 1450033)) (node (lf 130306155323533) (lf 126450683002944) (lf 130306155323533) (lf 130306155323533)) (node (lf 1108019663920054450) (lf 6789077436038792790028) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 50031738707987) (lf 112155286732811) (lf 972878681561825336) (lf 50031738707987)) (node (lf 35737953558581) (lf 102260621656104) (lf 35737953558581) (lf 35737953558581)) (node (lf 48934106603593) (lf 1035953265466703962) (lf 48934106603593) (lf 48934106603593)) (node (lf 3326221) (lf 6125039689778361270292) (lf 3326221) (lf 3326221))) (node (node (lf 55528894341157) (lf 116554273030155) (lf 55528894341157) (lf 55528894341157)) (node (lf 5033746499) (lf 9150485875051465343020) (lf 5033746499) (lf 5033746499)) (node (lf 61029942616103) (lf 1103490773510832196) (lf 61029942616103) (lf 61029942616103)) (node (lf 3359035) (lf 855766399552307222) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 548875) (lf 3260743) (lf 7453223280784909303834) (lf 548875)) (node (lf 100617059360931) (lf 1053968765970890854) (lf 100617059360931) (lf 100617059360931)) (node (lf 97926681115941660810297348) (lf 109955995140148) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9076870067985174806694) (lf 5682263782215928414216) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 106507) (lf 3473779) (lf 792723701350400036) (lf 106507)) (node (lf 1351106279510409228) (lf 15301640244) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 119311039013063) (lf 900822185827434554) (lf 119311039013063) (lf 119311039013063)) (node (lf 132507192058031) (lf 7969786148149640167432) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14027202705) (lf 85767946993675) (lf 7969885246033140170794) (lf 14027202705)) (node (lf 1466419) (lf 774704902110019612) (lf 1466419) (lf 1466419)) (node (lf 12396716465226540187664) (lf 8855355999663247949896) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 8120901689) (lf 6493992581253686394892) (lf 8120901689) (lf 8120901689))) (node (node (lf 103914386186381) (lf 954865384912748602) (lf 8781623064364780814404) (lf 103914386186381)) (node (lf 1414164371814629418) (lf 1080973869248479272) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1810589) (lf 1103469879031496716) (lf 1810589) (lf 1810589)) (node (lf 3244315) (lf 7674701299961603538964) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597579) (lf 3342673) (lf 882790196339834906) (lf 1597579)) (node (lf 57728185999399) (lf 100066027552796) (lf 57728185999399) (lf 57728185999399)) (node (lf 125908377182341) (lf 1080973869248479284) (lf 125908377182341) (lf 125908377182341)) (node (lf 57731139051561) (lf 7305586267904576503816) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 86321394720901) (lf 9328656391) (lf 909817291662245924) (lf 86321394720901)) (node (lf 6936768500368374268044) (lf 131953878499386) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 50032947060803) (lf 8855473085556978401338) (lf 50032947060803) (lf 50032947060803)) (node (lf 62129454063665) (lf 7453376393276635529224) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14161240211) (lf 128652189450280) (lf 7969876242132420296752) (lf 14161240211)) (node (lf 1387139475112755220) (lf 1080949679992602652) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 6107619411) (lf 1080973869248626760) (lf 6107619411) (lf 6107619411)) (node (lf 2023663) (lf 7305739392490930634764) (lf 2023663) (lf 2023663))) (node (node (lf 4228112411) (lf 9328836672) (lf 4228112411) (lf 4228112411)) (node (lf 12685107357) (lf 1080990361923141672) (lf 12685107357) (lf 12685107357)) (node (lf 7181492323) (lf 1103472078994309146) (lf 7181492323) (lf 7181492323)) (node (lf 3211559) (lf 7305604289999667413014) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10000343173) (lf 3473755) (lf 7453313356075991760928) (lf 10000343173)) (node (lf 58826892337187) (lf 12482723880) (lf 58826892337187) (lf 58826892337187)) (node (lf 98531217821735768159698950) (lf 1117021358502264884) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 130307900137643) (lf 6125057697579801018376) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 253963) (lf 12483387450) (lf 7305739406784581795878) (lf 253963)) (node (lf 7449600047) (lf 125357748158536) (lf 7449600047) (lf 7449600047)) (node (lf 1495239061920104460) (lf 1053954470104891456) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 679987) (lf 6493920523659648335884) (lf 679987) (lf 679987))) (node (node (lf 47832447049751) (lf 1080958476085461003) (lf 7969876246530466807864) (lf 47832447049751)) (node (lf 100617327796375) (lf 4295393320) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311307415701) (lf 1080980466318360660) (lf 119311307415701) (lf 119311307415701)) (node (lf 3383707) (lf 6493929535256949604372) (lf 3383707) (lf 3383707))) (node (node (lf 15235063971) (lf 109960491647048) (lf 15235063971) (lf 15235063971)) (node (lf 12819292335) (lf 94563771875372) (lf 12819292335) (lf 12819292335)) (node (lf 13134550210374361710628) (lf 1103512761596231716) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3211569) (lf 7453250300183650320406) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1368199) (lf 3342697) (lf 936836690403262496) (lf 1368199)) (node (lf 129205167022243) (lf 112161729380396) (lf 129205167022243) (lf 129205167022243)) (node (lf 48933166964745) (lf 9150503894947532996662) (lf 48933166964745) (lf 48933166964745)) (node (lf 16175177901) (lf 7305658325498614562824) (lf 16175177901) (lf 16175177901))) (node (node (lf 5435957261) (lf 15436144742) (lf 8781541983078813581350) (lf 5435957261)) (node (lf 62126769446957) (lf 15301640278) (lf 62126769446957) (lf 62126769446957)) (node (lf 8117504253868195217548) (lf 125351037190208) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2023543) (lf 6125012663782550487052) (lf 2023543) (lf 2023543))) (node (node (lf 102814874558611) (lf 125353654517812) (lf 882809987549134910) (lf 102814874558611)) (node (lf 66524816023607) (lf 109955995140136) (lf 66524816023607) (lf 66524816023607)) (node (lf 1549287205854937160) (lf 1117024657037197402) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 3260687) (lf 7231844334202947633172) (lf 3260687) (lf 3260687))) (node (node (lf 94569074278532) (lf 131950455947350) (lf 94569074278532) (lf 94569074278532)) (node (lf 15235326147) (lf 8855392013067104190508) (lf 15235326147) (lf 15235326147)) (node (lf 61029808136231) (lf 1103496271203270726) (lf 61029808136231) (lf 61029808136231)) (node (lf 3506491) (lf 882787997316579350) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162443) (lf 7453232287984164061210) (lf 77978150488493595035746308)) (node (lf 1035923583015338118) (lf 1080992562489983082) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 117111747289283) (lf 6040322100) (lf 117111747289283) (lf 117111747289283)) (node (lf 57731273498665) (lf 6493920521460625080328) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1155211) (lf 3375481) (lf 7305739405685070168100) (lf 1155211)) (node (lf 130304007577771) (lf 16643981364) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912455598217) (lf 8633977048683239768122) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040943791) (lf 7305739390291907379208) (lf 16040943791) (lf 16040943791))) (node (node (lf 1812111379) (lf 94560953106443) (lf 7969903260431649685546) (lf 1812111379)) (node (lf 3959873587) (lf 1116978477548339228) (lf 3959873587) (lf 3959873587)) (node (lf 114912724066449) (lf 8412670170690432434248) (lf 114912724066449) (lf 114912724066449)) (node (lf 136905708437720) (lf 8781388846397831544844) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 121506840682637) (lf 1053944576715079738) (lf 7969930297422576746566) (lf 121506840682637)) (node (lf 105016045559963) (lf 116554004594728) (lf 105016045559963) (lf 105016045559963)) (node (lf 1810649) (lf 1103489670241091596) (lf 1810649) (lf 1810649)) (node (lf 3375389) (lf 7674737328758622568468) (lf 3375389) (lf 3375389)))) (node (node (node (lf 7158066364012550996100) (lf 3473749) (lf 936833391868379162) (lf 7158066364012550996100)) (node (lf 57727649128485) (lf 112160655638556) (lf 57727649128485) (lf 57727649128485)) (node (lf 8412670170696942895236) (lf 1080980466318344244) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66527500509225) (lf 5903651732698609958920) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 95118293049477) (lf 10469212171) (lf 1071946878650482724) (lf 95118293049477)) (node (lf 8707709974640019669132) (lf 14227767360) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 99740291233317385855918090) (lf 954873077803057216) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 132507191877809) (lf 8781541966586139164680) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10182836931262867980292) (lf 136348770959400) (lf 891809490222497840) (lf 10182836931262867980292)) (node (lf 34638307680295) (lf 8855337961075482624028) (lf 34638307680295) (lf 34638307680295)) (node (lf 116562394103954) (lf 8855464086054305038408) (lf 116562394103954) (lf 116562394103954)) (node (lf 991345) (lf 828739304229896204) (lf 991345) (lf 991345))) (node (node (lf 1297054836638056464) (lf 125353654517824) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 35738356244535) (lf 94562295382060) (lf 35738356244535) (lf 35738356244535)) (node (lf 15369789603) (lf 1103483074513403936) (lf 15369789603) (lf 15369789603)) (node (lf 3326247) (lf 6272613643467817746454) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11074117765) (lf 3514795) (lf 8781478929385495396384) (lf 11074117765)) (node (lf 90067113590792198824411146) (lf 14227767336) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1035937878814244998) (lf 918834384642506806) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 129207851638955) (lf 7231862342004387381256) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 647215) (lf 13422878792) (lf 828753597881057318) (lf 647215)) (node (lf 16040468655) (lf 136352864600136) (lf 16040468655) (lf 16040468655)) (node (lf 121509793849541) (lf 116554273030208) (lf 121509793849541) (lf 121509793849541)) (node (lf 2007251) (lf 7305577262904345001996) (lf 2007251) (lf 2007251))) (node (node (lf 10256777044239291965446) (lf 1116987274916986924) (lf 7969885253729721565240) (lf 10256777044239291965446)) (node (lf 135801968320663) (lf 125351036878888) (lf 135801968320663) (lf 135801968320663)) (node (lf 9002984002601856041108) (lf 9150611997831264501844) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3260681) (lf 6125012668180596998164) (lf 3260681) (lf 3260681))) (node (node (lf 12013887651) (lf 1117002667811340360) (lf 12013887651) (lf 12013887651)) (node (lf 35738356162593) (lf 1053936877918748716) (lf 35738356162593) (lf 35738356162593)) (node (lf 130307497435301) (lf 1103496269324222506) (lf 130307497435301) (lf 130307497435301)) (node (lf 3326257) (lf 792716004769005590) (lf 3326257) (lf 3326257)))) (node (node (node (lf 9740061023700435124228) (lf 3457387) (lf 7305658340891777351716) (lf 9740061023700435124228)) (node (lf 8633913990596238000266) (lf 126455380754476) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 44535120437257) (lf 1080963973643976758) (lf 44535120437257) (lf 44535120437257)) (node (lf 8855504637150434525356) (lf 747672311913824264) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 3288604689) (lf 16107233392) (lf 6789194546121779052586) (lf 3288604689)) (node (lf 91880723694654925561987088) (lf 16643981398) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 8707854109071898083468) (lf 136347495645248) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7986798679) (lf 7231817308207136849932) (lf 7986798679) (lf 7986798679))) (node (node (lf 102264984453258) (lf 136348502523956) (lf 7969903271426765963326) (lf 102264984453258)) (node (lf 66524279119913) (lf 6040322088) (lf 66524279119913) (lf 66524279119913)) (node (lf 16711885013) (lf 9150639028225121796196) (lf 16711885013) (lf 16711885013)) (node (lf 3195157) (lf 6789140490831622602772) (lf 3195157) (lf 3195157))) (node (node (lf 1026915284114751620) (lf 125351037190155) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14161633475) (lf 1116987273641639980) (lf 14161633475) (lf 14161633475)) (node (lf 131407143526599) (lf 5460866824533992112136) (lf 131407143526599) (lf 131407143526599)) (node (lf 3277119) (lf 909809595080851478) (lf 3277119) (lf 3277119)))))) (node (node (node (node (node (lf 155653) (lf 3195205) (lf 6789122479731647971354) (lf 155653)) (node (lf 56628540153895) (lf 1035953267949748324) (lf 56628540153895) (lf 56628540153895)) (node (lf 46734143692867) (lf 9150666019036560490540) (lf 46734143692867) (lf 46734143692867)) (node (lf 131407143297191) (lf 6272523563778688778248) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 79174032212100) (lf 3285391) (lf 6789167521225479897124) (lf 79174032212100)) (node (lf 24741897609229) (lf 12482723892) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933703852041) (lf 918836583665762362) (lf 48933703852041) (lf 48933703852041)) (node (lf 13503521126143666798638) (lf 7453250292487068925960) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 11879456909) (lf 16644137080) (lf 7453313361573549899818) (lf 11879456909)) (node (lf 132503030833297) (lf 136354877866086) (lf 132503030833297) (lf 132503030833297)) (node (lf 7449731147) (lf 1117019159478976576) (lf 7449731147) (lf 7449731147)) (node (lf 16712130743) (lf 6789122472035066576908) (lf 16712130743) (lf 16712130743))) (node (node (lf 18143888187405) (lf 100061598367755) (lf 891820485338775620) (lf 18143888187405)) (node (lf 16644513974) (lf 136347495432232) (lf 16644513974) (lf 16644513974)) (node (lf 190221619183690) (lf 1103483072902791176) (lf 190221619183690) (lf 190221619183690)) (node (lf 3211543) (lf 765693307493105684) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597573) (lf 3375437) (lf 7305739400187512029210) (lf 1597573)) (node (lf 31338833174565) (lf 1117021358502264843) (lf 31338833174565) (lf 31338833174565)) (node (lf 112713432342661) (lf 136347495432244) (lf 112713432342661) (lf 112713432342661)) (node (lf 66527500754985) (lf 7674512142180183867400) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 42333143932933) (lf 3539321) (lf 8781478931584518651940) (lf 42333143932933)) (node (lf 103915728511141) (lf 136351656640566) (lf 103915728511141) (lf 103915728511141)) (node (lf 936859236700815496) (lf 8855355991966666555450) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 62129856913489) (lf 7305766411889671651336) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10403094675) (lf 102263909990440) (lf 7969822198936891752496) (lf 10403094675)) (node (lf 12550824083) (lf 900805692213428252) (lf 12550824083) (lf 12550824083)) (node (lf 14027399313) (lf 109957203279944) (lf 14027399313) (lf 14027399313)) (node (lf 2007277) (lf 6494019602851450667020) (lf 2007277) (lf 2007277))) (node (node (lf 8117414157133615939724) (lf 109955995140107) (lf 936859780147445834) (lf 8117414157133615939724)) (node (lf 102816351084699) (lf 136347495612456) (lf 102816351084699) (lf 102816351084699)) (node (lf 1712289) (lf 1103512759985618956) (lf 1712289) (lf 1712289)) (node (lf 3277089) (lf 7969930269934786052116) (lf 3277089) (lf 3277089)))) (node (node (node (lf 4630585349) (lf 3490135) (lf 6789149504627947126816) (lf 4630585349)) (node (lf 57728186064937) (lf 126454307012636) (lf 57728186064937) (lf 57728186064937)) (node (lf 47834058006599) (lf 131948912263220) (lf 47834058006599) (lf 47834058006599)) (node (lf 1925227) (lf 6125039683181291503624) (lf 1925227) (lf 1925227))) (node (node (lf 7526974222789667537028) (lf 11543830572) (lf 8781415882289246978086) (lf 7526974222789667537028)) (node (lf 4228259887) (lf 15704342592) (lf 4228259887) (lf 4228259887)) (node (lf 128656485138570) (lf 1053952271081603136) (lf 128656485138570) (lf 128656485138570)) (node (lf 132507124760752) (lf 1071931485487693832) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 85771907383428) (lf 94567328645164) (lf 7453340390867895566392) (lf 85771907383428)) (node (lf 105015777091751) (lf 954857684640038952) (lf 105015777091751) (lf 105015777091751)) (node (lf 1531272257522515988) (lf 8855491107652069310536) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3195139) (lf 7674737324360576057356) (lf 3195139) (lf 3195139))) (node (node (lf 1335331) (lf 131950724382784) (lf 1335331) (lf 1335331)) (node (lf 11732417495893935570974) (lf 819749694476828716) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 15772442787) (lf 1103483074781839396) (lf 15772442787) (lf 15772442787)) (node (lf 3309867) (lf 6493992586751244533782) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1105927) (lf 3506533) (lf 882793494874718240) (lf 1105927)) (node (lf 129204361732267) (lf 15704342568) (lf 129204361732267) (lf 129204361732267)) (node (lf 48933166964805) (lf 1035927976698970166) (lf 48933166964805) (lf 48933166964805)) (node (lf 1071985919098699946) (lf 738665112659066888) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1433739) (lf 14228217940) (lf 7674728331454972461094) (lf 1433739)) (node (lf 16040452263) (lf 14227783764) (lf 16040452263) (lf 16040452263)) (node (lf 130306155323589) (lf 1117009263874179136) (lf 130306155323589) (lf 130306155323589)) (node (lf 1859795) (lf 8781316788803793485836) (lf 1859795) (lf 1859795))) (node (node (lf 1269787) (lf 9328656436) (lf 8781560007372927746104) (lf 1269787)) (node (lf 9076653869361651826838) (lf 1053942375476805672) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12617969311018801217558) (lf 136347495645270) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 3244301) (lf 7305604288900155785236) (lf 3244301) (lf 3244301))) (node (node (lf 29140078370853) (lf 1080976068271767563) (lf 29140078370853) (lf 29140078370853)) (node (lf 1597507) (lf 900814489514475564) (lf 1597507) (lf 1597507)) (node (lf 1099008066820014244) (lf 1103500668310323256) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3506485) (lf 7305766419586253045782) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 548871) (lf 3162439) (lf 7674566195271317061658) (lf 548871)) (node (lf 88859811084653856798556166) (lf 1117018059967332363) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 55531042086981) (lf 102258876825652) (lf 55531042086981) (lf 55531042086981)) (node (lf 1071983720075411622) (lf 7305541231908302716936) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 109960827576454) (lf 3359091) (lf 7010555471708161441828) (lf 109960827576454)) (node (lf 11068262641749675245580) (lf 14227767348) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 114912455614661) (lf 1053944574500143162) (lf 114912455614661) (lf 114912455614661)) (node (lf 16175194347) (lf 7305703361494888349704) (lf 16175194347) (lf 16175194347))) (node (node (lf 14026940553) (lf 85771235622940) (lf 7969876238833885413418) (lf 14026940553)) (node (lf 1080961229026328720) (lf 900805692213231644) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 12396576851988690042896) (lf 7822338331533634011208) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2039929) (lf 7674566187574735667212) (lf 2039929) (lf 2039929))) (node (node (lf 88521223397517) (lf 102258876825611) (lf 7969930296323065118788) (lf 88521223397517)) (node (lf 34638576115739) (lf 1026930672914726952) (lf 34638576115739) (lf 34638576115739)) (node (lf 1558295504352788506) (lf 1103500665089097736) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3326231) (lf 7453313349478921994260) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1597575) (lf 3211601) (lf 828747000811290650) (lf 1597575)) (node (lf 26940786663433) (lf 10469310492) (lf 26940786663433) (lf 26940786663433)) (node (lf 125908377247941) (lf 109957203165236) (lf 125908377247941) (lf 125908377247941)) (node (lf 62129454227497) (lf 6789077433839769534472) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 81000833945388945089052676) (lf 3383707) (lf 7674737337554715590692) (lf 81000833945388945089052676)) (node (lf 130304007577741) (lf 12482953274) (lf 130304007577741) (lf 130304007577741)) (node (lf 1663051) (lf 1080966172667199546) (lf 1663051) (lf 1663051)) (node (lf 62129856716849) (lf 7674728314962298044424) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12013723795) (lf 125353654517800) (lf 7305793455477668479024) (lf 12013723795)) (node (lf 1387139475112869908) (lf 1026906483658850332) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1728595) (lf 1026930672914874440) (lf 1728595) (lf 1728595)) (node (lf 1941693) (lf 7453277316283856453644) (lf 1941693) (lf 1941693))) (node (node (lf 2214846487) (lf 116557292929088) (lf 1071975465952804952) (lf 2214846487)) (node (lf 846779546229620890) (lf 1035953265466703912) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1859683) (lf 1103496267847827476) (lf 1859683) (lf 1859683)) (node (lf 3227941) (lf 5903651740395191353366) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630683653) (lf 3359067) (lf 7305676353091263610912) (lf 4630683653)) (node (lf 1400875) (lf 11543085096) (lf 1400875) (lf 1400875)) (node (lf 98531217785703672605851654) (lf 1117018059967332404) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1630363545428901930) (lf 7674566185375712411656) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 253969) (lf 12214255627) (lf 792724800862027814) (lf 253969)) (node (lf 7449468971) (lf 116561655005256) (lf 7449468971) (lf 7449468971)) (node (lf 42336231399437) (lf 112156226453568) (lf 42336231399437) (lf 42336231399437)) (node (lf 974899) (lf 6051198665889813790732) (lf 974899) (lf 974899))) (node (node (lf 954848892909928580) (lf 1026915282369413164) (lf 7305793459875714990136) (lf 954848892909928580)) (node (lf 135802102669463) (lf 1080958476085461032) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311307530389) (lf 1117004865827684428) (lf 119311307530389) (lf 119311307530389)) (node (lf 3318163) (lf 972854492306014220) (lf 3318163) (lf 3318163))) (node (node (lf 11208532131) (lf 954873077803057159) (lf 11208532131) (lf 11208532131)) (node (lf 105015911309487) (lf 900814488306450476) (lf 105015911309487) (lf 105015911309487)) (node (lf 57731139018789) (lf 1103496268921569316) (lf 57731139018789) (lf 57731139018789)) (node (lf 3506477) (lf 7010510428015306260502) (lf 3506477) (lf 3506477)))) (node (node (node (lf 581639) (lf 3178857) (lf 891800694129475616) (lf 581639)) (node (lf 102816082649251) (lf 102266124582956) (lf 102816082649251) (lf 102816082649251)) (node (lf 57729796874311) (lf 7822320307239519846454) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906726061) (lf 6789149491433807593480) (lf 15906726061) (lf 15906726061))) (node (node (lf 1140957193) (lf 737291) (lf 7674737338654227218470) (lf 1140957193)) (node (lf 35737416605737) (lf 128657088397396) (lf 35737416605737) (lf 35737416605737)) (node (lf 121509793800333) (lf 128649974693952) (lf 121509793800333) (lf 121509793800333)) (node (lf 2040053) (lf 7674521151578461880332) (lf 2040053) (lf 2040053))) (node (node (lf 85231410240267290920763402) (lf 116553870114827) (lf 8781623057767711047736) (lf 85231410240267290920763402)) (node (lf 31339772813353) (lf 1035930175722176552) (lf 31339772813353) (lf 31339772813353)) (node (lf 66526426882133) (lf 1117019159478976602) (lf 66526426882133) (lf 66526426882133)) (node (lf 3162383) (lf 6272613642368306118676) (lf 3162383) (lf 3162383))) (node (node (lf 88255274378863047984037892) (lf 1080980468130512980) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13356277955) (lf 8855355984270085161004) (lf 13356277955) (lf 13356277955)) (node (lf 57731273252903) (lf 1103496271069052996) (lf 57731273252903) (lf 57731273252903)) (node (lf 3391803) (lf 7305793441184017317910) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 286739) (lf 3293511) (lf 6789149501329412243482) (lf 286739)) (node (lf 127005875298467) (lf 1080990363466727526) (lf 127005875298467) (lf 127005875298467)) (node (lf 97926681115943860034904068) (lf 112155286831156) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 62129454243941) (lf 5903624711100845686792) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 221195) (lf 3506547) (lf 8781442902787499622436) (lf 221195)) (node (lf 97318390292645) (lf 15435874356) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912455614601) (lf 900822186095870010) (lf 114912455614601) (lf 114912455614601)) (node (lf 16175194287) (lf 792708308187611144) (lf 16175194287) (lf 16175194287))) (node (node (lf 7674638256168252833928) (lf 1026906486276390940) (lf 891806191687614506) (lf 7674638256168252833928)) (node (lf 3691421747) (lf 7527046286976412385308) (lf 3691421747) (lf 3691421747)) (node (lf 12396716465226405969936) (lf 9150503904843137646664) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 66527500640313) (lf 6789140486433576091660) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 88521223348365) (lf 102260621656075) (lf 1071964470836527172) (lf 88521223348365)) (node (lf 1414164371814629402) (lf 1117002666804314152) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14832804045) (lf 1103472078054785036) (lf 14832804045) (lf 14832804045)) (node (lf 3277083) (lf 7453367392674450538516) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1335443) (lf 3375445) (lf 7453376403172240179226) (lf 1335443)) (node (lf 57727112241161) (lf 102265050841116) (lf 57727112241161) (lf 57727112241161)) (node (lf 8412670172896167502018) (lf 1117002666804314164) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 66528037642313) (lf 7674521149379438624776) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 95118293082253) (lf 112159246352395) (lf 7969930278730879074340) (lf 95118293082253)) (node (lf 8707709976289488486564) (lf 136351925076026) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 58829979623499) (lf 9150639005135377612858) (lf 58829979623499) (lf 58829979623499)) (node (lf 7583965233) (lf 7674737322161552801800) (lf 7583965233) (lf 7583965233))) (node (node (lf 7748434236364146507923) (lf 131948911853575) (lf 882802290967740464) (lf 7748434236364146507923)) (node (lf 1499191) (lf 7822320292945868685340) (lf 1499191) (lf 1499191)) (node (lf 5839151123) (lf 1117002666804461640) (lf 5839151123) (lf 5839151123)) (node (lf 2023615) (lf 7453313345080875483148) (lf 2023615) (lf 2023615))) (node (node (lf 4228112407) (lf 6040322059) (lf 4228112407) (lf 4228112407)) (node (lf 12684992669) (lf 1117019159478976552) (lf 12684992669) (lf 12684992669)) (node (lf 15504023779) (lf 1103483074110750746) (lf 15504023779) (lf 15504023779)) (node (lf 3227943) (lf 7453178242589612261398) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11074084997) (lf 3490139) (lf 7674674284960909033504) (lf 11074084997)) (node (lf 58827831877675) (lf 524328) (lf 58827831877675) (lf 58827831877675)) (node (lf 127007083520195) (lf 1117024657037197364) (lf 127007083520195) (lf 127007083520195)) (node (lf 131407411962059) (lf 6272631650169745866760) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 647179) (lf 1105984) (lf 7453313359374526644262) (lf 647179)) (node (lf 11879702699) (lf 126457259802696) (lf 11879702699) (lf 11879702699)) (node (lf 1495237412451287052) (lf 1080976068271767616) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1666396739890462770) (lf 6789068428839538032652) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10256632915856606773254) (lf 1080958477897957420) (lf 882806689014251576) (lf 10256632915856606773254)) (node (lf 105015642742935) (lf 109955995041832) (lf 105015642742935) (lf 105015642742935)) (node (lf 121510330671253) (lf 1117009263874195540) (lf 121510330671253) (lf 121510330671253)) (node (lf 3178761) (lf 7453160227091591118868) (lf 3178761) (lf 3178761))) (node (node (lf 11476983971) (lf 1026930675532202056) (lf 11476983971) (lf 11476983971)) (node (lf 105015844192430) (lf 94564040310828) (lf 105015844192430) (lf 105015844192430)) (node (lf 1603336999258325028) (lf 1103483074916057126) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3244337) (lf 765694407004733462) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1630343) (lf 3359083) (lf 972865487422292000) (lf 1630343)) (node (lf 6862972516324592599178) (lf 116559775957036) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 57729259986953) (lf 8855392018564662329398) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906676941) (lf 7453232278088559411208) (lf 15906676941) (lf 15906676941))) (node (node (lf 2214731785) (lf 15435874315) (lf 8781559997477323096102) (lf 2214731785)) (node (lf 62125695672337) (lf 15435874390) (lf 62125695672337) (lf 62125695672337)) (node (lf 8707800064226900869260) (lf 126450683035712) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8121147495) (lf 6272586616372495335436) (lf 8121147495) (lf 8121147495))) (node (node (lf 85772310036618) (lf 128649974415371) (lf 7674737351848366751806) (lf 85772310036618)) (node (lf 66524279136297) (lf 112155286831144) (lf 66524279136297) (lf 66524279136297)) (node (lf 12691900403601495457864) (lf 8855473108646722584676) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3293455) (lf 7305631310497920057364) (lf 3293455) (lf 3293455))) (node (node (lf 125355869642914) (lf 136348502523990) (lf 125355869642914) (lf 125355869642914)) (node (lf 13624729795) (lf 9150539918246993887276) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563847118798918) (lf 1103500669249847366) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3522875) (lf 7674737329858134196246) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1106053) (lf 3195211) (lf 7305676349792728727578) (lf 1106053)) (node (lf 1035927981061849222) (lf 1080992560946429963) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 125907840311491) (lf 125351036977204) (lf 125907840311491) (lf 125907840311491)) (node (lf 66528037642343) (lf 6789068426640514777096) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1269899) (lf 3408249) (lf 7453313358275015016484) (lf 1269899)) (node (lf 103915460059301) (lf 12214337590) (lf 103915460059301) (lf 103915460059301)) (node (lf 119310502109321) (lf 8855337977568157040698) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040911023) (lf 7453313342881852227592) (lf 16040911023) (lf 16040911023))) (node (node (lf 3422724115) (lf 94567328481320) (lf 909820590197129258) (lf 3422724115)) (node (lf 12550856883) (lf 819740898383806492) (lf 12550856883) (lf 12550856883)) (node (lf 16174948557) (lf 8486457146985404858440) (lf 16174948557) (lf 16174948557)) (node (lf 136905708437688) (lf 6789149493632830849036) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 103914386137229) (lf 1080966174479351866) (lf 936857581124190278) (lf 103914386137229)) (node (lf 103916399583387) (lf 1035944469373550632) (lf 103916399583387) (lf 103916399583387)) (node (lf 1810641) (lf 1103490769752735756) (lf 1810641) (lf 1810641)) (node (lf 3440925) (lf 7969885233938512265236) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1089541) (lf 3490133) (lf 972862188887408666) (lf 1089541)) (node (lf 31338833158153) (lf 116558702215196) (lf 31338833158153) (lf 31338833158153)) (node (lf 8412670172895966150788) (lf 1117009263874179124) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 108807751488355205487820872) (lf 6125012661583527231496) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 112710479093893) (lf 10470121500) (lf 6494019617145101828134) (lf 112710479093893)) (node (lf 8707709976289488437388) (lf 704576) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 129206375243971) (lf 109956934729792) (lf 129206375243971) (lf 129206375243971)) (node (lf 132507057660081) (lf 7969930263337716285448) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10182981046450943836164) (lf 94561490010123) (lf 936845486496284720) (lf 10182981046450943836164)) (node (lf 34638307581975) (lf 9150485866255372320796) (lf 34638307581975) (lf 34638307581975)) (node (lf 1744981) (lf 9150611991234194735176) (lf 1744981) (lf 1744981)) (node (lf 991297) (lf 8781478918390379118604) (lf 991297) (lf 991297))) (node (node (lf 1297071879269629968) (lf 128651921014848) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 35738356244527) (lf 900814488306352172) (lf 35738356244527) (lf 35738356244527)) (node (lf 15772475619) (lf 1103489671583268896) (lf 15772475619) (lf 15772475619)) (node (lf 3408169) (lf 6493974572352735019030) (lf 3408169) (lf 3408169)))) (node (node (node (lf 13221601413) (lf 3375461) (lf 7305766425083811184672) (lf 13221601413)) (node (lf 90068884478223274941366282) (lf 704552) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 126457260597382) (lf 954863182198341686) (lf 126457260597382) (lf 126457260597382)) (node (lf 1071986469458690250) (lf 7305649318299359805448) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 81605370723245044590002182) (lf 13422911560) (lf 8781478932684030279718) (lf 81605370723245044590002182)) (node (lf 11745452199) (lf 116561923440716) (lf 11745452199) (lf 11745452199)) (node (lf 130305886871749) (lf 1026937269984591936) (lf 130305886871749) (lf 130305886871749)) (node (lf 2007219) (lf 7453151215494289850380) (lf 2007219) (lf 2007219))) (node (node (lf 84023517546408279781031942) (lf 100064618266676) (lf 891813888269008952) (lf 84023517546408279781031942)) (node (lf 7010591510958326464662) (lf 131948911951912) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9003002017000365523092) (lf 8855473099850629562452) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3293449) (lf 6272586620770541846548) (lf 3293449) (lf 3293449))) (node (node (lf 15235113123) (lf 1117002666804314123) (lf 15235113123) (lf 15235113123)) (node (lf 4362592305) (lf 1080958476085624876) (lf 4362592305) (lf 4362592305)) (node (lf 1099008066820260036) (lf 1103489673193881656) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3375413) (lf 7305739397988488773654) (lf 3375413) (lf 3375413)))) (node (node (node (lf 9740205138888510980100) (lf 3506539) (lf 7453232293481722200100) (lf 9740205138888510980100)) (node (lf 8633913991695749628042) (lf 128654404042796) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 57730333745221) (lf 1116992771199811638) (lf 57730333745221) (lf 57730333745221)) (node (lf 1957999) (lf 8781397851398063046664) (lf 1957999) (lf 1957999))) (node (node (lf 5436088337) (lf 16107044875) (lf 7010555475006696325162) (lf 5436088337)) (node (lf 91882494582086001678942224) (lf 15301640282) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 5436465227) (lf 1035953265466703936) (lf 5436465227) (lf 5436465227)) (node (lf 7986798647) (lf 7305604284502109274124) (lf 7986798647) (lf 7986798647))) (node (node (lf 1286173) (lf 136347495333899) (lf 936853183077679166) (lf 1286173)) (node (lf 66524816023593) (lf 125351036977192) (lf 66524816023593) (lf 66524816023593)) (node (lf 136903762026697) (lf 9150666049822886068324) (lf 136903762026697) (lf 136903762026697)) (node (lf 3227925) (lf 738671709728833556) (lf 3227925) (lf 3227925))) (node (node (lf 125355869642884) (lf 128649974726667) (lf 125355869642884) (lf 125355869642884)) (node (lf 15235375299) (lf 1035922479141044268) (lf 15235375299) (lf 15235375299)) (node (lf 131407143526567) (lf 5682227753418909384712) (lf 131407143526567) (lf 131407143526567)) (node (lf 3309887) (lf 936831192845123606) (lf 3309887) (lf 3309887)))))) (node (node (node (node (node (lf 286725) (lf 3227973) (lf 7010483408616565243930) (lf 286725)) (node (lf 30239724199971) (lf 1053967664244621323) (lf 30239724199971) (lf 30239724199971)) (node (lf 46734412161093) (lf 100059853537332) (lf 46734412161093) (lf 46734412161093)) (node (lf 135805189808295) (lf 6493884492663606050824) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 900799099506311300) (lf 3309935) (lf 7453250307880231714852) (lf 900799099506311300)) (node (lf 26941055082509) (lf 524340) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729796874249) (lf 954865381221597242) (lf 57729796874249) (lf 57729796874249)) (node (lf 13503521126143398363182) (lf 6789194527430081380360) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 14026940557) (lf 85771235426332) (lf 7969822195638356869162) (lf 14026940557)) (node (lf 97318457409680) (lf 136355146301546) (lf 97318457409680) (lf 97318457409680)) (node (lf 7449731143) (lf 1080992560946430016) (lf 7449731143) (lf 7449731143)) (node (lf 2023655) (lf 7010483400919983849484) (lf 2023655) (lf 2023655))) (node (node (lf 1279038238836817932) (lf 1080963975187660854) (lf 7674755369545411149892) (lf 1279038238836817932)) (node (lf 16644513974) (lf 954873077803057192) (lf 16644513974) (lf 16644513974)) (node (lf 190221619183642) (lf 1103489669972656136) (lf 190221619183642) (lf 190221619183642)) (node (lf 3227927) (lf 7674638249566820237332) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1138823) (lf 3457357) (lf 7453313352777456877594) (lf 1138823)) (node (lf 22542605918217) (lf 1117021359777448042) (lf 22542605918217) (lf 22542605918217)) (node (lf 125908377215173) (lf 918844280247222324) (lf 125908377215173) (lf 125908377215173)) (node (lf 57731273269289) (lf 7969660047360073564168) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 42334217674757) (lf 3187075) (lf 7305793448880598712356) (lf 42334217674757)) (node (lf 97318390243469) (lf 12482773050) (lf 97318390243469) (lf 97318390243469)) (node (lf 972888033719779464) (lf 9150503897146556252218) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 62129856913457) (lf 7453340364479616499720) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12013707411) (lf 4295294987) (lf 828759095439196208) (lf 12013707411)) (node (lf 837769598262853778) (lf 918820090991345692) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 132505178546321) (lf 1026930672914841672) (lf 132505178546321) (lf 132505178546321)) (node (lf 2007261) (lf 7453250294686092181516) (lf 2007261) (lf 2007261))) (node (node (lf 8117414155484147122316) (lf 109960491499584) (lf 972888577166475338) (lf 8117414155484147122316)) (node (lf 855787295844221098) (lf 125351037190184) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 14832836817) (lf 1103472078591655956) (lf 14832836817) (lf 14832836817)) (node (lf 3326241) (lf 936830093333495828) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1409392645) (lf 3178841) (lf 7305658338692754096160) (lf 1409392645)) (node (lf 57727649128457) (lf 128653330300956) (lf 57727649128457) (lf 57727649128457)) (node (lf 56630151028807) (lf 136347495645236) (lf 56630151028807) (lf 56630151028807)) (node (lf 61030076604459) (lf 6493974564656153624584) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 7527046280383705464964) (lf 11543085067) (lf 6789194543922755797030) (lf 7527046280383705464964)) (node (lf 7449485359) (lf 16107044928) (lf 7449485359) (lf 7449485359)) (node (lf 1679437) (lf 1080973869248479296) (lf 1679437) (lf 1679437)) (node (lf 132506990543024) (lf 5534689831825006821388) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 954848892909928580) (lf 900814492534374444) (lf 7969849224932702535736) (lf 954848892909928580)) (node (lf 105015777091735) (lf 94564040146984) (lf 105015777091735) (lf 105015777091735)) (node (lf 1531270608053633044) (lf 9150639012831959007304) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3227907) (lf 891789699013197836) (lf 3227907) (lf 3227907))) (node (node (lf 2617548835) (lf 136348502523968) (lf 2617548835) (lf 2617548835)) (node (lf 11732417495893935505438) (lf 9150404810258172526636) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 8634112179769926238370) (lf 1103489671851704356) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3326251) (lf 6789140491931134230550) (lf 3326251) (lf 3326251)))) (node (node (node (lf 73735) (lf 3539301) (lf 7453376406470775062560) (lf 73735)) (node (lf 102815948431523) (lf 16107044904) (lf 102815948431523) (lf 102815948431523)) (node (lf 57729259987013) (lf 1053942375476887606) (lf 57729259987013) (lf 57729259987013)) (node (lf 16175177963) (lf 8781388844198808289288) (lf 16175177963) (lf 16175177963))) (node (node (lf 1433735) (lf 1106006) (lf 7969876236634862157862) (lf 1433735)) (node (lf 16040583343) (lf 14227816532) (lf 16040583343) (lf 16040583343)) (node (lf 114912724033677) (lf 6040502336) (lf 114912724033677) (lf 114912724033677)) (node (lf 1859763) (lf 5903633720499123699724) (lf 1859763) (lf 1859763))) (node (node (lf 50031738724379) (lf 109960223064116) (lf 7969930289725995352120) (lf 50031738724379)) (node (lf 9076653868811560468630) (lf 102258876825640) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12618104419557713788950) (lf 1117021358502264918) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3260685) (lf 7453178241490100633620) (lf 3260685) (lf 3260685))) (node (node (lf 55528357437477) (lf 1117004865827602443) (lf 55528357437477) (lf 55528357437477)) (node (lf 4765294659) (lf 8412616112101741101100) (lf 4765294659) (lf 4765294659)) (node (lf 1892455) (lf 134702523285560) (lf 1892455) (lf 1892455)) (node (lf 3522869) (lf 7453340372176197894166) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 155659) (lf 3211591) (lf 6493992588950267789338) (lf 155659)) (node (lf 88859811120685952419553286) (lf 1117018061242564708) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 97926090784102505085681668) (lf 1080966172666970164) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1108012517094375590) (lf 7674476113383164837896) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 109960827576452) (lf 3391859) (lf 7305703376888051138596) (lf 109960827576452)) (node (lf 1351106279510458380) (lf 704564) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 119310502125765) (lf 1080966172667019322) (lf 119310502125765) (lf 119310502125765)) (node (lf 132507192090799) (lf 7453277314084833198088) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 11879587985) (lf 900805696709787676) (lf 882798992432857130) (lf 11879587985)) (node (lf 131953275027600) (lf 1035913683047612444) (lf 131953275027600) (lf 131953275027600)) (node (lf 101553901283135817486237712) (lf 918844280918343752) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8121032793) (lf 6125057699778824273932) (lf 8121032793) (lf 8121032793))) (node (node (lf 86322065875085) (lf 102263910039610) (lf 936856481612562500) (lf 86322065875085)) (node (lf 34638576050203) (lf 1035937872303685672) (lf 34638576050203) (lf 34638576050203)) (node (lf 1810645) (lf 134699302060040) (lf 1810645) (lf 1810645)) (node (lf 3162395) (lf 7674674278363839266836) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1204363) (lf 3244369) (lf 7305793443383040573466) (lf 1204363)) (node (lf 57727649128487) (lf 94568469331996) (lf 57727649128487) (lf 57727649128487)) (node (lf 117111747289221) (lf 1026930672914726964) (lf 117111747289221) (lf 117111747289221)) (node (lf 66527500738633) (lf 7010438362724686807048) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 81000834017446539126980612) (lf 1105931) (lf 7969885242734605287460) (lf 81000834017446539126980612)) (node (lf 103915460010125) (lf 125356808634426) (lf 103915460010125) (lf 103915460010125)) (node (lf 50033081294923) (lf 1116994970223034426) (lf 50033081294923) (lf 50033081294923)) (node (lf 7584161873) (lf 7969876220142187741192) (lf 7584161873) (lf 7584161873))) (node (node (lf 14161207443) (lf 126452897726504) (lf 7453367408067613327408) (lf 14161207443)) (node (lf 11363446580124630417428) (lf 1035913683047809052) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 5839167571) (lf 1035937872303833160) (lf 5839167571) (lf 5839167571)) (node (lf 1810621) (lf 792710507210866700) (lf 1810621) (lf 1810621))) (node (node (lf 4228128799) (lf 116553870213131) (lf 4228128799) (lf 4228128799)) (node (lf 855786745484361882) (lf 1080989262411497512) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6913040483) (lf 1103483073842315286) (lf 6913040483) (lf 6913040483)) (node (lf 3309861) (lf 6493947550754970746902) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630814725) (lf 3391835) (lf 7453250305681208459296) (lf 4630814725)) (node (lf 32438747504683) (lf 426024) (lf 32438747504683) (lf 32438747504683)) (node (lf 98531217821732469624815622) (lf 1080990361923141684) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1630361895557480490) (lf 7969714090555602108424) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 385041) (lf 12483354682) (lf 7010591501604692099110) (lf 385041)) (node (lf 4228243495) (lf 13422477384) (lf 4228243495) (lf 4228243495)) (node (lf 44535388872717) (lf 1026932871938015296) (lf 44535388872717) (lf 44535388872717)) (node (lf 811091) (lf 6124985642184786214924) (lf 811091) (lf 811091))) (node (node (lf 116558702747780) (lf 1053936877918584843) (lf 7453367412465659838520) (lf 116558702747780)) (node (lf 105015642841255) (lf 1116987273641295912) (lf 105015642841255) (lf 105015642841255)) (node (lf 117112149942421) (lf 1117004865827717196) (lf 117112149942421) (lf 117112149942421)) (node (lf 3350935) (lf 5682272796012252938260) (lf 3350935) (lf 3350935))) (node (node (lf 11476967587) (lf 954873081494143048) (lf 11476967587) (lf 11476967587)) (node (lf 12819325111) (lf 918828887084367916) (lf 12819325111) (lf 12819325111)) (node (lf 1603338648727339076) (lf 1103500666968145956) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3522861) (lf 7305658333195195957270) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1122439) (lf 3228009) (lf 7674755349754201849888) (lf 1122439)) (node (lf 129204361715875) (lf 11543248940) (lf 129204361715875) (lf 129204361715875)) (node (lf 44535120453641) (lf 8412616117599299239990) (lf 44535120453641) (lf 44535120453641)) (node (lf 16175177957) (lf 7010510420318724866056) (lf 16175177957) (lf 16175177957))) (node (node (lf 2214731789) (lf 15301927012) (lf 7969885243834116915238) (lf 2214731789)) (node (lf 26941055115281) (lf 131955623329876) (lf 26941055115281) (lf 26941055115281)) (node (lf 130305886822541) (lf 131948912230464) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007269) (lf 675616916899020812) (lf 2007269) (lf 2007269))) (node (node (lf 85232590831888008332066826) (lf 6040223755) (lf 1071957873766760504) (lf 85232590831888008332066826)) (node (lf 66524279136309) (lf 1053944574500093992) (lf 66524279136309) (lf 66524279136309)) (node (lf 66526426882121) (lf 1080992560946430042) (lf 66526426882121) (lf 66526426882121)) (node (lf 3211535) (lf 6789122476433113088020) (lf 3211535) (lf 3211535))) (node (node (lf 125905692565667) (lf 1117009263874179083) (lf 125905692565667) (lf 125905692565667)) (node (lf 13624713411) (lf 9150503889449974857772) (lf 13624713411) (lf 13624713411)) (node (lf 61029808365639) (lf 1103500669115629636) (lf 61029808365639) (lf 61029808365639)) (node (lf 3440955) (lf 7674728322658879438870) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 548883) (lf 3342663) (lf 7010510430214329516058) (lf 548883)) (node (lf 127005875364007) (lf 1080990363735162982) (lf 127005875364007) (lf 127005875364007)) (node (lf 117111478853827) (lf 116553870213172) (lf 117111478853827) (lf 117111478853827)) (node (lf 66527500755045) (lf 6124985639985762959368) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 352267) (lf 3539315) (lf 7010591500505180471332) (lf 352267)) (node (lf 103915728511147) (lf 15704342580) (lf 103915728511147) (lf 103915728511147)) (node (lf 119310502125705) (lf 8412616119798322495546) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040943847) (lf 8781442887394336833544) (lf 16040943847) (lf 16040943847))) (node (node (lf 1204243) (lf 1035913685531148316) (lf 8781541985277836836906) (lf 1204243)) (node (lf 3959857203) (lf 9150359765465805717532) (lf 3959857203) (lf 3959857203)) (node (lf 14027432137) (lf 954873077937373256) (lf 14027432137) (lf 14027432137)) (node (lf 13872496543862660726840) (lf 7453223273088327909388) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 103914654638229) (lf 1026922978950807610) (lf 909835983359918150) (lf 103914654638229)) (node (lf 1414162721943142426) (lf 1035940071326973992) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14832803997) (lf 1103475376589717516) (lf 14832803997) (lf 14832803997)) (node (lf 3293467) (lf 7674728321559367811092) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1597587) (lf 3391829) (lf 7674737332057157451802) (lf 1597587)) (node (lf 31339370061861) (lf 10469507100) (lf 31339370061861) (lf 31339370061861)) (node (lf 7822338331541218279556) (lf 1117004865827602484) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 66528037642281) (lf 7969669054559328321544) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 112710479126669) (lf 136348770959367) (lf 936838889426518052) (lf 112710479126669)) (node (lf 8707655931444491223180) (lf 13422362688) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 99739700883462732043010058) (lf 9150666026733141884986) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 132507192107217) (lf 7969885227341442498568) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1220629) (lf 131948911853579) (lf 7674737344151785357360) (lf 1220629)) (node (lf 34638441930791) (lf 8412616103305648078876) (lf 34638441930791) (lf 34638441930791)) (node (lf 14295916739) (lf 8486529204579442917448) (lf 14295916739) (lf 14295916739)) (node (lf 1958079) (lf 7674674273965792755724) (lf 1958079) (lf 1958079))) (node (node (lf 1318945) (lf 9328869440) (lf 1318945) (lf 1318945)) (node (lf 103916332482716) (lf 1117021358502264872) (lf 103916332482716) (lf 103916332482716)) (node (lf 15772459235) (lf 1103490770692259866) (lf 15772459235) (lf 15772459235)) (node (lf 3260711) (lf 7674539171474529533974) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13221568645) (lf 3539291) (lf 7969822190140798730272) (lf 13221568645)) (node (lf 58827831894059) (lf 13422362664) (lf 58827831894059) (lf 58827831894059)) (node (lf 109964519030918) (lf 8486340043499488362550) (lf 109964519030918) (lf 109964519030918)) (node (lf 131407411962027) (lf 6493992579054663139336) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 385055) (lf 524299) (lf 7674674288259443916838) (lf 385055)) (node (lf 11879702695) (lf 128656283091016) (lf 11879702695) (lf 11879702695)) (node (lf 114912724082885) (lf 1117004865827602496) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023669) (lf 7010429357724455305228) (lf 2023669) (lf 2023669))) (node (node (lf 10256777031044682629126) (lf 1116987274648551468) (lf 7453376419664914595896) (lf 10256777031044682629126)) (node (lf 135802505322663) (lf 5771788328) (lf 135802505322663) (lf 135802505322663)) (node (lf 9003002018649834406084) (lf 1080980466318393428) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3211529) (lf 7674521155976508391444) (lf 3211529) (lf 3211529))) (node (node (lf 12013854883) (lf 1035937874786959432) (lf 12013854883) (lf 12013854883)) (node (lf 35738356228145) (lf 1026915279751872556) (lf 35738356228145) (lf 35738356228145)) (node (lf 1603338648727093284) (lf 1103490771497566246) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3260721) (lf 7305703369191469744150) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1122313) (lf 3391851) (lf 6494001601647080685604) (lf 1122313)) (node (lf 8633859947400709554314) (lf 11543429164) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48933703852101) (lf 9150539923744552026166) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906676909) (lf 7674593206973476683784) (lf 15906676909) (lf 15906676909))) (node (node (lf 3288473609) (lf 15436177510) (lf 972868785957175334) (lf 3288473609)) (node (lf 62126769446953) (lf 15704342614) (lf 62126769446953) (lf 62126769446953)) (node (lf 8707854109071898132620) (lf 128649974726720) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8121147479) (lf 6789095450437302304780) (lf 8121147479) (lf 8121147479))) (node (node (lf 102265051635850) (lf 131950455947316) (lf 7969885257028256448574) (lf 102265051635850)) (node (lf 35737953542185) (lf 116553870213160) (lf 35737953542185) (lf 35737953542185)) (node (lf 1549304248486494280) (lf 9150621013826612281444) (lf 1549304248486494280) (lf 1549304248486494280)) (node (lf 3326223) (lf 7674566191972782178324) (lf 3326223) (lf 3326223))) (node (node (lf 1026915284114751620) (lf 136347495612427) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14161600707) (lf 94564040491052) (lf 14161600707) (lf 14161600707)) (node (lf 108203214782563847118798886) (lf 134703462809670) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3211583) (lf 7969885235038023893014) (lf 3211583) (lf 3211583))))) (node (node (node (node (lf 1138821) (lf 3244363) (lf 7453250302382673575962) (lf 1138821)) (node (lf 1035927981531652230) (lf 1080992562758418538) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 125908377182403) (lf 126450682822708) (lf 125908377182403) (lf 125908377182403)) (node (lf 62129454243913) (lf 7010429355525432049672) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1400971) (lf 3449251) (lf 7674674287159932289060) (lf 1400971)) (node (lf 95119232770189) (lf 109963377180726) (lf 95119232770189) (lf 95119232770189)) (node (lf 119311039013001) (lf 9150485882748046737466) (lf 119311039013001) (lf 119311039013001)) (node (lf 1080995317913796782) (lf 7674674271766769500168) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 5570207763) (lf 3489988619) (lf 936842187961401386) (lf 5570207763)) (node (lf 12282388643) (lf 837755296893321244) (lf 12282388643) (lf 12282388643)) (node (lf 14027432081) (lf 8634031099575349706824) (lf 14027432081) (lf 14027432081)) (node (lf 1121531563521802424) (lf 7010510422517748121612) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 6936696433977169445004) (lf 1116994970222805003) (lf 972886378143219782) (lf 6936696433977169445004)) (node (lf 105015911276715) (lf 1080980466318344232) (lf 105015911276715) (lf 105015911276715)) (node (lf 1810593) (lf 1103492968776024076) (lf 1810593) (lf 1810593)) (node (lf 3178785) (lf 891794097059708948) (lf 3178785) (lf 3178785)))) (node (node (node (lf 872488965) (lf 3539285) (lf 6789140497428692369440) (lf 872488965)) (node (lf 57728185999397) (lf 10469687324) (lf 57728185999397) (lf 57728185999397)) (node (lf 8412670172896167501956) (lf 136347495612468) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 108807456308923179341512744) (lf 6789095448238279049224) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 112711552835717) (lf 1105960) (lf 6789167522324991524902) (lf 112711552835717)) (node (lf 1433647) (lf 737344) (lf 1433647) (lf 1433647)) (node (lf 112163810721930) (lf 109957203165248) (lf 112163810721930) (lf 112163810721930)) (node (lf 132507124990160) (lf 936823496263729160) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 10182981059645083369476) (lf 837764098019508268) (lf 972874283515314224) (lf 10182981059645083369476)) (node (lf 65425170161703) (lf 8855473069064303984668) (lf 65425170161703) (lf 65425170161703)) (node (lf 46734814781461) (lf 8634112164368642523208) (lf 46734814781461) (lf 46734814781461)) (node (lf 925761) (lf 7305793435686459179020) (lf 925761) (lf 925761))) (node (node (lf 1297071879269613584) (lf 128649974513675) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 35738356244511) (lf 94564040212524) (lf 35738356244511) (lf 35738356244511)) (node (lf 15504007363) (lf 1103490771094913056) (lf 15504007363) (lf 15504007363)) (node (lf 3162411) (lf 7010483406417541988374) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11074183301) (lf 3391845) (lf 7305793446681575456800) (lf 11074183301)) (node (lf 90068884532267570048622602) (lf 737320) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 126457193447558) (lf 100061330014262) (lf 126457193447558) (lf 126457193447558)) (node (lf 1071986469458690218) (lf 7453223270889304653832) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1187979) (lf 13691314252) (lf 7305766428382346068006) (lf 1187979)) (node (lf 12819226795) (lf 125358016593996) (lf 12819226795) (lf 12819226795)) (node (lf 112713566560397) (lf 1035944469373550656) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023651) (lf 7674512144379207122956) (lf 2023651) (lf 2023651))) (node (node (lf 100065692762246) (lf 102263909990452) (lf 8781541992974418231352) (lf 100065692762246)) (node (lf 9076653869361651925158) (lf 136347495333928) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9003002018649834291348) (lf 9150639019429028773972) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3326217) (lf 6789095454835348815892) (lf 3326217) (lf 3326217))) (node (node (lf 8338730055520019054755) (lf 1117002668079775816) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4362592289) (lf 1116987273641459756) (lf 4362592289) (lf 4362592289)) (node (lf 1099008066820260004) (lf 1103490772705525816) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3391797) (lf 7674674279463350894614) (lf 3391797) (lf 3391797)))) (node (node (node (lf 79791760605864921497911300) (lf 3539307) (lf 747687705076613156) (lf 79791760605864921497911300)) (node (lf 1417261) (lf 131952938975276) (lf 1417261) (lf 1417261)) (node (lf 48933166948361) (lf 9150639002936354357302) (lf 48933166948361) (lf 48933166948361)) (node (lf 62129856929895) (lf 6494019600652427411464) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 5436219409) (lf 16643981319) (lf 7305703380186586021930) (lf 5436219409)) (node (lf 91882494649641645491191824) (lf 16107044954) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 5436465223) (lf 1053967664244621376) (lf 5436465223) (lf 5436465223)) (node (lf 7986667575) (lf 7674539165976971395084) (lf 7986667575) (lf 7986667575))) (node (node (lf 18143888236565) (lf 136348770959412) (lf 972881980096708670) (lf 18143888236565)) (node (lf 1515702) (lf 126450682822696) (lf 1515702) (lf 1515702)) (node (lf 16711885001) (lf 9150639029324633423974) (lf 16711885001) (lf 16711885001)) (node (lf 3277077) (lf 6789149498030877360148) (lf 3277077) (lf 3277077))) (node (node (lf 1368103) (lf 131948912263179) (lf 1368103) (lf 1368103)) (node (lf 8338874188302428700867) (lf 1080958476085837868) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 127008828350631) (lf 5903588682303826657288) (lf 127008828350631) (lf 127008828350631)) (node (lf 3350935) (lf 972859989864153110) (lf 3350935) (lf 3350935)))))))
set_option maxRecDepth 524288 in
private def p37406 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3a2260c0a109811db603380dd0eda229c3aa807f000e22aa98ec30501d14a2e06e928b02ad204606e876d0ee2229c44c8755102201f4004844aa637041498b53198d5a144a98bc07305ae03a298ac47b0a194c4e28e86c6a60306cc04a9300a6230f6c592530f867a1ee2980c121067a4aca262d30109894c362e481f6a61700fc0575309a56a1f0a982c4fd00ce0fac982530780ce4c16237844ca5fb4bf406e53039056143a980c02d01d14bfe08382bca5fb1dc495a807e8eef1ddc06e52fb80ce055a97cc33504314bde95a882ea5eb1db406e48aba4b20832447c8ab111e1b52979c05f02894bc60338227008601ea977d2b50fa94bb607a822d05861ee2975c8850f4a06ea974c067008a120403e526987b60c023dcc067252e21643dc820b002a001c934529780ce1d743c59296a5134a2410747fb910a1fea973c27f060d49c600d80dd24e21d123e2c8590f894b960388160900f226440352e3839e0ae240bc7ff102d4b863fe88590f2d4b7e91e92bca5074a0c06e52dd80b60a7c96dc1cf03e51dbe3b780dca4e70e3c06e927302d9475606e851323aa1db296cc2db0d7d4b5e0828306a56f4adc0dc527d839a49f296ac05f25a707340f952d180ce03b4055807d259f4ad43b2425b871e096a925c07324954b3604b825a8fdb22ac3f652cb80ce03d40d681b902aa4a343d152c980de014c92352c790661ffc3b547698f8a21643b452c5820a0a9c18352ab8136041415392aa8e9b1d3441952c3952e2bb409c8a46a5830b5c10c524b85ae492a427c8ab109d1dd63ba80dc906f22ac41b52bf862e0cb295ec3170655493e081924e8ef71dec45487568f6304043d852bb82ce0e521a3c071068d0e5618b83948f83037493887c08f7f229c3df52b991321ed295bc7a3256b22643ac52b180d608b495852b380d20374945815c872b0cac91b83948fd722b43f547d38f821f4c17e52b1808201ea3b1c8a90ec54abe92982fca55b174492fc6d524be2172955c05b01854a6604b806b03964a6412e87b3255322a43e05289a5121ed2953c06b25314a960d581812547037405692838eda229c3b047b181360144061474f902e1d3606e874f0eed1d0e3d887b90e861d343aa881525054a863b880dca5074a0c03f529f81ba11343b8929d9132204294dc7b910b2205294cc1cb04191d2603480f7048603743b687710e861d243aa8787252f01ec0028154a50b4a1406e529581560bec3b187d391521f4a949c05301094a460298086a51f02840745287a50e0372946c8990f0d4a2e3c3928991321dc2943c77323da0552942c77505fe1f663a687d8a5070024226524f813606549274783914e1e0a940c069008603d493fc07b24a303749288754a4fb0b8c93dc073068a08623cac8850f2949e62468438a4cb49943d852778362055293ac8a70f611e464548790901b229c40652738f2249c6454876ea4df0374928879e82ef02740bb526d81ba1db43a1879f037549ae08080848f131e2444287b6a4d3055403d92678f0649964538754a4c71e84930c8a90ef5497e456888c83fb027c0fe525d8142131292dc74d0f7121de4558876868f0d1c0af52598f7203743a6877483fb0b7c13c41f583ea008c0fe5257893a022a0bdc09d02f549560e5820a82f704ac0bd525381ba1f44928c8a70ed9493e02c80c2a49b01cc171924b839a0862045c06f01154926012803903e5473e02b91cea48f04240425245813a05ea921c6910e71490637884210b2a155a91bd2370fd5075e0eb81d90dd51c6e376857d0e3548fe05b84faa47b22743efc8ab0fbd48ee8f5803aa473016c0fb47e9915a1fa291bc8ad0fb948d629885449123224436a4839913e20e2426c84d115a1e6a919c7010e7148c6380871d8dda1c72917c701243d1d4e3a9884d0b0948b628e86bea457161c1ca885510b61fca914c5430b0a489e41a9225915a2132911c72b0b3a1afa910c10f060d487e376871a8ea3158c25a88430b0a1d44428521d8ac620d4420c8ad1081486e90b86ea8fc3227c3f052198a66161a90bc035006e171a90ac599016e07040d2521383ba0b8413b521185be09d2907c2dd04ed48362ca8675085a13c2905c56b241314bc2a15207804200dc21b520587520eb404f81cf05be09da901c1cf053a09d2900c06f021602128ffc3f5097d47f605083f5098947ee8fd8ebd08da3ada8fdd1f11d7e11c475a51f9828a00d40fc51f785fa47d63d888a70fa147ce1d883aca3e3120c2358eb8810f01bc084808680030024002800109fe11ac2b0844b02ae47be40991ed910a1e224c9c09f075a264a8f5c1d103a61baa22bc07508ad32de60283b1196d47a635f86c723cf0b6c07451e58b2213da390c7030e41478e08491e180de02128efc10900de127404341478246051a8eec59109f51c8e2bf8722a3b71bb4380871ea3b301bc0858088a3af043c18751d5914e20aa25fc0a1097d474e2ce8730a39b02841f791cc88b301d424683ed08b14746037849508b1473e037810d0936021a8e6c4d7097d472e24a8456a39316641da8730a38f166439851c585c209e28e1c1d504e9470625a864ca37f227442fc8ab10bd1b6e36d8679237b164439851bb896a162a8dcc605236146de29280e8a36b04cc0ba51b38a6e14e401d51b183aa0b7411051af8a661612245c4490915) (ReplayFast.packedGroup 6 0x4f8601f847b099e4f7e03e93dda59e02b29edc8330a254f663358662a7af1d6497853d5804247829e9c01f23c14f462db85dca79f199c9e6c68d0cc14f2e16d8306a79301c407446bd8d7a1cc29e3c2cd25414f16280885aa7870e3c0d9816ca7830ed433982baa77f0b6494153bd8b7a198a9ddc3e708954ee63388730a76f1d6403d53b58bce116a9d9c1bb015a4ec63b187a0a75f0ce49af53ad841a006422653ab80424b929d4c2c30bd61a9c34153a78b6e198a9d2c77d0ec94e8e930813ca743199c331539f830206ea9abd2b50efa4a349ab807ca6c700fc0769362a73b0c5c1c9539b899e02b29ccc43b0cea47929cbc15723da006a9cac69501d14e4e1f68456a72347ac0fb538f8dda1cc29c6c395027547de16185eb0d4e47dc1064641841a1ecc3dd8805102e21cc209844f0ada1902981c85b26054e2e3fa86d4a71317340f653878a8204f29c2c3ed08bd4e0e01a802103e54e062f3845ea6ff4ad403f537d87da116a976c0f7090a4bb29bdc74b0fb94de619a837ea5374a6c3e1537787ce11329bac4eb018d0ade1bc8a9885670adc39682b2a6e7146436347d385821f4c12e419980b6040c1578199018521164228892a6e31e0c9af536f87160f52975c0ab25d61d9a9b6c3ed08714dae08384e7018d4da61f6843aa6cf0f8c95b53658cda0ae29b1c0ab0ed209729abc13d0ad6055a99dc2fd0e7e0bea98ac19903361cc2985d3010e614c1e1f983f10dd54c0602d82b109de031a97dc2b126ad4bd603d926726bd4bb635685010a1d1fa63f487dca5a3014c8f052958586088c0788049050e4a52952c531080e150a94dd2b926451fde95487f686cb048c972435d86ba1b8c1b25299a53611323b8c0730ee14a560499294a48f024c92348ab80d622aa944c06b25114a4e07792a48e8701b43a15281835a4a023dac06b0f69096e04b825aa4d303e498a51f9858a49a28f8c2cf2601264e04992d0915b02744c948a980be47e2453c1ad2675227e03a9282913306b497d4897835a4bb244ac4ff260d2246049930a91170b2494c488980be07ca443c48523e11c8e376872280ff019c03f407b80ce01ea040c067010101f6033807c8107019c041416d812a05b2105c06b041502be04980ae84bb025c12e416f812a05ba0b8c09502e1113e036844e889b01b422640ab812602aa25cc0990971112e036844a88a701b4229445180da1142108c06b04210836035820c841f01ac107415d80d205720abc06902ad0566034815882b701a40ad415580d2055225bc099096d12ee04c84ba815b024c05640b1812602c2130c09704c1097e04b825e910b01c49494881913e2242421c89f1085218644f88608e8f22643a3486f913221ba3d6c8990f591df644c877c90b7229c97a4741914e1d0240dc8a711012006453881a8feb20043fa47e790021f9a3e7c8010f9d215642d8854908b216c422483d90b620f2414c85b105121ee445887a90d7222c43548279116209a40cc88b1031218e44588628e9722b43a54875915a21d2434c8ad10d11ffe3ff888890e71ffc439484b8ffe212a419c7ff1065202e3ff880a90b32164443487190b221c23d7c8590f5d212644288488f4b22143d2474591521d12402c8a910091eae45487aa8dab225c36a4893912a1b52446c8930da91d2e44686d480371d2c00d47478e8e006a3a2c74500351d063a0801aa56f03d403392b6a6c30e3c0d982cb07854c8e0359322a6bf048493bc06924ed4d4e0d59352a58301cc9605213813e484a907c09f241d484604f92108e431bb43905203813e480a8e5c0752395032e04d80ca818f026c06345df8dde177a8dcc07323710866039821889870284261422180e6088210ec0730439086e039821a843f01cc10f427d813e09f213ac09f04e909de04f827684f3027c13c51c3813e470a13dc09f04f515663788558811b01bc04640c581360312061c09b0185032604d80c88bbb1bbc2ee45e58dde17922f0c6ef0bc1178e37785e28abf1bc42af455b8de2156a2abc6f10aad1576378855c811301bc044471f8dda1c7a8dac09d236905d604e817482f302740bc445b80ea116a22ec07508b94d76381921ea6b70fd422b51d980aa47628efc05723bd46c603991b0a6b306540d05357855e1cc29aac2e701d11d663ac88990f4606ea95bd2b700f54d4e04a811b02fe05b29a8c5c300754d3e091815ea69b19ac398534b8fc61f2e44587caa56303dc95853498cce1b1a0d0c1030385058e0388162833f0684397819e82bf01c40af5347858a03ec1ed82fa8f0f01c43c353458cf213c29a1c27f03e54d0602d81f288bf01d422f533f87620eaa92ad2970ffb21643fe47b5859e06cc1c7925507961ed444c87f890471ffc411478f914e1e3a99ec09301e20a1c02480aaa67704640aa5339813a4a0a99bc03908794cd60e681f6a66711b494f47c18f8209828e2c09f23891dce0378055011103763b980dca4d70144037926aa66301548f152f980aa4802941c11301d1021601580230109491e94180ae8f0f1e1c0af416180e205843c3c021248d023e02b808e8eff22143bf477180ce0374033877111321e1c97c8154a65f1ab4287532d87b606e2995c5230d8d4ca625a8b8aa64f025c9595325901a1d52944d28901b94c8e1649254a643044c98f481d9152207298fc09f05aa)) (q (ReplayFast.packedGroup 6 0x218c3f385d50da20cbaab7c5b10b9d1b2e36586cd2a3155b6204862f0b9d55ae396872b034a068c02c80c6a93b16dc9d3949d0cb955a62da85dcaacf1344ab2c82910c9558e2db82650cbd52562d894950c91558633f85b30c91557e1da867901820ae2aaec419085600eaaadc1e705da0a4aaacc05d01954ef6050809f2779555e85f90d50c8e4372aaac375040a436aaa9ca190c4224eaaa8c5b10ba25236a468866a7f74fec03f554fa2123cec1419126a733028404d8033003e4e64279554d8b7a1a5c33252438e0e490aaa5c7030e3955261f59270aa8f00c410c55458af6476a7b6c5911ed9550e28b85aaaa6b028404f93a7013600cc00f866b2a693dc63338f70aa831034449c8932a7f20f42a1553d907a224aa9dc66f0e6154e62cc84f69edf081480a4f5f9ede3d7c0c08ed4aa6f199c3304f6d8ce23db2a9ac4f909ee145c21d55338af2155aa98c5d12a5f218c3f1552d862a0cb2a95c5052a531a1ca93c8590ee94f4e06f93d2925b1f7c95e4921924207940f5892c924324840f389729edb028404d851d09ed3c0e2d885d09deb027c77a8f030302060c7b64f039dea026c04f8ed102fe3c0aa92c62d0ba1548e2d882550c95548625a8584aa3f22f4465813911c954760b38a02aa3716c412a84b50c9d54662a2832d2a2f1f9c41f53f5813600bc00f809d27ea067aa89c62d1275400601f807a9de7026c04e90011eb606147795443a86a0aea801c8630b9d3d760f394a89deb026c04f809d1dea400c0c28f5ca79b140ca2152cf81ca037c1854f718142027c9e64ef99df23c1ea898f7103063c1a77ccef9200d224601f807d259e224277fc18502fe3bfaa8ac68d0d853be67b081851df1544e0bf81811dad544616e81d50435543e24082410b9a2e32a86d26702a9542e16b9500aa13017406355078d921b3c2b141db83b6077437555058dd607741d65503812e0b043ba5501839a086aa7fd491076a0312a7ec06b038e1d02a7dc50507d617cc22954f9848e53a486d54f781e203ec6ff54f5820a0a6406354f3874605e226ec59109ba1cc2a78c10f01d153be16a829529db073c13a54e9a9d23a5411890cca9d73cec0238f90a9d3091411582431cf5539e31786291a81539630e86230c2e34eaa71c5b10ba95386a6780e9013a0eb2a6fc4cb09923b62a13d42708955376332866b097d536e08881031dbd536601f94d7899602b23b4c2830ed1535602f814a8ed302ac3b492cca9a706c4090816c801b141432382cd01e6132c05687610f7e200425c84bb001a0064a28816904c1534697b850ea70f01349c346858c8e1a12a67c09f05be03a2a66d1fd23fe532e335865e8ef711fc2a0877b00f9532608c81211d911dee3bd813ca98f04c4922528b80d24a2aa62d3092599530e14194c183964b32a5fc063007552f638586eaa9770b040e4828104b952e628385e9089952de3568300a96b04ac0af54b387460b7c1ea54b187464842a57c2ad0623041406343098622038c18454ad8b3203040d454ab8b66223aa54c5af0ba14ab62d792aca94f163c39854a58b1e155aa51c7050e39053e09281788293053c0108148a94310042a1549f8dca1772a4ec2e12405526e3338730a9330fd422d54978cee1cc2a4ac5cf10c221e2a49c66f0d8d51ee2dd81ef0bbd10fea3d84d4886b10d4012843ea923041c063548fa43e1b7c2ef548d8fce0caaa45c83710be173c3678542a913109c2af5487821e47a2a42c5230b550fc637285df0bba018c1f88436a90721d43e45481885a178aa3fc26b23e551f62db865ca8f721d44125479884613eaa3bc411100a20b2a3ac1430ab951ce2dd85b900754c76181931ca8e30ec4398546f838203a2a36c2f3051d51ae299858c830f04e40c354698f9e0a42a33c09501321622a32c6d90cb9518e135865ea8c309ac1d3545f904e214a1cbc317072d51760e78276a8b7026404b9456a8b314a407454578b62193aa2ac5310b15514e0358815253a496c95080110419514604c850510b5513e04d810301d15136396872f09e1512e1f6848f08ad4ec60dc93b10155512602e80c4a88f0e3c1e55445898249741f791dca8870fac23a9441889a4c9403f4f2b858e0b4c795543f838246d2a1ec11101d150ee023806901de50dc45394398f061d82a1bc18501550f0e16283db078550d637781f8a867011407b8247090201faa18c5bd0cb950be16283db0eea1ff41e1542d81e2133402580aea857164c0d45429808a11a42269427a64a01f2a12d133227211fc896513388d211cc899542380a20312a10c02902e9507e33c84f8a83b1a942f48682a8371bac8f5803b0b7207eaa0cc3db035e4adaa0bc1b5067a0552a0ac0f30096133c057541389061c5432153a78cd24e9a3e9c28103921f4a94dc2c903960e3c19e929aa823127c04653518b8a4d42a07c037024e04a422f940d8bf61804375540b8d760c3aa04c5c70dd5501e39686bea80b165c398540385561cc2a00c51701114ffe1fc83f70dd549ce04b82cb24e51f0604b82cb071e1f029fec59109e14fee932820ca7174e2c1c953f980b205129fbd307086d4fd60a5859703494dd61569374a7e70ed418353f1910221442c253efa43e0e2294dd29b04c14fb608781c2a7d7071c978926504154fa624b8088a7cf00dc22f53e5805e057a9f1c33502c5) (q (ReplayFast.packedGroup 6 0x11840738e271d5a582450a846f08d211cc8358ff105ea3fdc8c685ab2c2e475caf487309fef1184237846908e63fc483584752322587439885a501ce038403980710056586c85c907521ee3ffc021822701ea06b403d87550eb649d43d281bb1fee0c3435d91ad0be656627fbc3b10556561c7a6818120793fc6b0a859d23190bd6b048a151c4e3ab47fb82f52c2e16aa17acead2c1228547fb847308d2039c03980710b4a0bd48318ff121ce44cc07a81ad112e08b4161930f066a45c41ea873707360e648c99031221a141c2f9809522ef072c45542f59d5a582450a84731fee169423a80e700e601c483a90f71ffe44fc07a81ad112e08b4161930f066a45fc1ea8737073247348d69121234e141c17a513983d60ccc889d52f0bad3fde230846908e641ac7fb8df4a0d7571c6f74ff788e611d423484610e6258748c84df588e611d423791a8942b3ab4b0480751f3a389c756960908c201d403980710b3a16949f98ff721de41ac6fa80f5035a467c240823523065874398911322720b0c98791770e6e1b0430891a10bd61a9c50a511380ea00acb0d90af008601d403990ef046a039c070807b0eaa1d5c93a87ab22260c3435d91a10bd65662889c1c704fe0a5c0f691130c324a9e16492a6ac370a9444453f39d5a582403a93a52c12122423f8e271d5a16942ce846100ea41b48c293f32c35587607084e52bd214aab0dd22f07054fce03880751ff237dc03990f101ce0384014801d066a225c89d93f30a5613943988145076a0c329f9c0751bee039c0708029003a1af49f98144a7d7089c9f5561985d608b4ae851fba3f63b0403a806f23f611ac75f5617805200740cb8144ac2b00b400e85552c27164421b56099d5a01d4038806f2c123a6c71695ff1d415846721960f876205e2b06c0e1003a53fca4892478ce61cc2223c2c3038e0a1c92380af088e1d9495c820cac17088cad156099d5a581e9178388ac0b06b40de55e58d2e1ce2ae3c02d003a1bc4377843a9d5b168471395c72c0a3ab4b03846300de579475856079c4e571cb028ead00de3afa756c06f08da119caf28eacac0b571c713807500de3ad4b0284792bca3aaaad9c7092b655816ae3806f00ea3ae2ae3c5691c4e581424084692b8e15ec48088e70dee1c5c44d88410ac614cc47556059c4e1684ae3855300ea58148c08475231d581603a846f2c07121c8c25601805a007421d8675086d418682f846f20c157962a995c6a3373abc2338ec09f3b3e742428487233d3e768cd84892339389e71380751f3a3e6c03a806f1c47388c2438f9e9f3b389c03780751c463e7c24485a11f39389e713846f08ea11cc7d485a11f4d389e0378e2708e238a2713c06f1c4e1684af28e24abff158447355fd90264a748f692a1001e055aafdc4671d5957e62da85de9d2b3a5473d5293812a4a4aafbc2cf261d57d63ef83328c23184436f860ca74b4e9424495f388e645729d2d15b08ea45aa8a6d14d090211a48ae514da29a11d48aa500b830a4e9277ecefd2016060c7854efd830a05fc77e55f18f060552af7c4ed280557a6016801d0ce219bc21c55c18e0e570271dc02d2bd137fe0f492bc9bfb37f46ff81831c7537f60c2817f1bf957b642f95eb83d6175a9d2c0ad274a04f2af4c6710cce130aaf3c07500de3a6c2368ea2abcb01d40378e2908da388aa20c019000e5102af1c73706cd578603a807100de38e42368e32abbf121c83655dd898e10f2aedc66f0bb95766022807d2baf10444028756abab16bc2e755d388de11ec8a64209a5e21d54104885aa8530f9ca1455d180ea01cc0378e7320f741ec11c90c8ab9f4dec19555cda91a52a2ae5c31503d216bca5486fd24bd5726382871eab8f00a400e814aab8b08443c4815c9d2b088c74a48ef8b2e0cb419581370aba10b447781eb118a52b61da94acab871f7c19655c180ea01cc3488610ab7f11d47fe55adab5a10ea70bc5ed1c2d56f603a807308ea08d487655bb91e656b447755b9845e395aa05c0e701c2502aadbc8c9257a233aadad517257d56ce0398071079e0c741b355b191e6236c22488e6ab5f08b4113908aab5b01d403995ab8b6a183a84dc07500de3a6c113909aa8871ca4a2155a9a3c2008c10c55a78eb6204c237844b001201f2ad2c6590cb618221e1c1af0785568e16188aa8e871d0c10655a18dca1ba40ef559f84fa09dc18e959d87620ea2acdc3e708ca112aaccc1c72b2f0b4410655958b2e155a9bfd37f105d0be602882f8a4af015c92b455b804a00b401980392366156a40fc807103d564e26f959187de12faac7c7090e711e5e0eb82188ed30e3c141879702da001400a87688f2f1e5c3ca87c50ece096c00380aaa38f0ecc8e3476985821da2ac6c1b102420572ac5c3fd0dd5562607080df07de018401d552785920842445c061087210f42a984a88f8f04bc0af42f98202022217ac06d0be60bbe04c864703960bbc455820d11161eec17a87ff0d050bbe177825d0f8e4aa43ff876f05f21a0a177c2f105de549c34155878322053aac2c1a528560494922558390f6214aac0d44523c955fe43a87dcaafb4b941b3557b8dee1cec39e8ceeaaf312b432445cb8fba1f9c3a588a50b961c5aabbca93148604e4574557580e24b9401780e8aae701cc10d803101d155c6029808a865f102c2a4883b107e) (ReplayFast.packedGroup 6 0x71c3ab874524c2100c09e905f0a7a10da275c0751e1603b40399047008213aa3e1d05f08f641a22b1c0751e1603b40388fc100e6411c02080e701c200a40be8efd02f20e2c3e1905d036a0b3c987822720820c1c13f82950ac641323e1c02902f20e2c07380e100ea53cc82692e70ac701cc03a904703960b2407692cd0f8613ae95a807b046a41b2157c2f500ea01c40df8fc1023201cc823888700524ac416187550f7e1e0ca0b905d055e05f42758f0b1dfa53cc0bc904d0716530a275c2f5110e06fc03a82af02fa01cc82392b10eba1f64161822d01ee038400e80c304fe4cea202c487090241a4273905e855f01d40388fc1023201cc82392b10eaa1d5c930876301ee01042308065027a14f4157906909d6417c2038405015a23cc785904d25ba4104a7e8099116a136483344eb80ea00b400e8437098e139c0568f0a855f01d4aef41bf85ea221c03a807300e203d42758563055e21040d68fcf1fae4ac43ad87a507c606fa420c88705ea03d4020807500e621048769137045a4eda420c88705ea03d403a8073090e06ec3d192b510824ac4878484180ea44ea2b2c53d02790abe2b182af110e03d417a804100ea04dc070807300e2159442088c51bbe434c7ee95d3035a4edc2c9942b2616426a462c841110e121c2b182f501ea019446281ad03761e8c9469379114d231603a80711ff121062b2856309d6221c17a813700e201d47fa811901ea010423080e701c200b400e8307295a467424095bd230201ec21b87570a7a4e8a2b2c8b90ac713ac44382f501ea038403a807300e200a400e817d030a05fc2b190ed1fea3d1481b81ad018605e413f838b0aca4aac14c90ad22224bc40e382c9298915960148179071601c403a8ff500e643b489b8565256208b4987875522ea1efca7994c12221158e17a817d110e11eca1085628acb01d401482c3059e0b2489594f321fd158e0bf817d01ea01d4070807300e2019400e8db71dfa40647d9902f018a06b427684df09de40d43a6809909fa408c95882c324a10abe275888705ea01d4070807300e2007439687290e5e45c42b1817d02fe159423d848723063bf480c902f018a030c26f82a1055e40d43a6901d2022026427e8fb321de0b24940456580ea3d146d890368ac713ac44382f501ea010403a80711172158c7fa8841035a4eda2b1c88705ea13ac39785ab11720ed41d99171008204dc070801d08f6121c8c1819f018e158c2b24841876a039c0708dd68acb15a407a88c511922384473852f11d6150c41a883f244a21043f385870aca56dc0d881e5276d158e2b4857b1192233c48088e7062e1bdc38b889d11361f7c42088ef0a5a158a8c1c0751b623d1a8b8c2f5026e00a4051818511720ecc922819ea267039c1cd83d49baf0c1c9f990ee9b630384014801d0326583c06144eb80ea01c46eb81ad03563ecc8188dd7035a01c403a8db105ea04dc23091d30b3a460c27581a911711d1e9468119114e08043a350efac3201d4ae88eb7844e423a6ebc88705ea03d4020813701c200748eb87a3256a01ec8fd8eb71bae53fc28e88b901ce038403a801d005652b418581f32805375e75b92b501ea010403a846100e601c48998fcf1bae04649ab917121dd44ce75b80f5026e118407092b125e24ecc8b888b9284a164c899542581ce038403a94ad0a3a139c1859424a2e3169c8b853b380ea007401594351b9147ee44382f501ea01043d192b500f61e843b1807523f650dc13f93b327e6500eb0c95d125e2423a9f9c01d005607ca9d9c0e701c20c1a8fdc07500e63c8411a8f46a3af221c07a81bb230705f4014807505ea221c75b81751df93ade0bf817d01c200a400e80c50b22139c26c8eb702ea01d42308db722e13ade070817d003a030c0bf80f5008201d4039807100ca00a415082af076205e481a9011203a40bc80c8fb307d24bc408c88f30ead221e44388e691bf061446f48f3812e072c3a248df81de02b2443c06f00ea23cc75a88df110e3ada759c047030604f271dc02d003a163cb0948df8b4601bc03a88f31d6a0bd472580fd23f6460c2c7857b05ea01bc03a8e4b11e63ad407e91fb1b12118439891d711be142c47d95e91c763aac2648eb2a3af2404338903ca30701bc03a8d8908c2475c2c891832c021cc28fdc06f00ea01c471981ad023201cc73980e700ca47ec0dd87a30f424a343c888a7282e0cd475283d507160e6c9a98e42a3f701d403781851c1a038403a806f005200740be817f2c22030a8d0c185276523ce17a8137234201bc03a8eb91d3623cc48087190af6475c28e88fb0c3e18acadd51d791c2118403a806f005a007446f8437080e3aaa479c07500de3ae4311863511e6570447d51a180de01d475b856f0ad62404470859d243e1b842ac500b808e03bc80551938dca1572724ce491c9a118c725518380ea01bc8c691831d55463687b8eb108c63afa8c1ceb508f23ae28b8c73109d703842759133ac1a14aa886c4631c6943de23695fa912f0cf444b50e7850e02ba85cd6032301418e3379568a07b1cec47d474d81ce0384a0183068a231d342884e239c463e6a818c029248a3fde1d981749f1720fc3f383329c3b38747c5846f1f1d3fc6abd87169d5b03dc11682c310b64a2c3aa800500f5389e23791669beb12148ac4a1580ea01bc6fa91fa85eb)))) (q (q (ReplayFast.packedGroup 6 0x162e0498097128626e4269c1eb05210a3e494828f012a026404980970f9a516c32695610c9e19f447a85ad0d9e252c35484d3104a27ec912858a92971c1c39c867720a2252638e921f0c16182417183452896178443fc1cd04311f3604c887d0e7e215404a86b58b1226d2355c57f245d0a3e04c8093012e1aac326887f10fa1f3c41486b5051d1aae04980970f9a1aac14747cd8132024c3e688290d52134a494c9290cde19d44f2873f135124a64948093012e278433c86710cd6252c5058a0712920a3c178892a9293025404c80970f92489443a864f0d9e162c4fd49298126025c494896b129219c43358a1d12a6278ea2d81eb28d221fa4a4c96b0126025c4f289490cce07ac4f1896d8522520ca2d496b8ce619e44f2492992d64174336867913c6516c2d8887910c225b4494496b812e024c0f582910f9221d4a2d873f12d541764a4866b129e516c2d8887910c225b448d50518e7625624bac31d06bd25b60f4952492d726fc33589a8887f414482e897920be25b44b48099012619dc336867912e225d44b58409087e516a82fc93d05e2247a35ac6b509a525b64b6896b0132024c82f8853104e134c828905d0d6a25e282fd46712dd25b64b7905f12da15e404a80990cea19ac920897112ea14b4a2d887d20cf21542c6505f812a0264a2a885310f6417c04a809928aa214c43d882720ba25e48288093012e1354269840d0d5a25c48e0866912e9417e4b586750cd625c4a2d8974a0bb199c4ba866f12e2516c43e88290132024c338896b09aa19cc49e809710fe1f3c82e85cd05214176339893d0cde25c4333897528b621e443085b10ba2079c48f50518126025c82889790ce6199c337893d12ea25c4a2d887f0f9e0a3a82ac0352489414639f8962a09b0ee4ac74f5d8c363d72823c2d7043d1ef642f87bca083150409f503d806a00840fc48119022000c0099426a06f0ea41d783b1242540d60e6821ca06312fc9d3502f8dce183a811c5b70cd2177a80ed4dd0cbd404607b87429fff1ba41b14fdd808250627e7c05525a5113e1f3844e9f67041c0644f9d85024d1a791c2e10cb21a7a3a1d4410e853c2e0e3822504153c060e595269d87017c0a64ec1a2c645bc32391089d7b1034a714eb78b1e156271ac62b1c693abe315861f0c6a35da754c46f055d3a4e38585b50c11393e727861d0c6e2e3a727cb950c42350a71dc10b061d38e655b837915112cde6178d1b02722cda71bce351a7a18dc5c64e358c7218d45d84e2d8c2a18ac3148d429c2334f4a728d369baf04cc9224dbf80de04049aa4db7890a144a6d8c1012845051e02981469b1b073c0fb4a1583aa483a477c2cf066e4a22475d07b045a3ada473c04f08f2173420848e18cd6170c25e865c919f0c1c339830e9193043c0e18307118b0c3c45fc593076a491a45cc6110c120d6c0af48b585ae086a457c2c501fe221e35991d49083017406141bf8116009422b40798be6565a032c071037e019403c884108e611d47ff484180e201bc71b84711c711d1e2cc81a88807061420140798b4201c4037806500f2578471a4079837e0194038846f2b7d01960df874708d211bc23a807900ca463a3e1c5950ab901962d080648e9b0634062474780f201940df806f0b42463238cc5310a8501e60328079037e1184016801d0e8e1c642bd95ad2b611d1e48081bf08c256c4ae0903c8e8b011c8d045a7838e582a2b1c5a70e6113ae1cc920289d306b407d928a888b07cc2f14443866a52ca202c0ef27610bd604980991e45081e234918e840714ec3754065837e285403281bf08ea11a42399191037e0bd403285a508c211cc234906b08ea080cb0e91d320ea40c409b819f117206140bf8f0080cb0194aff81be80cb06fc032844511cd019603782f5026e081c7278d8d00e639e40df846100ca0cd419e8ea9080a3b042338eaf040638440c288b9285644cc0cf440580de06fc2308ebd08c63abc71d85aa80cb22bc0d6806f1b1a0464230806508864a1c07e80ef1d7a1014708444380e601bc73c82c305a23a4c761940b1429081e10381be880b080c8cd42078b4a285203cc06f00f2081caf38e9e840f01bc03880791c5a06fcaff85a11d41080eb0e80e1003a139ca7f8e3b0e6101e61018079117d080e0df847508de45a403a914d08c2081c0df847505ea038403a807321b64ac4893820322c6135c29586bb0c2256c2101c1bf08ea081c17a807321b64ac489392f1214601c47f1811900ea4e94020807b00ca026428183eb080a1e142d49059114e06b43a382032541101603990db01ce038403288f322120a541834207837e11d42378075229a4e948b485a90eaa1e0c3ab82f5008206fc239807300e2019445784050b42415c7f090d9239a229c0d6811922c2140c1f58206880b0bd403888af0eaa1e0c3ab81bf08de0104039806520aa3f7c86b88a7035a04640ab8443088a081e3a2820710b506fe20281bf110e01d42d28f9c880b168c0df4403850e02aa157d0b908f612048ce42ad854a4fca0dfc88705ea01d40df82af20a2100c20282ad09d2038400e80c500ea36fc2c9874c89d3101415680751b7e1d3427484ed0f85101603a80e1003a031c202906c880701d40388fc1023201cc823804108c20194016801d1e16024c076856309d61d9405580ad04fe131c9f9904125e2) (ReplayFast.packedGroup 6 0x225c8a3435da5ca0d72604c6f90dee3022b0bc0e704ed58561d483ab013e583ab09c3b32c1e00ecb08c1732aa957b61d995b102e60ecc97295ecac1f0c8c192803aac1b027404d81a6ac172a741b68a54ac131be437b8c5eac070de41b58aa4a74b4e946355601a4ba13e2affc2d504ed1c7e1bf871eabf70b8439c55ed863a0f3c384956106cd579e1d382f50dd5498e09e9263037554ee377953aabc31bbc19185bb0dd54bae29686d325d61572aefc1e50655574e13691b2aba30854adfc4570c1d480e33a9202ab7b1bbc33a91c6ab771c1418e957d87660e9c1d48a1502e655f2adbc1652b630c741e783a8ab5f0c741e783a6ab5b0fbc2614d799af218a431a8d389af335e43178d44ab53016406155a7abda2272acbc67328e1484e90984c29aff35ec6848c031a8e35fc63f81eb0c32510ca9794a8ab170b5c3605587980233eca208c7caacb063c1d55563806e00940a25561942a0e9a5abc37d16ad10be21784faaaab0eb41d482df04ed54fe0f58b46a37f46fc38b553580c210e2a99c5690ab11ef639e8ce0888b19bc222424b8f7a092aa93c66f0d7d5496371860ea9ff0c741d754fdaade54fc43253b1881a4ec2a7cc52f1ac953de33986bea84b509419554e783d607a45a1523f8b3248faa72c40d2385537642c8814a98b0db419554c380c610eaa45c40d2915530601c8276a96f147426054af86f22df27a4c10b1e9152761269456a91b21c440a53b182724ec4a71547d8ad248baa3ac5b328d30c5437e874aa8cf0c5419552d9a5b21b1a388c7110ba1511e28c86bea8870c541b5832aa8830c541b581eb065550de26a95650ba950961b49230a84715fc90f542186de523475e541d862a0dbc195541987f6562aa05c1e12bf1111601c80250889500e05484d4a7e7044c18353e18a461afa222c3fd07de11129dbc05b01894ecea978330a763219443387e7107a0cc43698546a74b0db45c253a3881a48229cdc3f5098521364269454a7330fec92e538b8e06184a9bcc63b0c462eb29bac2970d852d961b7837b16c94dce314862f18654d9e314862b1a8d43be2ca842f28e9111e078844693b7276c4c4836b00c9268e4e3898121de268a9abcc530e7a30829a3c037004a052a99dc87b28ad4c2e01281f8a5e3545c2a152eb826e0cb2973c73d1a0d146e28d80e8a5a70ff492e52b1a63a1b0a939c591271d48de91b939ca48f20f443252278e0e184a909c3fd241f0fbc2ee5203884655a28fdc36123f304ac0ba51f7913a1f7c41b832d0da615128eac5b523a9475e089830ea3ab1c0c30451c38a6251549138542a38304e451b484d909a061a8d0c6d70e61466e1cb9237257930ee60b873f187517d622485f4a323102c905518f862e1bec2d7938aa31b108c2f1518386d654b28c0c06309f545d6218917183e2178a8a6c51908461292899c36f06f629427c5cf8b0a9144ae0ea82dd04f94446071827d006a05e287bc125029943be1b78064a1cf1854ae650cb81ea4eda3b4c2c50ed142e603b94f8a13703bc975507b836649ca3e0c1b30f81410602690409b6f03e46db440381f6100a3a2c0ef0e8941ae3929442a0bf03e4ad3505d82120232828c6252aa9413e07f94b6a09303d40dd50378596511a80fc5072839406e11791f6a0271b9c81b4ea98a123aa26dfc09b1b7d3ace08d8eb29fbb01248734f81846256ba479c06b11e53d2616b95a89e5b11d487b4e8f8b224e62742c72d2939397e30b94e6943b03cc9cd4a0b85b253c2503c047286d27fe338937293fb03cc9f0425b8596096a4f2c0fb23f1264e01f899292db163ca9948df808e237a4b5c66d2ac5254e2c89534929704ac972492981ee53da48dc6152951229e08394fe904b041c9ba46b580d2229a275c66928f910fe16f84ea85eb195c909429185ba470a147c2f50cce0a3c3348a0b087e024c04c80970cda254c0f582910f92489404a86b48f9b09dc17082d50d8918362f9860d11e919362f987428b17025404b839685eb0a3c21f80950132024c04b82f5143a19343378a0703d60a443e492250b150bd621f828f0f9a2094337894b05ea07d404c809701263c9c33789290f9a131c843891b295e44740288e850482279248dc0970132421c0498f270cde24a43e684c72202246c0808e850472279248dc093012e02647938095203e000c06980c9018e05f40c68051209e3a1411c936685eb252c21f828f104a19bc3e68099012628544b680e304ee09e401181cf123604147a482f51e2e08a44f2491b8cde0264049891b05ea27f478b491b8cde24a4263809501320404065896b031e0e8c48d496d887e0a3c3e68a1512962094337896d1cbe07d44ff4e5f85aa09dc015931e93ff024c04c8f1705ea19bc4fecf2d044627924fdc2e101d125b650a866f1252131c04a80990192031c011805100b6016413b82df05aa246c4b5d01b202627844f2491b82fa02640498097031a25ac4f0892b123625b44f2c92b03d6246a4f0c9e11cbe08b484849e18446089c747496ba0fa43847c090cb209239d44a7c2391fb9252e21f8929098e1302412c7cd012a02644a9882510a61ad2412c093012e1f2c14881e5126d1f3604a80990cee19cc505945b10fa215435ac58913fd193650e8673129d162e2c489fc851f10fc39f828f012a02644df866d0cd2162c3e492250d69)) (q (ReplayFast.packedGroup 6 0x7ac18a967e8bab15fcaa145c78766171c38087090baa2184b608989144635545fa8d5f19ca2ffc63b49898e02175443083b31312246a4decf5d2cda556a48dc70115e1218638387011ae235646b28d4f1ada14bcb23861b1755175638387090e021bcc36b84c72d1e1754b608861135a34242d8891a935b1cfc4de491b97be31ac6858d0503d60c54446d25f1235218638086d7098e1754430873f1849218638086d72d1e1c1c6c08c052d8222340b2858710a22ee44308f5c911b0ecc39a83a88bab33ec39f96988b8f0ecc2e3888d0baa5b044d689f52bda288e5118c031a12354463f840d25e25102511c5b1293a335c5f78d4d136231ca4facd5517ea357c67285b1136257b463b49ad8b8e22342ea83b3187a262661b949d26ad17566b88d59180235946a785b10a5e10342a1883b10c617540f38baa92ef150c4abd63710692236add96409073103468845c78766451c2e389772d8222343928839135a1cfcaf689bd138e286c5118957131227d45ffc5b11361286e28e80e913e702dcac049c787a21a5439c49bd9b0630146b4969f190216c4b3e49b18dfe59eca2049ad92ee5b0444687251072342467885b12d8e0594af68c6b2cf221442c348398b2630f44bd8c2517861cfc62a851d128205942c3885110a620e43e58719080213ec051955b16bd22364bb96c12c220ecc8a3968f2d725af437583cf07a216b44d6888d0e7e30146408d692cfa5a7a446c5ad2d1e0ecc8a38bdf1a1631ac4e38cf103d61bfc18a96bf111a5b0c431891b1a0926b6b478987984a1cfc58449779ae235646b285b10a5e311caf6895198fa59f4ac3494187660ea41d69215299d171eb0883b3228e164c37696712b76592cb5c96bd0dd60f445ff89ad12ee171c4a0873f12a227cc50d9681130d25064a089bd13025a044d845c78dda56ec1d991472d7e5b0c62285c7004610ecb5d49778a620ecc2c9967118761cfc4bb8c5107661bb4b5e83d10dd656ec2c99671228e5afcb618c4f188a30cc205861929f931162bf965098770ecc2c9967112c2308c61085310dda1bac2d683b32d7a0f440b291472d7e5b0cb318c1e935b2ffc1d986ed2b76164cb388c3b135a2fcc39f8bd0935b0ecc8a396112d721bac2d681eb135a1cfc63a937b1aa526b61d991472c225ae437585ad2d7a0f4467189ad18ba3364b5f86ff062a14ccb61888d19be218c48d4c3b8766164cb388c3a97ff0eccadd85932ce2355c6228d6f18f607ac5ea873f17fd35be67b873f1add31eeb65873f1ac6509463d56cb98c250946734c458766164cb388c1b0e7e31126abccdb0e7e355ab64d46f0b5534462058d1093b7276c4e356c787660ea4aaa83ad242a5b1601594ceacc7185433f94fd2cc6100425696b6ad870ecc2e09613017a51bc969874700c25adab60c5310a663552b5fd30707fa5adab5ed5e70e715aee92e96b6ad730ecc370853b005a4c1c1fd96b72bf70f44afd83a6ad6f164cb5a84f3016e03a2b5ac51f01d159a63749668ad67165c2ac5583ab0646eab58c1cf24715a0eb34855ca9c75a0c19553b383d64ecca7156af8d664abab49c6f92d255ab620d855caac30f3c3849560ad5733ec1bb8baaad5354fc62356a7895a1612b52c67109f55a8eac19456ad434b1c286569f98aa5104640569d881a3af49238718ad371a4436093bf0d7d5a666b9968f1a9d5a5e3148aeead2b03fc35682c7255d5a4e18a836f0e96224c2e5889b0656173438b55cf862a0dbcae756918dfe224ab47c671238d5a36a8b8546ad1758dc3ee5689881a102c6895687a45e21942b49685907a1c62b41d52f29c55a060f59425862a16c429786ff0daa1f9ca12545fa48e538a268d45f09a11d4e3a9885caa7b54f42a35561863a55844ba5611876600d4b08537b83d60c5429986ff26f6510ab3fc74b10ba3c0ab3ec6ff2cf70c549bd44c581421312a9fc1e92a7d59e618a86ff110159de0b281a2aceb52d40af8035064a5552b39c5af111d582eb05836b06ee2942b38c671271d59be2d8864aaa0b5414aaa566d8f9e219ab35c1e7149d59a6877841b2c1d599e0f59550accb506492e5663a8aa5986ac18648acbf01d4074565d807214eab2dd2d1094559662a392472add595e25a84d0acab07aca33549d896a103438c91c31076059443d949d0759594e9838438aca31c0438f564baaaa0eb401a964aac9f1b1c97c84a4ac9b4ffc22f564b807214ec0ed5649a48e175ab23c40d29f9546618a85312a31591602c814aabc300e4af0564385ca1e5ab20c37f246158fe2ee963d80c607cab1dc6fb0a5e224a4a4c5b5129158e6383873893b301944ec5637a44a161aa62c31503ca5312b1ad62700ba069ab19d55d0bb958c61a283a6ac5f10ac2f055bb879e56ea905c407241557fe0e795feac5b16d42f0562b8cde57e2b14c66f0bc9006e3ca801aa81719bca0556278346069c08180c6ac4b008c01c8436ac4732fc2038ccca97b1bbc2da94bc96a32d441b98a8696a32d441be8c06ac2b0ecc1d483ab2c2a0c8cb0b562186f20dec52a561f86ee29a2892d12515062a1c1b98a9a91b7019446d496780ca259ab0ac09d004e5852b0ec63514cd578601a853b2bc1586eb0783a6ac3300ac0ef826d01d1585eb0b9612a74b115c3085147813a00c4aaa5125a266580c9d250579fc24364750912520ae) (q (ReplayFast.packedGroup 6 0x34140af8a15129e1b842ac855703160e0c89285ab0d7a473c82b494f87660e9c8a38593138e1ce413b86b700565b2200dc6f12d1e0f3cb28801b073e1cdc260894e80370f442c986f107661cc48a3801b18a61564633818b0b565214af4945898cf0ecc39a950498a7006c1e786f12ca25a3c29b854f09861cdc62983a3129d314e2c983b32aaa008cb13401b8b260f3cb08815f0766451c1e886f12d1e155c2af86e10a6e130c38f8383224a3f848b0915301320fa400d818b0b5652144bd9458803701a41d9817d07164814aaa902b21420714a698121009e006a43cc0b30b26171c37883b30e6219ec43c826d0dd215642ab90ef08361394b0a8c3b831616aa136c5930766451c1d385cb04da0b8439c86e10aae43bc20d96168b97172c1ff48798b26171c37883b30e6219ec05983cf0a221ba41cf855709ba1cdc43c894f870644948838b0722da191c8b048798dc61c7a2c6c5af136114461e883cf0b260ecc8a383ff005655542c6818b1d6e157c37084210a2116362d587350a2e144690f897a87ff164cb5a96c88167164c2e386f107661cc40be85790af657b4b3a897b070644942c6968f01661b8c19189c704ee144492187390756314c110845d0b461ae404e84c107fe06a417c923918ce35bc7c68e9d224645144a7905287ff1b9c37481430aa60ffcb07451181660e842c685c70de25a3c2c983b30e6216842d187372ad6069408286c48167171c378858d2d1e15ec2c995ed224a0e0c2bc897b076659d439880b30752490c1d3816518a6093450a85110b4606a417c8c3b0aba5ac443c4c3b80ba542421c80e3298121e629686e10e7219f435c966f18ce21f4b548d6f20cd1446378968f0766451c2608579248611742d083a7142a0ea435095ed2cea15ec0be81430a9a154c0c5818f2d7a1b7c39983ff2c26073cb0c80eb0a22042c6af8d6f1aae458a288cd630a2221e46b68c3b099a132c8a84d6d81323bac78e8f331e623cac03481b50be654aa43cd12920b6437479e88792295144604c8fc720f2422c78a9097213e426403481b50586133427e85109ac7427479a9123228a4354829887987b64a52059c3b30b8e1bc42c6968f0af215ec2c995ed12f60f4443c85a3034606a41d187350e6e0be4a7080b3020a358cb29855c9ac713042bd9125070615e429b854b08ae07d45838d631ada35beb5484b5187730ec5f74d6da2ae3a74891914f220a11a41408bea9ac742148528647213921e61d985790af657b44bd83d110f258448a386f12d1e44941c1817d028615342a987350e6e1304a0d9505160e0e8c0c7808b1d82355c6af96a90b9a12d48a88e99090e34526afce591e2a427c4fe90989aaf42742e6914e90f314a4a70458d8b8e15ec2c995ed224a15e44bd83b30de21cc433d858d06261b8c63d81370aa6353c39c85a10cfa2c1c43c8d559aaa59bc256824d2aca13ca6aac5b10c9121e643c87e1065a261a6a7c3b307a20e8490a85a327ea03a263dc6e907665834b41458d8766451c2c985c70de21cc433d85790af657b44bd91250b1a31ec1d385a3035202f427784e30aba574cb5b4c7b8b8e15ec2c995ed224a16341d986f10e6219ec2bc897b18c3168c1e88593076606a405b94e08b1b171c2bc95710aa6153418481f50766164c37887310cf615ecaf683832cea31841d483a72d7a05940c5818f049a28543838c5318ce5aa42d084f3095a515c43c887d0fc221542c6853325d630fa633ce591f8e41e48459097112e40fa630c5c70af2154c2a6857b0766164c37887310cf657b44bd83d10e6a3082629cd7f18a530861d991470dd64b4cb5b4bd18c3236025e2c52309512d9631786310c522e4a50dc4b51a99260644e87168f7b14c42978d628b9700ac13b45c78b8e1ef418e89810e7a172c67049818f7a0c7436e83130b8e16c45e8873d14365a3c4c08b650a62353c5e28c5b03d65a725b2cbd518c233340f5942094371cf439d8c691846353c2988cf89303306c6038c150a621be4aa047bd98f6171c68287bd13021cf42e5cc2119ee2f6c63381eb16ca0c5429886f906561f942e5968493031cf4682898117762f545e285311a9d260668283b3228e3394298949d1a22353c4c08a1b18b5353e2d896929a2330544b08a1a99cb306c6308ce506de341e18a96668f7b171c5e887bc9a0b1c241e7957c97a3171c2d8873d17a1286eb4786710dae271c50d4bd1982e336c5e881eb19b21bdc29995cf2bda3172672c63116f531ee2e38c7b0e7a55ec6118ce319f2341c5ee81eb0a6216c4ae795ed18d131fe1e7958e98f71cec2e34c758e16182a635c73d0e762f725e3c63117052546298852f19cd1bfe39d873d19c5171e2e38c7b1a0a1b74b47831d0626339437f8951180635446b88c7f1a12103463549518b6225442988d1117f62fbc63a8bc69a2314c42d881eb13b610346398cd71362353237fcc3718a6302c623840d0b6214c444986ff187d33966728c3c9a0b171c63d831d135b26b46c1873f1a1126b64c38ce50b622544b6089ad159125466b2852f12a133966aa8bf51abe31dc6728d5917ff14cc5ff4c8186fe1c725a2c1e9168931ee18e964098eb1034b484c6ba882545c38c45f58cfe17d2622c67b0e6130ee0f38b9893b7517c38c497b93b625ea511c73f18a927d6b36829293131c0ca1148618b62) (ReplayFast.packedGroup 6 0x330a35bc6b70ada15c465e50a1a1463cec1429108a13f55fc325509d8712422a84ccc15080e304a84bc41f0a6e1572842c68b0cbd419e04e809f0759415682a82749e73028479c505b81be03941835057a6b61842222c4450985414e16a82db0cbd40fe16a8274a057015c0454d638b6e177c79e8d629fc319bc2ef4a1d809628727e3c1cf04f53e3637381d12c7d3e061f886ea9437359450d8d669e7b018c2ee4f3987de00ea79ac11902ad3cc621b85b90bbd3cae323825c9dd70fec25f4eada5ca0d8a128c25124e13a76171821a9d3358845434e8782364f0c97090369c733a448988469226d3566b6094f91ab138c61d988609b031c2c6ab86ea98b3316472c8f8120f12d5e5ab8c1906f62de26bfc1e5257935c61b18d6f825e1baa6b6c46d090e3a6a6b1c5b70cc64b6c2ef4d5f83261cc26abc31f1aad344602e936a98b3344462c4d57864200ea6aac2e504350bbe16882ee9a9f01ac7564b5786f22d5a688c239044639b2682c4c5159133967518c7ba24e08b486d4c718b2e46cc01d81410ab1319e060953898c315c4649448b8a16122a62cd0c71f023a1a629c3270dd52046036881098a301840a54c459536587c5644c3b86fa293a610caa506e229a21b9c37306fa2942604d4e9049209141198e6a97e3164c9c74be3824e04a43754bdd8cda1cc25edc12f06cd2d462cc9478935b26b486382351d0d2bde2cc941e8f83072c3e04aa197720ddc68549d987120d724d6c22f048e39b24d1d5bd0b6e19b41358663241e12fa4bdc66d076a21862c987308b9744cc5a844c5957615b455e426d84da006c2b484c48a9b153457844c587660c748a395af079e563c17085ca84db006c2b4859304da147426285aa8b8f511427b44c5ad1e1b740e086d70a3a19c41d989c7098a171c0c691e484db006c430826c90f315c457248618ad221e44a3886114ee15bc538486190c22bdc386897b0c5e2a3c8928d07154125ee39e8cbc90c315bc56c8e3915ae2a7c4308a8890f321e44b0ca750ada29da43cc6ff0e1a15b457b8af9151e2a8489288618c52341a3ccc7990ae215b45f1479997e215bc5f046b7997615bc66c45118ad62a3a136c26d0a222a02136c01b0a2215a413689ac8b8f0ea4aaa96c5075909b62c9826d0dd20c4c92085590aae25ec09b84012cd2289c9d9897e8a23006c2b4965084db1444136454d95b615ac57d43ffa2260caa032cfef1c6211bc7f6401b8b8e164c1d9801b0e1a0ffc37486e306460c742a685590aae050c1c181fb0d6e44cc85081eb00ca1e6421c8861005a21e44e394592d911e662e3801b07fe164c374854d0aae156435b870d063a0e0c191814303f644cc85081eb00ca0ecc0be838b08c2105c261916110f21a84291948522ce062c0ca934f09fa40ac79c8fe129a603cc265879912bb20cc28748798de2164c6224065863a44cc210886100ca59a2430c73d12891ade33d801a8a9b0ffc18e801b0b8e1bc42bc854d2d1e19ec899873d2c121adc6628bdb19a618bc20495a70e2d1ade39e96090b622ae44d18ab68cf71cf4543454d8b8e15e41ff831d0626006c378859307661cc433d854d2266257463d86b7113a1cf4abd88610e2d1ade09b95c28a9b0c742bc86e30b261adc6048b5126e6353c63d87170e72154c44e85a10cfa21dc43c83b31aa90ffe4b0854d0b8e1bc41ff968f00361c34682913307061cf456284c113b2458425a8ab8934718bc8df956c92c3171c2bc854d0de20ffcb47801b1a0a44cc4b0873d2c121c5c44e885f1572268c6628bdb081257aa4d1c5b12ada268a4eccce517a9268e5e68d0718b125862e38579003618bc318873d16e515362e383ff00360ecc8a3870d1a0a15341c18b5122d618c4527454d98121c342bc8b510a9a1c5c44e885f0e7a4d5c6888c13129f16c4ab6454d8c5e18c45aa43ff8b8e15344b0894f0a9a006c38685c70de2164c1d987310cf60ffc4a389a306f225724a7c54d0b8e25844a749678c2e18a462749618de2164c1d995b307fe31124a7c5c70de2164c1d98c450a9a006c2e389470d6e0ffe1d9914704da0f441ff49478b26108428b92410abe14dc2c985ab032a4974279454d8b8e1bc42c983b3188a57b42a648618c5e18a4663454d8036250400d85c70af215344a3873b0e7a55ec6778cf918d22f742998860928f16c43178629128e34ac6998cc726f631c22a6d5ed00361c349ab85c70a9a164c00d857926e630245a88717113a217cab784010aba1b8443b86b7076631841d38739049a19f4b37454d8b8e1bc42c983b30a9a31124a3c62f0c522fa2032c065128d1536af6801b0a9a250639d92e690f31cec628454d8766171cb3a801b0e1a0e0c2a9854d028615e4378817d129e44cc4ae88790de61c1c72f91551fc61c5c44e885f1e06013c0f48941031641640d690cb01163a8a4aec73b13b1253e00d870d224a171c2bc86f10a9a154c00d86b710f230249b985b10e1a0e0c0a183b30b261c5c44e885f10ee3c0c0f0894f031e1cd42d083a709e602ce12680b2929f0ecc2bc83a9075a48541e88a1501120c3452790db1f023a8a43cc3b32d7a0f4461046b792ba259c1b98960816712b4327401b8b8e1bc42c983b30e6202cc43c801b129e1ba437183230ab2271c39c82770d6e30ec1d5494f8b261bc41d98731003648bcb0883a9074e))))) (q (q (q (ReplayFast.packedGroup 6 0x259e4b38c490c3a312ab7ac6d106555bce4068846ade31cf455e56ef8b5e497e92f85ceaddb1d8c46f56eb9a421cec69156e989be10f2b73c4e728915b960da8f34adc703e482f56e18dda1bc46918c3502722cf2b6fc6ef0de24da2b6dc5690dde5b6cb4256dd953607ac5814ae5826e1c9c39486f115c95b6e39387250a464caca439484adb32d5409c8b0cac1b149c3634ae5ac1a547a51fca8f147e04e457254d5809a5352929c0ff24a55b5e33685bd0cbd07de135827303ed5b5633795272d6e1b02b69d5b3208e1b02af3c3a5236a579a434c3150dfa08141b695df0bee21a43ee56d18b7a1a5c32f56cf816a0af2a02c6f1076a5012b66c1e906da0c54aa856cb8c265b1c1a786eaad8f0b8c3cb56c58de25b0e1b18d7125c95af60eb96bcad831a5c30456bf9cc211cc85656bd85c60d3c10c50f385c60d143cb50cd8cee4922864c6770bbd13d627a92329e431c1c34b860a8beb187c2fa4e959e423a547324f219e4208b411390929e4341fc11c90cc801b43b487990c9001a3c82b5dc43d0af210e2b5cc72b0e5a069217dd66304720beab5bd3bf2465498e08c81ad24c55a762c98174a023165c808481f87d212e440f8410a2a701448a9549180b6524214dc29b06111d4e29885b1081a173c25a8752aa4301842ab521da41214bc90e50858a665482802c5bd21093bdeb4e8ef703064012b58c6750bc95aae2cb855ca7fb14749fe56a98d1650c2b4fc7290e4e068ab4ec1851ded450e8a185ed219d5a66167820e8e2b0f6c38a8ac8ad2707341aa82e304311936283864ca76715849d955d7808a0fa426695d72d2303b403f568f835e03f43bb423785c209f2115c2372d1e08ac893822321b55a3eb47823b0452431ab47d08b045e41e211bc237048a08fc1199076846f08ac1128237219946666048c588457424c83f822b214543d62ca855ea1d710242e750098af6487a784cf0921d617a487a4f098bda17ac8cc4efb9df6060c0bf8f089df73bec0c290089ed73dac76d4f5b9eb63b3a7bac02501113d8e7b181811ee53dae7ba81811ec93d6e7ad81811ed54a6676c8ecf1db6141c0e383e708ca4a6277bcf0502fe3bdab42d6852d1e2ebc30e8bacad1f185c3148bb2ad0b189431886371ae95a0e3198d7caa8f551c07456638086598ab40c247010559fe021807cacfb04940ba421f843e086c1a581d6acf700fc05541578242055ab3ccbe3028959d60ed8274a47b15bc37b863b06f61c5c91e95deace33e9c2378f9eacdb158451f52ef83b6484217dd2ef05f53ec60d78fb0acd310e401b8144acc708e403d56538ac215cab28c3eb0a061132b25c03f00f9591e0548a80ac6f0084b1b563f8fb22792ab5c5d92ad5494e1639253209d58de01b8438a5373b5c7638ec91d9e4a6c7685621807200dc1939306ac3f0b04180561980ae473c044849d0b55585e405876aa8230434a08561580aa07e40f996138cee1772b08c3b50cda2fc2afec0fd037557ee0ea82dd043157b643f95eb80aa57a607191e0aba7014c0a555cf87ea117a439c5eb2b321eec439863eab87004c00c88aaab7b11ac28655bba9ba1a0aa4ec669293956ce172821eab4f04e4a9655878d221822abec063266e07eaab6c4fd0a1d55ae03181fa8fd31fa4a21532f842a07ca4b0c961150140468d9855698f7018c79c482380ee26b463d48218be617ac8ae47c58586404225bc18d02f200a4a2740b187d6140c036809903621ddc3b7882325521d8c25b92cd02ce02c225dc0ff265d003632382c70a0a132c00682830012001c25c825d0f8a2082006c4cb0506191c16380ff0a0a003405787610f7e200412f816709754bf603392fcaacb075c10e5543813e026c159891c91cf1324473554189fe1584acd413f8f0a498409f552b821a545e03780e8aa0b0fd48fe94cd0b7a117aa7cc09f05ba03a2a74c50307d6112aa70c48d27254f7e23f84cd27bd077613c827503ba19723bdc0410ef553561f384650a82103aa1cc8df28721ad2a60c10709b20314a5bc025097d52762db865ea9031a34360547b8d1a197aa3cc0f700fd439e0f490e6a8c719dcab445678b7a510229ac1190a6a159a3a5c3170e9551861d89460a8bf464c2f154418cda518aa17c4272ad1509e2608671296e5112a12c6051aa9100e0238402a09f0b1c8275037836640da842c66721092bde0608af68bab16442ea51758cf245d2a10c67529013f760788fdc940f03bc503541f8cee51ea104c06b0411111e0368446a8370264a95528780d24a1a9ebc1af285d4f0e07a93d6929301a4afe44f58e062522279c4f50e5613ca94cc5f3253201e29d9c1ad1e69417e23d804500f9226682f846f23da226400b8005284d4dee02a923aa6e71a44362536b8c22182c2df8456a6af014c044534f8e024bc62d0921ea5d71c1c34e8738a5cf14cc0b38586a5c319bc969d69b24854a5609c92bea42b018421b520f8e720b84afd83ab240b04c40ba51bf85b653c28b6c65f0522184a8b3c09b014213e28b0c6e10dc604d28a9c101018d45462dc841f0bb9453e12a939c9e633cc42f2514b8dce1b7c1b051478ae22b3a8a2c6030dd544ce385860ea25306a40d2812529a9448e19092449d3316ec7f04c45988a30ee74c96211875444eb558c46a20f306c1bd8b7aa20b1a3c82986c2a1df095414550a58c4a) (ReplayFast.packedGroup 6 0x3c9487e821b08ea140c1f580ed077e0ef42f3929e8ed3039406f809b003e027c018906b118a0ed43b443ab82de003449d8235048e09240528a27013e039412d89a107560ed404d801f006241ac06f8769119e21823b4c09b013e0ae433b867314110eae07280df013e0c1c4ad8255217a0d1487d416f801a24ec1248241048e08d407280df003e027c018809d02de26841d594ff0dfa0c1c0f99077068a422a1d5c00d127608d4120824901ca009c06f801f0062551c1c0882320f2233c18381f907560d020b7c91912760034124824112fe4af43ee92252a3a27e490c8a0282db35fc058d34b21dd029604f96ff141e186c3168a19200a28aa006c0df003e47840b680a5016205bc0068769143224ec31389df2dfe289c01880e504360284487914d045e27a4b828e748ed319bc38293d30d8e487c2d488f7013600bc00f8031013a067c45b88890296154c2f2400d816200c4072821b02de02940b696ff013600bc00f809d0d3e274438293d32846402490f814b122a00342d4819f0ed2241a48ac931142e18e44eb400d801a245473e4917863a419a006c09f122e0284784809b013a17ac2f4800d2031245e48b85eb0bd2430a48bd1170bda431248ac5ed1d7505be05880a502da1bbc07280df02de1c149e98307119222dc47bc8f7003e00bc0a2803101ca086c3b49423120d22de1da93f48fd3266449286272846264237ec09f013a1bf20b7c0a501ca037c04f809d060e05bc4d086fd863a47ca0b7c38902da5bfc513893b016205bc4e580e512fe0ddc37e8a190c4e277c3378031043602843f4891522ad1fa604e85e90bda405486e838f0e6e450a3b4c09b013a37f470b89088dfb02c450c803101ca086c06f809b003e027c04e87e923c64b4477a819f123105be07280df061d02c6052816d01ca037c2da8e93226602c4187816d014a1a4474940b18d224f4c37e801f006207cc058816f12891bf638585b501be026c017809f013a19dc15982b90bba0ed44cb9231243e0d141a192f31252070ca5e854b2a3e387c70d8dfb1c3238543b48e12814b05b445b80a50dfa416a3f4ce830bda39a237ec16d0cee59041a0c09b013e262c50c893b070225fc89289cb0dfa081448b831512420ec41dc82bb068207843f449d1aaa628aa48bc0e507aa00c4110898b139625fc4d08a1906d60eec8a140a5a7a60292484cefd1ed502960b680a51212245c4aac09b013e19dc4e84917803e00c40f980b12c82256a487ce8d0bda39aa484c0e507a922de072803104320eae38395aa82df1cfc4aa40b18136027c70280b11c020a0470340b185060a1472b40a582da5bfc050809b0122027c04e93d3121e22dc4c58a271396284c1d593e5134227c41dd8e411d02382c7538e891c5e095c12a825901e2140c1f581b1024202c406e9271096a1e54052816e87575bfc072809f013a0eac484872d122d284e0b696ff144e272c4c580e5013e00c404e8a19044216cc50989a1075e0eac4bf86e70e5a177c50181e128861f74a34853313f1284e4f883bb0bda39ba487c16d01ca00c4380890f0b6a3832487d22f24665bfc072890e940b19bc36049f1813e02747418ea51c85245e43f95f8921f1a7c33785a10d8d241e48389170c4e243a4e8c3b105712476371902e9213184404f809d075e404ca9247f79d9a173476c416da7a605b212dc09f013a0f3ca7f416d82da247448489d10bd217b419a80e50136007c04f8031013a086c0fc8e531cd238f47018e7d03920a1439b8e6f206e1fdc12d49d18e12281450c89310c66508c4eb4791ab72394a0b6c91d1212039401882210142027c0b687911cd239d450f8e7d0a060fac2f482cd0d1228145098883279e4a7450b862b089905b60b687918bda23da0b6c8f701ca00c4110816d27ca38aa0b6c0e5006208840508e750a06026c701809d1c7a027c734806d02421cdc737816d0ac239e42d085a31cee3914079818120f505b604f8e69013a38f4737838f059606c409080a11cea140c04d8e0300da037c04889d108c253a4407929d0f224a840b680ef02fa070c72249d193a218644f84a1f9cd2191c73e499d80da03cc999494da53a113248ec99d248624745044921813e027499f491da462490cb60891c8ed306cc0c08768923b039406f809b003e027c018809d03f20c3c159837f29fe253472a8e7f124208ec48e4a09aa26283a4ced27b2462283ca89893b0c665aec4ef499793961cfc51549298136265c703892901fe16a4707499781e203cc0778e910b52391a4a6c09b013e0acc4ce89330c5a28244a68255132d24ce499954304aa24924cec955143e09544ce527b81ca00c493d97078e6e1842a89d513145538167028e55050e39fab60c7070b7a5b02752c38f1d49383610c860e922b028404d8a03096a27a428b91e492130274721809b1c1a362407280df003e027c01881f91cba5c1c15988cf11920aec72583b50302242448a81e9120d5c1e04d8e0d013e3a0c142905b123a08ec7465705896a280ab5dc033003e148c7b684a92d7612929bac72d0d1a4dd4a3d4327807200dc19357038cea17728c9c595085a464ca105701806e09ac81856ff813e02849d351718cee10cc8b856fd8b7607bca1056fb8e7633ba624cd8f189237e2b7cc1090ee55bde39d8ac69bef0f4c0744c4b80c607e2624c46f1bed)) (q (ReplayFast.packedGroup 6 0x1a846e58b9700fa010450f4b9789fa1d543af880d106636dc2878dcf098e512c6248dc9260a37442f385ed04363702515c01d0d42011451582a71b9a11ec03e92b50ebe20bc5cb8ce51b952e5e1538dcd05320c0c350881710662e5c2638514972f374425f91ff098200e41f28dc9200a086c27f844d0bda3702515c01d172e011420087270ce61a8427d8a2b1b42365423d8295132e01f43af883319ca12fc6cf4ce5899255b2515c9f104fe257c0228ce51b9a28aca0a4ce5808a1bc403e89930eae05f40c287631d8650546d64b978dda0e246228dba803b1aec36c86d7003a2e5c305401d803a2e5e0398c08803b28b44af86bb172e3024015801d2869312e39e8b7e972f1bbc3788dd11ba637046e385eb046a2eb45c78b9d0a3210345cb4a2d92be1aec37786d90dae1bc41818a2d086a12343048c490436312c6e88dd31b92370416882350c99312637786f100464cda604c6ef0e520c14339931d263e2ffe04d855105752b9636c86d70c121bb43788389188a31445048de71bd237946ef8ae52db617a45824a2d92be19cc13f84c70a32139c4e2829511223652515c765256a01f250fcc511b4d285e6da86ef0de236ecb4f817f2aee28c40f48a2c94271bb4622838912be379c12086ef14c2295c2e684991bb9283e3768381224a3792504c6ed071231146d449f1805200bc98e49d7949e296c09c8a2c93a303e4242851325ee01f24e0ccc10e7a34f24ced2c70a1d2646b6c8b8692bf0c14230895f132226744e08df91bda37cc23a808f1b1527064c8899d138237c46f5847108ea37bca088d869383267437691cf071227024e2c6ef0e521bc415d8997298527063768c451bbe379c23a8d84933b267400683050606597a4cec99112be11841818df11bf25b7c00f889e93231bb41c4899109021bb46228de6932326444cdc6ed071231146c249998dda0e048928de6932f00e4012906a93231184182808c92bf11844af847908f6234c6c7495f88c2257c17c8991132e37c42438d86932f0174b6f49918a12312423684871b11257e339850908c21ca4182899112be0aecae3931e932311846f88487011a361a4afc7270dde1bc421a806309ee0fbc21d4685859a1a1249fd28b1292005c22549319262428c86d82271d4524c6498823504523962498d079048239b2494c92920fe09247294929847a08fc73d4921981226b4672491d845208d4733490f833e0eda3c8c13102f1029674a890f014a1e4248cc10d26ad245e2e68d1a922b2d4ca738b7c921f3a5411d8241045239aa483c167245523de23784631d61234e085808c89b7136cac848cf8cce48bc34685a10d7d096633785b50d221c1c12c8608918b028404f93a0916f1b9437095868ed319d43b448ad8e7a3dc44e0400d801a1cf446c48898af25212411c4610b011fa6213949f12d91da62ca842d22cd1d3e2c78579291115f604d809f2781154600f803103f10efe2bc8eb6877b148c9b943ab8e7a1cec4e24341896a59842c242af8ce2511a0b7c48709023e5a006c00d006605bc22b898908bd05be501800d02de265c157895b0682272c4bf809f200a289c12c825b0cde27e44c58bff141d0d067b689e9013e401451389a104aa280c25a82590cde27e484296a3141d0abe4cb816f001a19cc12cc0330d221afc291845684af19e48e4416f801a00cc22f41218dc61b9c304402788ea0aba006c00d01ca037c04d802f003e027c018809d004e1bb4b208705118608d41208249024205bc12988cf271e0aec38e921f03f223249fa814504ae0964a8f8f5b1179096646182352c821c1406f80e5024205bc129871d0dda23249fa801f005e05141208249119e4e3c90f8031013e026c15d81f904ae096448b95ab0fd202742be89071212059c23a89d284b33bcc45e4257803e00bc9fa81450ad2037c072830f122e028404d80910062027410d834306920d142f38e9320c61aec20085512a3e095c1a082591d923d9c7b08f691eca3d3c28183eb036a0b2c4ce425986820e3c12c43419dea22f212cc09b1e0e22f212bc8ad1f16257a129c09b013e095c15c416f9186590406f80e5060e0924120824700ce028404d8091003e027c018809d03e605bc8459091201e423c789908304360d241a2850307d611d407685e71f8a423422681b105961d3a090c8c30482091cb20870501ca037c00f809f0062027438e812104a60c1c0f9816f201e420c1a2838f2119094e38283b501be070c45e801f005e051404d809d121211d4a1188dc82431cb409086fd11a50486120824700ce039406f80a10136024400f809f0062027418381f302de403c8478f132106424410d8349068a140c1f580ed007e4ef47e294ff211a266c0d88121127e0b2c129927084af026c00f809f006219dc0fc82b282df039406f801f00620c1c0f980a5846a091c1209076804f24ec0528a27001a08d403380e5004e037c050809b0122027c04e89cb02de551c4c5834113424f941ea83bb2182405c78f90e11f9a437c12c825701da00fc0d881210a0655221a0c00d127609240b783ab004e037c0729547013e02748f98381123a208c46783408757009c06f80e52a8e24ec1838381104505be4e5816f12760294513800d048e08d403380e501be028404d8091013e00c404e83ab29fe26843b4830712b6095485e910121fe) (q (ReplayFast.packedGroup 6 0x25c8bb4dc39da252cc7644dbd821a36f423087729b7b3b8c35382d10a0e17cc6e08dbd11061a1a6e0c22f1dc536f62f98507253a4ae4226801900f136ee07f82d1045a11bc3264db99db236de26b95ac9b6b4d546d9c00d1dc536be2d28eca9b5b19c43604dab9b5a3b4495387bb0ffe36ac3414dad80de533c1d181091d9606b40bd8ec68d0317ac11792a70f761ffc3408dab8c8a191c6d4d1fd1db9369e353822f001a0b0c03581c50022006400381cb1da20b7c13b827d04fe0e8c17e8ec90faa4a7495a94b900fe3b6c6fd807505be54aca678edf02121404b4a81ab1d951a0635385eb05861a0213cc6a70bd608bc161843f012e02540088ed11d92406c10683a305be09fc3dd82790ffe1914341443f858601ac45587750b4e4abc0e281cb10b23b3413f8ed10d0610fca5892110c8a0e7caaa4da381b23b7c17f8edb07ea1a9c8ff925d098e191428793a90f8f216441845fb800600449fd44258bce01d43028ecf1dc60b0c117800d1b4650f40748edf021237ec24385fb1dba10949ad45fb813213f43b644259dc63b7c0848dfb090e1814767822f0bce364439b8ed70bf63b1c212833d1db25a6493294328bf71154006822f0bf6179c03a87c7066a5a6493a875500fe00f49728da5825e36026d1cee30c0a3b3c11782c30bce0b8434c8ed1012e072c95388ab0f7620cc6d185a51dbe13f49ad8edc9b4711842d28edf0d6613f428a8edd098e4e6a6d0c1b512963b1a212cec723fe181476780751dc600348df8ed30586135c76f80ff0e6e3b5c0da80a100ea46fc7698ee30c0a3b3c11783ef1b223b5c8ff925d084a1a646ce80e9021237ea6cfc491011110969c985fb00ea0fbc050842508421f1c6c0812f0a751f1e0af87c7025a50326ced30f1d8d366eafd8ed0915f0bfc771486faa223b4217fc4ff00da11b46cd886f209e091c122822f047637ec76a8ecf1d9a4cc493e8ecb1dae06bc17f94b9002622ba17fcd9b10de413c11d8ecd048e37ec1228ed526623b2c1178ecf24fa3b5c0d786ad01fe0b1c17f827f09fe01b440a929d10b24a8480f80970c8a2854768486f90de091c122822f047637ec76a8ecf1d9a4cc493e8ecb07b63b5a437c6ad01fe11b427f886f105e144a437c6ad0bd211b4437873d0c85366e23686ad01fe13fc9ed87da9b331cdc7724d939dc608a497c8ecc9b1f003435286a71dbe3b4c16c889e9b1717cc1f3850708a536261cc83b52421361e1da80b50351312677b8f5e981303d40dc4ae5876e1cc2517ca75145e04e45354a2b8a660d0250fc5af0681285e2cc84f09427537c7cb4a0994123e842668ede9413133c2648edc933703e49bf8ce4903f132440f401d803a266c0378c0893e30f9ca5c49c58dde265e0e681f89123509430288238072117a181c4ff08d6144a016c02508b500763768389005a026c00e86ed0606208c62286a1132e148c44849978086378c2d18de513a253c427f80751bbd257e0ca8b3691231bbc378851d1bce10d4a878ddc904700b400e89f10e4e1bb43788303188a59145048a17104616aca4288db2671208e37889f1005a59143768c451b76282400e83051426378c9728daf035a208c07a86ef0de21a84b3f875b0ebe1e9441981bb0a2a05f42639577289237742e68de6805b287c4af830504fe264c0be86ed0de20e246228149141206140e18dba803b257c00e802d143d0976031843c805b097400e802d052a265c13f89c51122133c4c8c6ed1321224607c8890938b03e437786f100c6312212ec01d005a0a544cb86ef0de219cc13f825d138a018c230843d098e14646d08a1181da224212ec95f003a00b414a89970db219cc12e8da10d76197c508925d1b3d284635d8da5052a19cc36c865f1b46365c37785510dae0c0c323889f1b3a18242f48a111811097613f80ed1122007412e8a1f8dda0e246228d9884bb131c00e802d052a265c376825d098623cc2668991871231146ee48f38dda0e246228de084bb00fc14a86d90ce609fc32290050cbe542c35d8dd91bf2376c0e582c9046a09749849690805b1bb41c48c451b89007601680751456142404d801d0ce6521a016ca2b0a12287c153801d00ee27c437886a11b9211bc5728dd1005a129447989911b4e2cde02c814c93231bbc37896e1166e18c44c848f3854e3724350830513e2007450f8a2b15ca00b46e383e7008a11bc14c8dc3013606340ca8db31b4e046c03e875711e64c5c6e0402d88de13fc153809b0dde1bc402e8d87087a00b48df4d878de2131c060850f029a20bc6d392b5008201f2572ca2b0a1253da516c4c919ca191c416881d097128ae50f82a70532370c1818dcd0d7628b44af8dd3059a2b946e4850714552b9604d889e943f0a9c04d89f10606033c06880f91b9a1aec4af8a1f113e28ae6e386bb1ba637443508dc907ce52e42f4881510b21a1a50fc6ef0de201742738435087a1264246802d15c90076181801d01ea03b46dc92c51b2500764af8a2b003a1bbc378830304fe287c6e68ded258a0a540318da1132e3126aee8890943f28ac4f886f104fe287c6248d871b7a366c4c9817d030a3b0c6d54d878dde018c0fc802b18113616322925c98931bc46dc8dc71b2a264c0be81851b4e2e5e030814c943f28ac37786f1054e371c02e8a1f07de5ba250fca2b054e371c4f886f10606) (ReplayFast.packedGroup 6 0x112a80bc10d01193dd6771845707ea0fb476c8f751dbe13cc504847915953dd622b810d1ee9403e15f82c71c563b4a7e6c7371dad3f1692d8f009f43121c7714f97906614327a7c0f901fa3d3a7b5c2351dc53d9e23193ba9ecb076c13e4f618b7a19643054f5f890211d476c8edb0c0a11627adc0fb01ee3d3e765823f1bf53bce1638ef29e9303dcb314f2580863b3278fc78d102e1142789cecd04823b8a784c58f0ab90bee6fd82471dae0f6c16280f510fe3b3402182fb04fe0a0476881d5237246c413b8edb0bce19649e68edc9e0f4a0477bd5fb012e3b4277ac0f507b6091c92a83c89de71a9c1804ec3866a0862340c075001a03a4a6782e305b23b4476786811da53aee80e93989d4f47846fd402b83aa3b440e68ecd006200ac1668ee526aa3a961668ee505823b4c26b88229bd737ac2f395b29bd7033c7528ed3249637ac7664ea58582366a706c3451c1a3b52748c2c51da6044c98b4de982160b5c6eccee3001a01cc0744dcf821e4f226e6c07306a61bac983812f236614ea473c4fd07d212e23c3c6a51dc519064738ee289430fac226423f8f0e08fc76d86411dc600340378dcd1dc2128476f91cf1db20f9c99891e3004637646f4821b1aaa0b5c7728dcf1da537a610b943c9bb3478c0118ee3047e3b6c3c38dcd1dc2128476f91cf26621fdc32095fb1e920874b168b488f0f08fc76d86411dc6003403793311d9a08ec6f48ed31dbe0b5ca1e423f8c823b8c0848e91047e4cc40468ecd092e08ec7698f4906964fba11fce910f0e19046ec8ee3001a04240378ed5047e09147668ed300aa542c92587730c0e0d8422a8d568f0f1904771878726620d24766823f1da93a5698b8ed29d233b8c320806f0212003407482e51dca4c5c76986a729f23b44998808d1d9a0acc24a82810d8a2d326f0c4951eea4742439c33d26461eec40b8561089d19067678ee30212378477286411da64be404691e11d9a118402b82290fee37344398ee10d4a4a64744c4951dbd19063208edb1dc61a9c1178109011a4cc423084911d033b343fb88729bc33b3c77181091bc23b4c11786411db63a04768808d2662124424a8ecd0fee0acc76f828116921acc2f2866f16991906771822f1b9a3b842508edf239e3b641f384710bda0b0c08491e1266200f476687f7038e19026e6cee30212504404693311dbe125c7668dcd1db537860378de11dc5376674491e29b9b37342508dd89b9f1a9c6e74e8985c601bc084801f01d13a0e230848108b60fb476c4e81821201bc4fdc09f13f539fe2f382dd1da20b5c76982e51dca01a415f950310b21a1c73dc6a71dc539d616e8ed1012e0b5c76982e51dca01a415f80ff0a021ab4a944e59836a01a419e8e5925424acc95c80150421396600780112b891e2615f82d705b23b3c76b81cb067a08443c4958c85df14141774df1835a06bc3d5cec706aa3b5a26bc0970c0a3b6c0368ee301d6038c06f84d71bf604340848e2b1dbe3b2c76984ff0d660b04140823b1be24aba26bc1c903c2181476d8ee30bce03ac0218475048201fc9e687550eae1d7476e87bf1cb21eac3ec8ed305820a04a5d81ed05fa19143fb86b307de3b7c26b84c29cb3044c76f8e5909fe140476d86051dc939660878ecb01d6025c73a82cb1cb139e61aa815f1adf04b46b74e7580ce4a0442d8ec7035606bc7648ed706aa52d2734d44b1dc1208e0898edf1cde03ac0858dfb02263b7c0878ecb1cd23b3c0718e751db6208c10d4e75821e3b2c0858dfb035a025c03381131dbe03ac237967f0eaa4ad442d8e0b1cb30b3472c4e6f89fa13fc735cedd2b9e3b6a734c097035a0b2411392812bee140472ccd991dad395e0af8ec69cab0b04140936f2599056e40687831caa0cd41aa815b1d8d39568dc91b11db6179c70c84509ca70bac28481b71c820452723c46101d63b7c0868dfb1c8b5a0477147c7a36e1f1c721c5011dbd1f1e1638461236e3b7c35685130f8e1a0a720c10b1da638f4771822f048a08ec7678ed524fa3b3271ec109021a3b7c0858ed3092e3b8c3598a670d8e1caca424e2f8bd63b8a715c06f021603a21e2c33507160f3c76b83d90789387e8fc942b076605ea70dc6a10611386623784731dbe385e2d08ee09c2b0e2c709c17d02f1383e0d782c510b5383623a8249089a4c940414e0b812e0b2c9504e0781a2036427f84fd0a023b6c76e8ee50142573c8df84251da5381616182c91da64c847684e0387ea472a700c2491dc537f698394be9bf303fc231882f19ca37ce3598ee29be306b40d58ec712963b226f7c3551d9d37b62f68ee29bd7090402193cc9bc714047724085839a3b346ef808496933b447668ed305660a045a44ddf83b2075476881e102163b4c15982811bbe124477185e10fee2d2611d8b489bbf00e422b4dcd87ce376c27f800d1bbe378c2e68ed30d6637342f68ecf05ca0424a8b4de9848208ec6fd8de31da5379607c807e9b9b37342264de39bbe01bc6f0c00d237d377e2508ee123be3b641f38ddb1dca0bfc2f494b90d4a3b4c40a92f910e23b343fb8dcf0c7a08fc38683891da9128608484410a1215a46ef84a10119377e02b91e29bbb03fc35985129bb711bc23584631bf6376677091df1db1374e32c84c09ba30a0411182fc9b9f17a476c87f708ce52e46e6d48d0c7d372e248808e9b93)))) (q (q (ReplayFast.packedGroup 6 0xcfc017802901d203ac3c38ecf02563b2406785050caa3b6c2f985838f2a3b2c0d585828f2b03ac11f94db1bb619346fd4655869a3b94282833f005e00a407480eb02e23b5c3c38ecf00d604ac764812f025a033c01b8d9108be115c2f3870708c21bac2de8ee31b1e506c34381ab11063b2c95c8dcf041a369c7694583812a0f7e9f19288869b05c47e6433f805e1e1c0fbcecf03130cdc771417183ee3c940958ec907721e1c767812f025a00bc01a8d9102e2179ca068edb1dc60cdc19d81891da10cee0d980cf006e072c1c78dc9254e140c3d98edd255249743228260866f08bc11a8ed31c5637ea0c4cf5f0cae0d320b8c02f005203a40fb8f2502563b243c38ecf025e04b401b865502e23b743eb925c82e300dc0fb8f2502563b2406781b30f0e3b3c035812d025e00bc01480e90caa0cdc3fd87950772045c01a8d910f823d7c7688733071e41ec81b86eb02e20f1c19f833b0b5a160c440879d07be06223e0c06b1b22191439986eb0cae1f023ebc06b0c8a19643e0c7c11da119566c8845f1db613fc76f86550a063b7232ac5290ca90cde0fb8f2502563b240d987871d9e01ac04a812f025a033c6c880dd066e13fc27e8edb1dba5034ae74337806e04b409781f70eb604ac76481b3012a033c3c38ecf00d63c9406e802f005203a43eb87b7077200d46c88edf29b64a0c0868ecb1da637ec1ed822d06021a8419b8edb0a063b7432a85e7254e3b4432c8f5e8cab1a7c32a834d8e661baa19bcd91281a391c22d41f7805200bc4ae8ee51b521e1c767806b02563b2404a80cf036639ac950929d0eea496c01b845f1db617cc0fb8ed5066e23bc1088f0b1b8208c400c8ecd1da637ec226846123b107de0b187871d9e17cc035812b1d92025406781b30eea496c1dc812f025a008401a8d91066a0d34780821125121bac76881c71b82567c7668ed30b6e07dca774e6b8a0e141473550fdab9e3b726d4cda90e16058a6d4cee502563b240d983b90f0e3b3c035812f025a033c01b80351b221bac2de8f5f1da2072c1c78da904c2438632390c3a4ba3b7228dc037005200bc280850709863b7c76d851b08ad36a604a80cf25521dbc28385051b523b6a7afc27d2b3a09da3c3c12b1d920254097812d019e3644870833506b60d541a486eb1dae3b540d987871db601b414d90c50b7a3b94861912b0a0e3b4479287750ffa4d841eb83d91da623247654f25805200bc4aec0eb01d11e1e870812d025e36441ad86eb006a17fc10d46078bfe181c37544d79dbe044c0868ed31bf611d4b4040cf819e3b9426b86971ebe0afc14dc0350435033e26b8f5f057e00d433e82cd058e3b4476980cf043650c4333829a819f3d7c15f80350432135c1668ed10cb60b4c76b867d019e3d7c15f803506ae182410d40cf9ebe43fc77282d31dae0afc7af8035043200bc15f82c71da6227c76f8f251dba3d7c06d80d7019e045c01b833506aa3b1c22b815508c247fc3c68787098e2572792c4d71ebe0afc01a84ad21fa3b5c79290ff1dca0b3476892110cda50c410d50ff806e43ea87ecf5f006e0b4c77290fb8c0a117a792cf251bf63d7c15f8037005200bc074900f1c823b94302845a9e4b43ec7af83551d8e0cd406b82bf022e00dc014802f02aa47b43ad8f251dbe227c76980e91c8e115a792c0d721f63d7c1aa8ec7066a045c0aa91ed0eb612b401a8f25284a3b92792c4d7004200d433e82cd09d63b44135908f03f63c9287dcf5f057e438601a821889af3d7c15f803504323d7c26b8ee5059a3b4489582d3079e3b5a86fc15d23de53a2861c32102560d5486044d79ebe036c06782bf006e0084014802f006a364407490c304fa3b4416082cb1da63b5c7158dfb0436179c2fe860509ae3b8c76d8ecd24fa492c76a83351b020d54706824902663b1c00492f51d91430e01782bf00523d7c01b8021006a3644b0790c3043643162fe9144a18700dc01780290042583c7af81330e6e4306ace8a15075d3d7e76782cf1dae0b446cc4ef5a5ca3b1a6f7c06900d637bc7634e138a02141c2828edf1db63b74050889e878b3b2c0d6833501d6037c7698077022a0f1476a83451dae3a4477a8ee2878b06b419a824307c24a5c3fe83c51c2605548f6875b01063d7c7714e13835a045c00294c91c264ada85ec1b5256a01a47a78e0b1da21d54406800f002e216c16782c51d9e3b4c6f48dfb2a22179c30288951db521be0da80691e9e422c8478755256a20343c18155001e005c8418ee511223b6c27f88951c16179c437508f9e9e42367d0807ca11706d40348f4f00060024002804302aa3b343c6928d2a16205c2f388951db6181477290838a020b4c950507f845a51e24a6c23d1d99128e76c8edb07ce13fc03680a108c23d3c83f8ee509463b2c841806f021638ac98b931f05b23b3c7688ed70be606bc4a68e0aa107142425244a38a1208fc2d184a2a0ff142416d90779c561292791c8171db211847a790671db601b427f830307ce1a84356844d1dca179c79187371da23b5c04b81af07b6383c3cf81bca0d73774771506788c23d3c77186b30a2a413e26391fea05f3d3c2848edd1412407e27e850ca03b0b6c6d98e2a8c830b0c0e3820d0f6620149ad944b08ae3b7476c83e50c81406e07a807ca0331eec93a88170eaa113400480809e570b3479549499292) (q (ReplayFast.packedGroup 6 0x5c476380cf006e00a401782ef1d9e0cf476b83c7019a06b40d88ecb1d9252cc5058ed11da6072c116820d24ea1d543e043c785de3b3c3c38dfb1ed600dc01781711d8e01fc19e8ed7019e4f9c2f383c70f0e37ec3fc83350eda3b4c44f8edf1e9e372428d8ed08edb1e1c6fd83c727ce179c06780371eb608b422b84610bf61db228dd4b31d92115c04a851a8ff30b6416f8ed31da23d6c1168dc885df1e1c6fd83c727ce01fc19a81711d8e01a401a8605258257ec10c8ee51dc63b4c76882e30d4e3d6c1238ed7036a0bbca8183bb0fb2587a3c3d3e70bce01fc19a81711d8e00d411f8ecb035a1fe476b833d1d9e1e1c10c84951cea3b7a3fcc78702e23b1c11f8ecb035a0f1c014802f092a390476f8ee301d23d3c17382d905c63b9476982791d9d1e1e010808a878f0f1c3c38ed6878f0f1c6fd80d927ce179c03f833502e23b1c01b8035067a3b3c10c8e7523963b7a3c3c3c71bf600dc014802f0f0e03a41738ee52396390a3c3ce411ee90f1e3c3807f066a00bc01a83c701c63b8c12382351da61f5e98b8ece878f08641e347878f0e034401b87c18106118422b478780fe05c476387c11dbe140477287871d9e1f1e19e8fcc8f8300dc22b807f1dc61e5476982470a4a1d743ec875524ea03449f3807f005200bc07487c11d9e181417194f91dca3b5c7688ef307760bba3e0d3e70bce01fc0b88ec700520cf49538ed7299e3b423cac1711d8e00a401793bf02263b5c98b833d1d9d10960228f4f1336143c8278edc878f3dac767407f806e115c23083c723da1d6c3ca8dfb00fe3b3c21287c11da50cee19d8ed88f833d6c72247b3891a3b8c9748ed88f0f140487f8ee4884b00d421282d70f0d01fe3ca8dfb078e47b43ad878b24b6118406787b300fe3b4c06884248f2b0f1c3c6883308c208fc24a8491092e3b2c76f8ed91dc240bc7918ed3084a40746f1407f88c2033c7b5879500fd1ece116907f0f2b001c10543c788c205c476380371b221e5476b87b3019a03640d681b1084a3b2c7648ed3047e04c40998dfb078e3b3c116845f0f825034a6d833f1dc91f062128ed3019e00dc6c8845f0bce50341078ee50f761ab49ed43c785c60f1a3d9c1711d8e045c0aa479582e23b1c08b81b502a910960b88ec7022e109416d82d705b20b547728ecf1dae3b4477185eb1e02496c3c59416884b05c476380cf022e00a401780e9113e38ac075810f1dbe37ec76581ad02aa4a1c8f680030eb642321e3c02f005203a40b88ec7006a36440d681b11d963b24a1f81310c0e086a177c09702e23b1c0678117006a06d41778ed3078e3b3c16b8425250e1e1e7098ee50c0a086a212c2d707af00d476142ef85de3b240998131006e36441e383d71d9d0f1e0b88ec7036a033c01b833d078e1fe41e543c7a5724e0478042ef82e20ee41268165078e3b3c1778edd23fa19146e0929a85df05c476381b5078e3b3c19e8069006e117c2f382ef1e023b943db84250ff60f0c76543c7819e05c476381b500d209341e3950310b200dc87d8ee527ce179c2ff94cd1dc63b7435386470d0519569598583866a08721e3c03721f63b9428295051db90d366fd833ba8663b8a0b8c037067605c422f8eda82e305c41e38ee505ca3b3c1a682e11da2072c067802101c60b6c76983df1bda08321efc22d1d4d0d360b883c71dca0b94767806b02563b241738ed705c23b441c781cb05b63b4c7ad834d012a033c01b87b325724aa495082610a061914861433b82e20f1c77282e51d9e0b8476882db1da63d6c1738ed702563b24097812d1b22179ca068edb1dc608bc19d43c782e20f1c76982d505ae3b4476783df0f66160c2f392a71b263dac6fd458382e20f1c76982d71d9e04ac76482d91dae0b54768838f025a0ebc9f38edb0be62ac21efc12b1d9205c41e38ed305b23b5c16a8ed1071e0b5c76781cb019e00dc95482610c8a43821e3c12f025a00dc6c883df1d9e0f1c76d83d78c0e117a1e3c12b1d9205c41ef8ecf05c63b5c16e8ed1071e0d347ad8095019e160c6fd80670a0e03743fd86551daa0f5c1e346558692058a2d3c2471dc5160e0b880e327a90f7e6e083de887f3d6c2f985a71d9a22bc6de8ede87bf3d6c0678037004200d41ef85010a0e14147358edf1db63b742f3845729c2380c2308ed91bf63b8c35394331d021d743ec887105fa18fc13f930c87bf01ac7ad834d02563b2404a80cf0eea1f6421f8ed707be37ec11f8ecb1cf627921efc34d02563b2404a80cf006e160c76d85f307bd160e22f84570bce146e230876c887f3d6c13c8ee2869b05c4071812b1d92033c014802f019a06ac0d98ecb1dae4d5411f8a0b05c63b946fd8ed31d9e08b419f8edb1c32193219fc6811dc505c601b8029005e1e1c76780e901d60d3477286551dba160c76d851b1d9604446e78ed302e2115c2308da31dc505c6017802901d2146c76594db069a3b946e78ed30d5a140419f80eb02e23b5c3c38ecf02563b2404a8795087d146e2c18edb0caa3b741a68ee5005e00a407480eb006e1e543e08e130a363b4c32287c708ad1f060958ec903561e5432a8edd069a3b94017802901d203ac3c38ecf00d6025406780370eea21646c286888f2b0d3477287871c5e3b3a2c1c34d1dca0cfc017802901d203ac3c38ecf02563b2406785f30a0e160a32ac34d1dca) (ReplayFast.packedGroup 6 0x3b2c6fd8ed300fe03a40678ecf0e6e0f146fd807f05f63b8a067c8971f9901fe17282e71d9e225c76b4029805e00a401b81711d8e01fc76d80cf0a0e140c27f8ee51dba3b7c25f85a51d965ad428b82e505b60b9c7678ed31dae405c44b8dfa819f0bbc76481711d8e033c08b8029005e08040ae820f1dca0f5c07482111dbe536c99c8ecb09d23b4a108c29b04223b2a14dc07f1db60a6c7678ddb005e00a41078ee5237e3b4c1e3823f1bf637b43e243c7841e3b9414d8ecf005200bc1088ecb047e46fc6fd822d1da508460ae820f1dca0f5c792820102e23b1c0678117035a4a2a107c15d1e4a08041778ec900fe3b6c0b88ec7004200a41078ed326723b7c1088ecb113248046fd421182ba00a41078ed3005e53c2107c07f1db60a6c76785f302ba3c9410081711d8e033c014802f1b820f240d68ecb047e50f46fd8dbb1dbd0576100829b1d9e01fc76d81711d8e033c0ae820f1dca17cc72c8ed705b20b7c7698ed11b8222bc9538edf0f76205ca7d8d8b08a50576100829b1d9e01fc76d81711d8e045c0668f4f1eb63b7c769879505b60b540ae8ee51da21e2c2f98fc4841f080414d8ecf02e23b1c067811705ce0b8476b8ed1036a0cf4993420180fe3b6c0b88ec70ac23b843c3807f1db605c476385611dc20f1c14d8ecf00fe3b6c1088ed704020b6416f82e71da63b447728097039617cc6e095a2840308041eb83df1dc908060b88ec705363b3c107833504223b5c03f8edb05de3b2403480cf0eee1dbc3ff92a91bda146c1008dc11da61cdc77294b307aa3b441c592cd0d0e09fc70d451b85363b3c1778ec9019e3724a598ed0841f01fc76d829b041e3b3a108c07f1db605c4763829b1d9e0cf4107c20f04223b941eb8ded019e0a6c767802f03124a22108c20f05363b3c1778ec900fe3b6c0b88ec700d2033c01485f307be4a84944929d257237041088ed30032071c99c844d1d9a3b7c23792f91bf50f7e03f8edb05363b3c2f9867d006e025c04c88f51da23b7492e865b244d083e14d8ecf00fe3b6c01b820f012e02647688edd05c24974772865b0c19083e28d8ed301c60a6c76781711d8e01a4067802125424ae41078ee505c23b441ef9322841f01fc76d80cf0be63704107451b85363b3c03f8edb02e23b1c03480cf05b60b547728ed10be6025c92c8f0085370a6c28d82d71da63d6c0b88ec705c63b5c0da8e7e8a370a6c16e8ed1012e033c16b8ed31eb605c4763806905c63b5c0da885b0f3e146c76583db036a06f228dc1711d8e01fc76d851b0ac2135a28dc29b05ae3b4c7ad81711d8e0b8c76b81b505ba3b4404b80cf022e00d432a429b85de3b24099813102e23b1c0678117006a3644792858305363b9486283d704420cd495981b51f990a6e2c1851b00fe3b6c0b88ec7022e00d43b88dfb08de0a6c2f38451102647b410c833502b1160e28d8f2505de3b24099813102e23b1c0678117006a36442c18dfb047e3b2c0d687711dca43141eb8221066a4a1a3b8c07f1db63b8c6f482ff1da5160e03f8edb02e23b1c2b08ee10a363c940678117006a160c3b883c7835a0f1a2c1c07f1db611bc01b809900063b7403e84bf0ebe131c7cb451b9e4a01fc76d81711d8e00a40178edf287a3b2c07481ad021a37ec28d85611c2d146e03f8edb02e23b1c06781172516204404c846908a73b748e68ed8887f179c10d43d7806e025c04c8ed11dba196492e43c9a8a6570c22942ef879210fc77282ef1d9e05c476381b1012a01fc76d80cf022e00a401782db1e4a03a40898edf09fe1f1c94343c982e23b1c1778ecf07920cf41eb43c99da60f241ebced7087e36621e4c3d71eb60bbc76781711d8e06c404a807f1db601a4067851b0eea47c43fe85611dc2168c1e483db1d95146e03f8edb02e23b1c014802f09fe03a476f810d29b637ec44b8eca87af3d6c21f8ee505de3b3c0b88ec700fe3b6c01b82e705c23b5c768833d07ae140c76e869b24b910fe1778ecf02e23b1c0d8809500fe3b6c06785f30a0e160c3c48ed31eb610fc28d8dfb067a1fe476b47898b0601fc76d82ef1d9e17cc0b88ec705aa0b647688ed70f120cf42b0851b1dc21e1e7a785a11dbd160e792807f1db6141c1778ecf02e23b1c0d8809500d2033c3ba925b0b063b4c6e0843f00f237ec3b6c00724fd160e0b88ec705de3b3c03f8edb0a0e06c4067809500d21ddc40b877510b217cc01b86870d121a843228e3b1bf6475c76f925d260a3b7228dc07f1db6141c28d42ef806a0bbc2c18f5b116a3b4a2c1c2ef0eda00d43c382dd05c60b5c7688ed71da6160c1eb478785de0a6a3b6c07f1db605c47638029005e00d428384ff1dca3b7c172943d25060884074810d078a37ea177c07f1db600d417782e31e4a086419a851b0a0e366228dc1711d8e06c404a80cf022e4a1a26bc5a31dc10bbe1778ee287af01fc76d81711d8e02540d88117019e4acc2b08ee100d20e3c9eb83c78b463b2a177ced702ca01fc76d81711d8e00a401782ef05ca3c941e384ff01d23b7ca6d84d70226043476587551da61e0c9af833505f50f1e0b8807f02ca0bbc1728f250bce3b1c0d880951db601a40678029005e1dd43bb885b0ffa205c3aa83d701d2135c236844d07d63b7481b83cb1da20e2c32c912a85df458409086090dca04d203fc7871bf64f9c2f3807f066a))) (q (ReplayFast.packedGroup 6 0x21606a8ee3005a3b9480e8ed300d6043476f86b301c608fc76580552a023b3c117822910621f644f280851dad08a606a8ee3005a3b9480e8ed300d6043476f86b31eb608a422f40d59dc600b4772901d1da601ac0868edf0d663d6c006806f0052179c3028ecf058608bc06a87d50fb64ae4419820d038a071c7668055007608a61f683f51db23b7423c8ce481ab08a4768802d1dca40747698ee30c0a3b3c11782c30bce01ac0868edf0d663d6c11f8ecb13ca0c0417e8ed71d8e09fc72982ff1d9a190406a8ee085ff015496d4229805a3b9480e8ed31dc61814767822f0586179c035810d1dbe1acc7ad823f1d964a9c95c87d513ca374476b8ecd00aa0216720808a80d700b4772901d1da63b8c006823f1d9601bc07482bf05ca0b841738ecf1da23b5c11781cb00d6179c10692b90faa3e744f28ecd0d663a243b9406b847e3b2c0168ee505ce3b5c0d782e11da2025c80e8ed31dc60b94767822f00d60afc7ad82291dbe1acc4f287d110b613f487e402d9dc600340378029010a179c2f585e91d9e3b6ca888ed104523b7c7a785010d4a0bfc7668055039a540401d80e307ca0fb41fa802d1db23b742308a2c85ff3b8c04285e91db617ac76785e705fe038c6ef821a85ff3b8c04285e70bd23b6c1148edf0d4a14047a785eb1d9e544476882cd001a00b4230851310621f6498b8ed3047609e614082fc805b00b40444229821a3782042cee3010a09e476f91cf28223b8417f8ecf07863b341149298878709e476f80851db6141c77191cf1db2119c1f3844d102a496c17f8ecf021a01bc6de8ed3263e3b446c992a685ff0bfc47a80851db6141c77182791dbe473c76c846707ce113440b810d00da003411f8ecb2a223b4416683c31be21ddc7ad8e94878754447688ee3208e40d476982b31d9a08ec1408b4a85ff021476d85071dc609e476f91cf1db2119c1f3844d253a01b433e800d047e3b2c03780290c220bfc02a81cd007616fc30488b90e163b1c92595fb249a06b47698ed11dae3d6c70542ff8cfa021430882791dbe473c086806f2c5a53e477182791dbe473c3fb810d001a4c5c5a44279810a3b6c77182ff1da6234c1e18ee1010a3b6c77182ff1da611b43528f4f093a3b641ef929d105e128c13c43c3878623d40428edb1dc611b43528f4f0a0e01b4006823f060620bc419929d08a21584763851b201e1dda1e1c0851db63b8c17f8ed3021619f400693170c2109e66728edc810b3b8c006806f0052021413c8ed3045e08ec7678ecd00aa073401d83ed07f2585213cc0851dc6003408593171b263b3a042cee3001a09e476780851da6042c98b408584f23b3c042823f1d960f0c76b81af07b6183476f850107951836086849501190f2e77186a705d619f476f86c5126e24d492943c39dc61a9c175867d001a08fc76582e32a56086476f86c51be20d146f785011daa24dc1f0925284f33b8c006900f047e3b2c13c80d9035e06ac76b8ec91b1e36aa13ccee3001a403c11f8ecb07863b4c7ad86a70796279476b82790a023b7c24a8f74879701ac771800d00de00a43ea87d12572514410695991dba071476683f500aa00ea1e1cee3001a403c037810b263e38ac76882d91dae0f0c19e829b1d8d0f0e95387b70ff600a43da83cb1d920e2c9224347878605e2180cf5b047e3b2c014830113ca0f841a38ed68b070b0c27f846d0bda3774417929d25724eb206ac0d5047e3b2c0d68ee30d663d6c006806f09063dd471e85830a0213f47728edd26aa419c76b963f1061160e161806b110d03561618ee3013203540088edd07ea160c77084831bba20bc95c93810419160e04c8edd092e4d6a274c4ff035a11ac2b084e9002624fa274c46b09d1146e76581ab1c3e3b22274c1ad0ac22522229c05501150f7e27f846326ed0f5e1eb82d7078e55ca1ebced308be0f5c77084851e9e00e41f283ed07ea3b6476e84fd2a2235547688ee50d5a28b21ebd44b1f423b6422f95cf008a00cc76e8ee307923b4c12386b313350f261e3931687870e2c1e143c7a08e542c7668043021e3b2c0898edf00ce03ac6f883c51daa08f403d92b52a2239bc7688e0b10461eaa1e2c33506920d14763886f1dad0d5601485611d8e0d540af4347868e3b5217dc22d1eb64ad404142ef9d8e06d46ce42ad8b6e178a124cf4f1dbe03d46d740d19bf63d6c76980d105b60b5c16a8ee51d9e3b442f58235254e092476d8475203109266fd8249053700a497242499d8e3d6c76982d71d9e0b6476b833d046a0b6c77285eb05aa3b4495392750eaa1edc8f680cd02aa0014040821188c212049c98ed8841f0b5c10c83451daa083c76d821b0bce0f9c234804504223b94709844d102e1d7c70080808423179c0398ee3042200340ae8ede84233d3c27f8e0c841f0b5c10c83451daa0d3c10d870b0bce01cc0148d91284a4ffc3038ee51dc637a4709800d1b1e37ec44f803b04923b7c01e8f4f090e423c3ae875f10e220cca09863f0a1e3b842e484c7041e3b6425f8a08841f123c2a58434840319b415e417188ea52e2073c07329f23b443aa881b001a03a498b82e51da63b9435385050d09033e1ed81bc80ff3b2c6fd807f019e3b4c35d8fcd01a2036c0398ecf01ce03846c8833d27d63b3418582ad0552474a03fcdb300fe057616d9282819f01cc0678ece80ff) (q (ReplayFast.packedGroup 6 0x3dacafb406b890a020a016c06b1db600ac6fd802d01ce3b3c116822905363b1c0da8ed700ea533c76882350eaa49d4991815314b908d61248edf00d63b6c0158dfb005a039c767822d1eb60b740418ed908c24e4a114c2491dbe08d40358edb00ea00b40738ecf058600ac6fd822d1eb600a41778ed105d23b64022847b05ba4bf43aa801124ea082c19a94cf04510ba61778ed1013e08d40358edb00ea00b40738ecf058600ac6fd822d1eb6019c1f682e92542026476e80e905c23b9417d85e70bf60bf6230935a85f7039c7678e2f11e90ba60358edb05d2115a177c2491dbe08d40358edb005a039c76782c3005637ec1168f5b00ce025c6e492a10bce4ad416e8ed907da116c174c02b1bf600b40738ecf08c20bea16ec04508f63792124c23500d63b6c03a802d01ce3b3c161802b1bf608b47ad806704923b8c00680e905c23b4404b82dd2542372495a85e72866116476c42dd849201ac76d80751dc6003407482e71dae06cc6d08ec884f306b476542499dc6092476e8ee500d63b6c01680e71d9e0b0c0158dfb1eb6019c35385eb0d02506c76b81af1b5d09260358edb2b9e039c0358edb00ea4a3c01682eb1dca09241748ed71d9e0b0c0158dfb045a3d6c01482ef02be1c2c7b091fc849301ac19f8eda846b01ac76d8075005a039c76782c3005637ec1168f5b05360bbc76b94cf1da209e476f823504923b9422c8ed9008a01ec3aa8ee324ea17ac9534279805a039c76782c31eb600ac6fd822d05360bbc76b806b1db601d428084fd1dca3b740509354849301ac76d8075046a3b942828edd005a039c76782c31eb600ac6fd822d05360bbc76b94cf1da2179c953935b24ea1d543d94235805a039c76782c31eb600ac6fd822d05360bbc76b806b1db601d46da406b805201ac06c823480d700ac6fd802d1eb6039c76782c3045a37b40358ee2846b4b9411a8edf005a039c76782c3005637ec1168f5b1d8e09e42f382dd1dca3b8c124806a85bb00ac6fd802d01ce3b3c11a8edf058608b47ad864d08e6385a13cc02d01ce3b3c161802b1bf608b47ad806704f23b942f9850711ea1db445542799d8e08d476f802d01ce3b3c0158dfb045a3b8c2f684750f8a09262d2807e846b00b40738ecf058600ac6fd822d1eb611bc27f8ded0e85039e6ec82e51dca00b40738edf05c63b5c0158dfb005222bc76d83d70bce085c0af8ec7036a39d2073cdd9005a00ac6fd80e70b4e0b947728e7b05ba3b441718ed708c23d6c0158dfb046a09243aa80828493025c7ad802b1bf6019c7078dae846b0b9477282e31dae00ac6fd85071db6123411a8ee281cf376416e8ed105ca3b940168f5b005637ec77182470d4e039c76687d3045e191432387d51dba4ad46db94331db1039e0168dd905ca3b9477186a7005637ec12382e31dae01cc01481cd01ce31ec11aced928661d743ec89e51b5d039e0e6802d005637ec1238dd905ba3b441728ee501ca01cc0148edd0c8e039ca198ed900c600ec1f683f31db6199423a8b90845f0b0413c402d9da600b477142299dae0cf472b4211808a11ec4cd40d185aa0c3a042c227038e010c6f281ed0f5e1d72016c02b1bf6003401685e7045200b400685eb0bda3b9476d807185b6597a016c02b1bf600b40398ecf046a24bc016807100ea01ccb834071805637ec0398ecf046a01c41248ed7059e0bba016c00d005637ec01682350fad00b6016800d005637ec042822f1d9e184498f80e91da2034495392750eaa020c01582111bf509167348ed8845f003498b4085801a00ac6fd808504530f2476740d583ae086a042c02d1dca00340158dfb05a24c7c0748ed101a24a9c93a8755010a3b6c283806a810b00ac6fd8e830056020c6fd406b88ea1d0a016c00d23cd00ae01580d51da500ae01580850bce01ac76d802d1dca3b8c006806f0052091476f91cf01d23b6417282e105ce119c7678ed11dae50441178228848b00ac0168ee51dc6003403786b305fe08fe17280e8805702142f3806b1db600b47728ee3001a01bc0148d9101c6042c0868ed31dbe13fc23682fd1d9e180c015823b048a3b3476a805510fe07341a1803b218a37f41f283fb1db2113476e929d1bf100ae042802d1dca0bf476786030bfa3b8c0858ed3021a3b7c359806b1db611b427f823f1d9636440158ec71bba20c43ec89e51cf23b5a015c2fd1d9e3b8c0858ed3021a3b7c359806b1db611b427f80eb010a179c036823f1d9601bc01481ad1bba20bc418882b253a1f6422683df13ca004c1f58ed91dae216c76e805700563ce217ec06b1db63b8c0868edf02163b4c071800d066e160a042c06b1db63b8c00680851d9e0bf4071810b021a0cdc76985831dbd0bf67718085005a3b94006806f05fa0bfc8f38ed285ff3b3c771800d00de03a4771822f00d63b6c2f6802d1dca08fc76582e105ce3b4476b92a723ea279217ec06b1db63b8c0428ecf0bda00b4772800d00de00a406a8ed30d6608bc76f91cf01d23b6417082e708ce3b4476b941104533b844398ef481ab00b480e8ee4810b00b4772823f1d960b94ad995111aaa54046f88ed100463b348f0809700d63b6c0368ee301d6042c0868ed31dbe0b04140823b09fe5aba035cee3005a3b9480e8ed300d6043476f86b3010a3b3411d823f1d9608a441887d913ca3b5c06a8e5308b9) (ReplayFast.packedGroup 6 0x1c7688ed71db63b8c23a9681001e1d549b88ec8800b0044767800305363b1c01680e101be00ac6fd80291b220f1c03d8ed7000a3b4475282cd1d9a3b9492581cd0c060d3c035400580f63b5c0088ecf000a0a6c763802b1bf600b4075802903aa003c76492f5007a010c766829503e501ee01681131dbe0044767800505363b1c0158dfb0006036c06b80eb05a6422c772807b0eaa42f4af84011805637ec03f8ecb0006035c01482c3059e0b247698ed71da2004476483a329e653bc0be93c31d99004614d8ec700223b54001802d01c2381476f8005005637ec07593af23da1d6c7d0808280230a6c763802b1bf600b407580111d9a010c00182cf1dae0b24768800500520dfc19a92f501a5004600182c31da60b2476882d11dca00b40718295039e0c243468276800b00b407180df03ee000c01680df005637ec0028ed7058a3a447698edf02a60f147008ed4800b00ac6fd8011068a00144a68ed480ff000c016802b1bf6043c76982c3058a3b3c76b807f002208e40028ecc80ff000c016810f1da60b1476b82c11da20b1c77282c31d9e036c06b802b1bf6001c76d807f0eaa056c1aa84d680ff039c016400780060b1476b82c11da20b1c77282c31d9e364430291b9069e0d5cb264003805a038400180071c0e536a003c003005606240168115000e3b7403f8edb040314949ad400785363b1c0158505000d062600180d905363b1c01680eb01c6037c0158dfb0226384c76f8ee504023b3c39b8ed7031257da100c07f1db600ac6fd85011dca18141eb407f85363b1c016802b09fe141c76f94db000f01fc7724005805a038c0e6821b0e16038406f802b1bf600a46c88345069e3b546fe82431db2083c7694003805a038406f802b1bf600a46c88003000e3b3c0028011068a0d3c1ab8ed5048608f47698ecd039a01ae11a820f1db100460158dfb249a3c4a002c29b1d8e001413c800504921d743ec8755101a0a6c76381b11d92000c0038ecf041201ac769802d0052536c008834f06ae082c76d820d1d9a08a476881d5074653cca58912b1b120802114c02d01d608bc3568d98841b00b4a6d80e301c2037c0148d91039a08d476c843f07bd082e01694db05363b1c0d88ec9005637ec6c883d7287e181a008c02d000a09243aa87bf05363b1c0d88ec90006001c767820900d63b4c07194b31da200449268ecc8023072472a40058006001c767820905363b1c01680eb005637ec033927f000a010c9438ecd066a0042104c029012e025476880d39d92003e1d19244800f00ac6fd80071d9a071c01680eb01c6000c00782450eaa49d410583350f7e08a47698e551da2083414d8ec701a652cc10481b11d9109160038ecd005637ec021800f005a03ac03d400784523b4c007800305363b1c016802b1bf6034c00381ad1d96536c12487550ebe49d441982451db636ec6cc4245805a0a6c76381ad1d96536c00780e101be00ac6fd8029048a0b7476c8df308490b7603183ed0076071410685e727090916016829b1d8e06b476594db005637ec23d848504890926016829b1d8e06b476580e7a9b603ac0158dfb20be020c76c8ddb090a039a003c2291da6003c14d8ec7005a03ac0158dfb00ce216c950927f1a9e1d5495c80070106083423084490bce117476d40d385363b1c01680eb005637ec04b809501a63b4476484430f7108a6007800305363b1c01680eb005637ec0878ecb035a1ee419a806b012e02546e1406b85363b1c016810f1d9606b40898edf01d600ac6fd806710b649fc3aa8045010601ac76c846f01cf3b84a258eda801f00b407180df0311000e14d8ec7005a03ac0158dfb1dae06d400180e71d9d000e14d8ec7005637ec01680031da6043c765800f24963b347838153805637ec9258f128007003c0158dfb000608e411682491d9a07347674003805a03ac0158dfb05363b1c76b81b5000657dc7674003801e00ac6fd800300863b34008c1cd005a038c10c400385363b1c76b81b5005637ec033802d01d649fc0078ed705363b1c01680e3012e000c0088ed102a63b340e7824904521d5493a82dd10fe3b3a16ec33d0415092601680e3005637ec11682191d9d08a601680eb005601ec6fd4153801e0a6c7638ed7005637ec11c81531d9e0cf449141539dee003e14d8ec71dae06d401680eb01c200ac6fd8029066a054c7678229012e02640078ed11dba07541248ed918f63b3416e8edf02260ba216ec029012e3b440ea80991dba00b40708c7b1d9a003c19a829b1d8e06d4075802b1bf60b74174ced302aa499cb3142dd805637ec1e28ed5047a2302124c229001e000c19a829b1d8e06d401680eb005637ec1248ed302263b7c23d950d00f9092611480951d92003c19a829b1d8e06d4016802b1bf600a412494db1d960f6c0aa92cb0f1605f43fe8346849300ac6fd847b04921d7c419906a849300ac1a64229866a0a6c76381b5005a03ac0158dfb00ce216c95087550f3e4a3416e822904920cec76942dd85363b1c0da802d01d600ac6fd806700523b7ca6d81131d963b4c9af83db27ae3b2470a8c0884930a6c76381b5005637ec01680eb066a038406f80291b2208a476987491daa0d0c1a582351d9a010c11c8fa125f908d60e68dfc845300ac6fd829b1d8e0cd4437415385363b1c76b81b5005a03ac0158dfb01cf)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x53a48d28055066a4be48f0926b01c63d2ca80943b0e1609fc67395a51429369eaf68da702520c840e6805523c2038ca808daba97a07e26d3c0551b4e47826d4c451094215848d34da39b4644ea6d3c055039a01bc06f8da09b4744f4274913e9b4355740fc4d999b32366a6cec56121bd366e02a89969b333a4c24895689b270d24af644ed89da51226c8c56f15f1363e29486c29b1719b42e282690cbd36166c281b1035a06d48034d859b0a06ac0d98fbe9b0b3ec47d64d7d876209ac9b2420d841a0eba6b8c56d15dd353e96f87169a97185ca7e4a49949204e454c4ce7a23e3d2c141913c98cf025c16092a0984f164428e86c709ee041460447b38cee1ecca0f955c98430bb40f382dc981f1b8c373860a981313dc42084f097a304e4297840d2a79160e29981670b052eb630c85af21d52d461e992ea969714e40a24b49876a292a591c3771bfd2bae13485c503bd2b9e60d8b1902ce30322e3c72f0e5a171a558c697286108f634b958f047a5b5a522c42305591936408864c9417026c15949f58436544416b82b28f671ecc2ee49f1806e00940a6499b8c6218ec660495d96fa18bc5b947b3a8e607c42f242e392ba1e8a0eac1d505c61eca4aed28d02ad25360769000928f2b9c09c8a90926f2bc45258139153524d637385f292630c5caa8492f8dce0c84b194929a82213ea491ccab164604e4607491d86d6569a48cc27d05650b3eb1b855c85970b3c16590be91ef444415948ef876a1ca48b8967891cf04b40af48b98dce1b8c37481db225608dc30548b58dce1b8c305834f0e711d4629987508f8b06ac3e242918b7a0a42118c61f046113a607e84e8860703f418148af88da23da07bc0f72d0112ee28084ba915b19d45a8426d8b9209b200dc5c9003522ae2bc89468fb71f6c92147d7845a1f5a44fc4c911cd1dee2c7877a85f71b6417d489989fe3d9a014c1130051225e2ca96ac875722b41d5488f81364c6a443c67127f9220e2de8f2090f3074cab5487381da592a437c03f2d21208e333947a893f127c48c481b8cd24f4240ac6672d51204608396e68fff0f4490747fd80de4dea223c223088d1fee1908d708ff31c0c30547f783663a1a3edd5c12d351f5e17590b88fab15b48a3463f8cce44122a6c63f0a990dce1b98c208fa718bc9bc47d1820651223a6c1030e991f1e02f923a8f8b03bc9cf41578362055a3e0c5910b551eee141967a8f730ecc1da903e887301741f784df08711ede170865928b91ed623389f08f671b847ff42fb8dbe1b9c17d46d58b5e185c2b686d48f5f0fb493c47ab8ce650123cac21b2a1616ec2ef478b8cde58323c4c70323aa56acafc82e510fd1b5636a9208895712ac9c284a88f0f08540ef477b8af615623bbc7092b620c741e791fa8eeb14c491a8587026e59da3b9d35b26891dc62b892a48edb19e4a3847498de2529a3a1c3d32b1d1b56801883a8d7302e4ac046878c4e08148784685961a188459c4681886a10ec02e91e485231a5ca1886650cda0a4232ac7091d59193615e82b3076208da320c4232bb518fe31f856f10f118fe566856d159d1836a4386c68c0f16542ab43978aa60e5a0a5c0610aa6481c0a545fb86ca17ce1b0836305c603522e9d0bf071e433a2d3c2e30441160e25a95830c9114960eb8d548a3719ac8e342ad8cd20ab211ec3b90479135e18d888e89a313fc28744a38096103cb0b80ac888707ac42f87df2dea174221fc03d0c1510960fa81f90ce64b8a119cf7d20863c647e490b3216e132ca1c4225846608921ffd6891a4210246a543f9956e0fce39f8ad887af06b40dd43cb8d721cc21e4c6e706420c7caae95da878f16bc37d86d4878b0c5c1ff43c388465ac21d3c6172b990e5e030934708750d7e9ff845686af0b8c1ea435581c6070a1a6c1ad21950d2e6178c27081a30a21a3c4ff20f50cfe5228aeb02722a5219ec10301910cee92e84f2866f5bcc2b9430d82361dea180c40d2cb10bfe02c80c485f74ffc22d42ef85de185430f8b8c846724c4119892885df2e3c3158bac846318643138bae801f003c75782310c5e188c6ba42319d5e0bbc6be4225926224a411882251cc90bbe2e48eaf17a108a60f4822906650ba61d18dd685bb27d42e842d1a8e61782117c22f0e2d0a6e33891bc85130a2487c90bb044e3b12144c91d1cfa090484042798d1a1ce2124c6672d5240148ff95a4848b1a3c07442438b6a58ba11fc68b055d08f61268392845f1bdc39e8ce6845354bc2e9420f87de4972106cff7074d01ce0508073047d082e26c84c0805700ac7978f1905023ca2104c51723b907de18e912283ab1b84374836083131bbca4b415b8ce619e42954153896a134484240e780e608d2070c1392b6a152206dc28926960caa06bc42121e9034e2b693a280ff05941cb407b8cda09ac331406b8cf2319a01ec6e70dbe0d7a016c05327d100ae0159103050a424a015c28705064222014c2db0d760c32008c2d7039a542c18581f52c7a418a007ce111cbe38b46a4400789b20322002c4df2a11000e002833500223b3c14d8ec7000600b4003924b1d9a3a946cd4007800a0cd40088ecf005637ec03f800301b600b40758ed3022a0b1c16080071dca3b4476d8ee3236237ac2f386031dba50a4ad28db8800b0a6c763802b1bf6000c01680eb0052001476982c1058a) (ReplayFast.packedGroup 6 0xb7c6c4873703b936261348d9b0dda1cc46c48d9d964a1cfc59d4d9b9b361b6439b865c9b3709a43988d891692366639e8b249b271b9c39b865e9b0b2a240f58ad29b070c940a24d7b80de4d422b3c6970acd35e62068cba9aef0f446b7c69b0e71339e2e184be994b0bbc5c94c7b8cce520263ac67523b9181e33891dc883701bc04d8b37007646cc20d860681a3043c0684c67842a31d2602cd6f25c92f1e23490e48beb16cc2fa4bc587ce103a5dac46920d12ebe05482929203186cae548fb8c36575246dc4ad09ed2356804857b0dc23ada037c8d5175e0da446d890100de1cfc47d4901975e0da446d88d50afe240203ac1a3114e067a037c07500de2f125d8c3b5018219e415e40cd819a01f25d7d23111aa240639e8900972b16942544b65881a1b525a7c5af0c2a173a444c58f11110eb613983ac874b1bac1d29674920f14cc48348af915e2d3c6bb86331a852d3e313861b1a7922be5ca8bb10c322ed2103c8af1d7e081c8ce41218dce1b8c374860f2c860482457cea9115e3ae2550c1332c4d265e2cb855e929308742dd81cd0bbd24fe1e782788e8f1d1c2cc872d09f522ce459818303023dda459c00302fe3c3243fc7250d7d1fde6d887b10b224d1238acd791af64d9c6c146b5813a03a2301d0731e9650ec7d345fd9e76061482c44e981be0222250c4a116ca38dc69d863b175d12862508d492d062ee2250ce351c6e18b45ca443d9e864194a1d8ff2882710ec21b86752bf110162028cc70e763322202c73d0e7e35221a9c00508a5004e49f801312910d1e25a94e485ef0bb417b8c04815f13f4265850d258e02ba179c5790583163c2af4235a366157210cc53319b505562a0804d0825054639d8ca4800b01548f080e32a0200140e681f90b6a585206ec73d16e9001602a89c5039a01bc002800d2bda478407195010e16101411a843d2bda01548f080e32a021c2c002800d00de0734202849106a603744cb83610e6e3a4a06ec005001a01548f080e32a020d4c10c81512bda1c2c4e2806f039a101424892f9046a045c2f380eb066a49ac998849d08c249f406e82f3218a04ccb6092432b3e05541608ee71ea23f047d68fbb00da13fc0c1907a85830b0435983db158d0b0677482c11fae3ebc7a98fd1030a0d1a0aacfe51df205520a8c05523c2038ca8081510b6a265a0a8c05523c2038ca808491000a01bc0e6800d2bda101438581510c12128439b836089431274af6805523c2038ca80870b27dd10f65f185b503f110161908da085e7073474981f882ab361403684ff02aa0bcc94e96511f6a3d547f387f71fa50bce3d195fd080905560aa82f30f1a205cb28911b22f640e43fb8fa2880b3ef47dd80ff18cd0d6e5508c5485e713a40aa42c180d201b47eb421988c2124424e800505820bcc02a91cf26624be4935800d06a6086408c91e101d657b419a80dd06b64034838906920de0f660d88d9c86b706b435a928d0f463bfc0dd4219839a3edc7ec8eed1f8606ac10c83db07c23fa493e8fde86a70154af6870b138a07340378353046a04bc6d542f3a66249ac0cf92f9239e3da47d28f771f0e000c0c082f31eae5a4c6c98f931f1e1c8438a42f39f3659b47d242c1800a003402a89c5039a01bc0fc85d90832557409995ed23c2038c6c09500853f2ee45a782f3170900466808bc71a1500168e781cd00aa01bc6d3800500223ff414f903b013a04ac6d0429fa39e01548f190732d2645f40d78d9322d20f647d381cd043249ac7a5421982fe011c9a18404802301540e681f904320b9443f81cd1aaa17f42f3860325f2037423084911b4e001400884ff00aa271403784230582027c6738dcd1eb23fec7ed8fb9094203fc407876306b63bbc14f915286b7011c0c194d685830b0402a80df23c10b0620c821905ca21fc0e68d550bfa4be406e84610922369c002801100aa2714037955d1b4a35542fe85e709fe01b42308ffb1fb63f546738099094203fc1608fb9253a4a840d987371fd5086602a81cd2bda10f46cc40ddab22108c6cd4011a39e01544e2806f233a3e7c7fc91e32d26364c836917922ba03f40d783d9037a1e843d387a50ec620cc06e810b00220a9c13f8a071e8d037683680fd04320d6c1a981af039a44ec162815923463554862812f18f608d48cb8091116613f406e4219839a492c10c913b05ca468c0acc50126310016af68005239e0564998907282b3073402a81591b3357a410d4159800a1274230806f0bce085c6d184ff02b21e3440b8d9908a2158483a8109251d056619a80051b4e12749988f7920ea04642b081589b470014248933120d9339e20c809d2aba04cc6c044e98ac23c7a002cfcf08c2473c248849d19ce0014af595010e160cd46d3805509d247826ccc4ff1b5113a613f8101243e31141c48f3b28763e4221ec70b1b4e127424880551d26366430493350e5619e437285bf0ab210f2002c0fd035a01a40e695fb24960864926903501c60afc17285e71b4613a48cf912122fe46b427f809707b61ab48419285253a09fc1418da9000a3d32274c0fd035a01a4274911522f2468c04b83db0a0249bcb024ce7835a369c24e8491239e07347d391a9233a04642b08ce72bf6492c10c911f227a0afc172809701f64a2c28391aa99cf473c2308491233a12748d485611b4e3e9c9d9878d102e)) (q (ReplayFast.packedGroup 6 0x18f633885858d1a1afa148c5310b0a18f40b38139052118f66cc8b3c8b0b30d439e8c1280d714743388257018201ac00e9515288912862508c9e87ff0ee46da438f8cf2030415d400f801e2b2a18dc06f28b24ac20eec2df03ba3bac977400f871e003c18d8d191922346c65d88cf1a3e0ffc25a8b870b0a21443f08b2318510c6e037838f001e10d418d840d119e1aa44e98d310c7a34bc9ae92d30ad219cc5f287152412349238ac83b10c63af40f38b8a8c7b233c31e86a9197e34c42068b8b0c3655bc43387e7164630b2354c38d15ad1a8608281a48c7b32541c68c9a863701bc38686a11a5a325c4ea85310636179c9ae92d324861ac42b48673098234e45f381fd096a09542c2911d22162144429863d0b42210c43d886d1a4e4464327880d07be541a18dc06f192e34b429889d51a6e1aa469c84b50b661c54919858510a621ec3278d2704aa1bec5f393f10ce64c7418d8d8f1bee31ba38ac67d06811aa669b8d2d0daa093435486fb1a4d1aa6346870104f20ee43338c970a621c5435483930b5a1fcc32e88552d4d1c5618b8c2e8dab4f3c6738822871f0e3c65c873d1a291ac603792430d221c1c33385bd102a40148ff8eeb097e533c913916d2d96009418289c50e524bfc36146af98f6170c35f46a991024fc43f784ad072609349e746a38c62185c5c746578c4a2e321c7c38f0be334d41c8c73d197d0e3e1c7800f138217c433285310722195c66289a7096a161442987db10f619cca8d8bcc8caf14c435184b50e7a16144ef88530fb621ec339951b17d50e46298840d072233246628cc30d6e352a1c8c6570d510d1e2d884b50a6210341a393a3112620ec1c8933a8d531d4c351c73d1a8d1a2625a94948be317c4332cd230e7a32ea2f8c00f0d1a270421a840d0be21c1c2de8815248647fc77589912d9517c64e0840d0be2332466186d5197917c62f886578e7a22ba2f8c40d0e7a350caea8865107a153438c45c380de4efcac7438f801e325c6488c95193e103429885c3193612d41c792288b873244298838f0e3220d49128c930daa3264b53881489431cf4641400f801e344a148c9572469003e6d98cc10522003c1c68daa87ff14cc68b438d896a1992007c00f1a8a1cfc66242919b465bac0078d3d052234cc6a284a10ea50a466cd806f001e10d469e840d0522003438a84b509821abc35886a3230e44bc0ae918a8523103414884b52ade5254354956685231cec6a3400f9a26003c65d8bd1001f0a44007838d15a610341ff8d331a5e2d3c432883d245e15a49d18d2487ff2b4c2068291001e0594298922f0ad225da1c6c7010dda16f46eb94c70dd5003e148800f0d2e16f43838dd7248a531c01b86eb097e1c9432e400f9b465bac148800f02ca34f41ff840d1a6635041c695d487ff0ffc2068165169e366c1c6c85d244a14c42c34291871a1b942028eeb0b861a5c14887f88b87344c6d5838d0a5a330420685c3198210146998d410d1216bc2f8462d806a59721c7cc910ada324a1c6c38d0e560e3c31685bd156247fc5f4462d959636ac1c78ad3081a18b441c8d328c5b2b4456986570c5a0bba32bc38d071e2b4c32b840d086a48bc819856902ce1c6441d8863169e164c59c4657881a325464e8c992d0e2d3a1c7c38d0e4e1cac1c787070b7a1a5c558873923fe5b2a1c7cda3071a5bac00784351a7a1034819838f1a6632740b3859316750e3e6cd840d2066195c0b3873b0b262cf21c6c38d071e22346894be98dda1c04375869727165af4919488d911a36aa5e8c73f1a4122364468db28be358442f8488d895a199466048399a8248bc2b487191076218caea861b194919962068531245e15a4914438f871a47fcb60838e87ff1cec6a1438fadd636946a48d411a760ffc36a8d2a871b0e341c78acb2a9a1994568954d15a61a246488d211a3a2f842d78d170a661bec614831703d62232344c40d0d122fa46a0922f0ad21c6441d88631eba2e4a344d22f0ad21c6441d8863169e2b52332c6ed0cda198c39885ad076a344c2f8c5f11a5a34646998d25107214bc2e145f1998236ac298840d0b8632746a08b3b186634ac18b86fb17a1170e6d38dbb0c2a36e439f831718250e3e1c68da32a9a10d46d0800f1a7a5bac3228531081a443c8199189095e195c1c7839122e61cdc33291950b5a170c166925f08b646142f886892ca1195e2068c9f19321b54649438d849a36246da838d0dda1c0491981db0d36194432b82750e621bac14b83b50626344c21a8db3198236746d48dab0a6210346de8c9d198e059c1ee90209b7b36ec30a8db89b771cfc6614db98b5e497c39f86fb19790e366d18d891b420e346dac7072bc90e3621a800f1a7a5bac298840d22e640cc6d2838c8d135374344438d993a35246a0838d0dea5bba6d2c73b0e7e33226c4c24d077236246d286ed0e024bbc3368ab11b52344e689873f197136a66d48db39a6636be39f8cbe9b5333046d48dab9a421cfc65d4da98a6236a439f8c9d1a8230cc69586fb0b5e0c5c5e84da99906304c661918f1979330669d873f198136966c48da905be09d42e287370cba1c946d24da99b4619b45588da1086a5bac0078d3d081a40cc0b38c9d1b4f1cfc6414d8985be3624392866d1b4b1cd4b3a4da39a2a1cec6894da19a66366e39d8d349a7b34f439d8d3a9b13) (q (ReplayFast.packedGroup 6 0x33746748cff199e33cc29783418b660d025bad21717c52d6e64d8671184e19f4abc488f801a1abe333868d0d5d222e20b8aa88ccb003433243318662222c19886170c62312a445c88b0c4a30ca445c73d16f91f4ea578b5a8d4733f43128b7c8caf1f4c35187d30cad21fea9f8b588ea3199c34586be8c130f4c2df433199061a44641895d06621bc429186c50c120b6446488888c13490c64145ff8de21fe45c54005800a12922dfc52701d110fe1e980e8879b1cb43604361879a03a2198cc830d220cc215cc31d05710d1e1a386f716f218c46744347868e18c46748cff199e1d44679434796f22dd45bd875117010cc6641895d27c219cc29186c50e5621fca0382af0e16003421f8217111e232471594850ad20d1c30484a50b7e222ca15873d157e28dc1b08ac115760cc4537434792ba320c9f0872b0a4621fc362843f042e2324a4285690cce0abc38585ff116a0d1a1b0cb530c6230721a3cc050e1a0e241b083cf0e7a2af45608abb158a2afc55c8aa70dee0d1a21fcc8312ba4f8433981f50e1a0e2429186c5001a10fc715822517a31cf452a495d8e7a257238ac31d12ea0ae638a90c0856b0ad45e882b8993b19c45f381052b01326e338922c933754842ac495d933625725f2c60d17c9325e39586c0992b1f1c2ae4c939296404a641c70d18f730bc638c6290e7a0042637c73d18450ade15b8ac696671cf459949cf939e4afa636c31d079e0d9c4a592e5075e00d4acf443f8e160b6416d843e98671cf467e4c2f8e761cf46804c2d863a0eccad883cf1813252c1b34beb842a44ca128c69d01d1093e127825097d329c437545318a625a3495f4be78ce24c4a5f2c51d0f812f86afd90568d331a64074434d80860d3216ec2dd28612f4602d81f8907347e41b341dd8d1a199c0ee400f801e28e441c4bcd8e022ef62f886730d1a3dc413c86d505be0c6a167d1b502ea59f41674b918ce61d225c7c533171d195e32b8d36971f560ca8d4b35938e03264bb80c883bb09e40ee86d4947315ec91749cf82ce5a2a47dc69f0e71236e42e88752cdd210e3fc8558906b059c8dd43e38306264a1c7d245034d0dde1da838e8697503422d4327864e0d7a11ac8351471003e1a5947d001d03262c986b8801f0d2c37683e31976346c4e783f9001e210c5c380c90ce214742c887db2b2e345c68e8be11a3216bc7ae861b10ba308491280a311b646ba064c3e307f2346c59a88cf1a3e34346148b8703d232ec68c84c1096a08d45f081f501520bb478b9091020a032211ac00f07f20f8c68d8d0d185232ec4e783b10ce61f6c68e8b8706ee07a411a861b2aa22174b6686d3244a31b4adb91ba8ccb19cc4d386c686970f8c33242358c3623eca5481e9069501be037823493f701bc4fd46b580de1ad23e3c06f0f8d1ece03787b2925f01bc497460d80de1832168c06f05a10f2603783c8848b01bc1224b8d80de4a3a0aec06f02b92e2e0378d8096ab01bca394b4f80de4b8259ec06f2d6d2cee03796d4964701bc8084ad780de586a56ac06f27292b4603791be959701bc79c4aa980de31c254fc06f2d6929c60378d5693b701bcb0749d580de55724e9c06f263d271603794f0938301bca6749a780de4c724c8c06f289d2606037946e92ef01bca2c495780de4d5248ec06f277d224e0379338911b01bc8f440e980de03a2440c06f236d00ee037803a8ff301bc8d9475384d61b52340c6730fb50f8e55b88390e021bb41fc800f07c619c428e8753063a0f3c13c9665110e4c1c34047539072255c380871f0ad22b3c41a852f0a8a20fc3f38a9f123a2a221f1c957001e0fe441c888102922b4c21a8acb106a1c0420683e3079e490c13c84c10ea6224c7ca852f0ff222342a343e3906a1c04376871f0ad2152441d87cb0b36168cacb8f7314e20f8c0548d850525255e00783f91072220451c48939a5e0e3469f488da48e23ea440c6ed15a651f4421483990722ada436c6670fb5210e2c983b3117e526c00d48398e7a2b6a41ac13915111fe69948b908fdf103456547539a1e34a41c68d248e2b252c1b047119af6510235cc06f2d91184e16f8278895b3ecc06481050d850b769ad86128523522c4c0400f80de0a44380800f07f219c416e8d191922273c68d8cbb25a634742568b3502ce30a418b8b8703d20ddc30d9551072a1ae468f44ad80de19c44e792d31a3a1bb412b8c2917c212b45c346b9877209e216ec2dd05221bb400783f90ce2164439883b70be301bc7b6851d0ce24c74361868d0d724e5216ec291001e0b741fc43c78fce0f1a16ecaa915a617c42b482dd15a117c603785990a3a1c047b686710dda1c7c2d5931528de56041e9827885bb01bc3388f6d25a61bb412b82dd14e22adc56a8a57095b2c8ca978f5c85bb01bc298851d0ce23db496986ed04ae304c5de8c310b5e2d540f382ed1eba186c16e8865014620f4a508606866307ac09c9235107620fc43187e706620ccc368871085230a4433244a184fa08dc16f8738852312841fc800f0e2a1aa44e08291095a17c2148c5910a3a19c414885690b5656040818c090ea6030a256c54d0a3a19c43f7873d182633142568bcc8fdf30d45f58d47095b07ac12a89db0802477450b80a3095a134ca4194568ea7009492e47278b7a45b238ac00f07f21284035854d05230a442f846a98a3a) (ReplayFast.packedGroup 6 0x2a72222c32b0d9a1c5a042c73b010a333a1e4c6ef076a0dce33b886081a32ec40688376815f338c1488cd4810b319c1a3808506e61cf437c871711362284435889d0fbe2a1c52a80af2816519a183d1c1157502be55e8ab7115e2b0c3678205089217e2042c3c918ce19bc1b9870d070e0d1c29187e9265645a496c81491f22547c04283072442146422281050bfa458c79d84cb1475021629191690cde4cac23086ef04fe021415282a70f660a6ca758f3b006e03cc05784c322c50dce386837318dd0f2663383c90e7a336267ed0472b661b0a66cc3470df2172c38b889d0fbe295454394c514dd33160a1814116a90216b15827f010a507c10e40858b9211848b596292146436c92b84991d4602148b44c6f86ea2952633c73d15820d1c37c85cb0e2e227442f8f0318ce2a1a634d4e7122a079c5dd4c6783d22952577c73d0e7631a2524ca4915dd22e607e9262915f2b0ca3a8a868f2b03b43ca4725805e1c9232bc657115d056607f81588dbb1b7445c47bb81da1eea5a7c0fd18dd239e2e08c668c0f1474303425984b22d3a2dcc5b91a350d461a888e6912f14dc44b4cbd8746579a65dc06724fd28b627e8a2c8f2b012c9ef44478092111a16bc2d70f2932e607d8e0e87f70fec75d4c9585ae087a637c4ff2b79312e3348d628beb1bec2fa4af78e7a1cec680844318d502ce1bb80b315ed303e39d8c6e97cb1cf460a4bdba2aa45742319168817f009405f80612c012b5e39d8ad695bb102c2048adc8a9f1bac983854f24292dfe7b68be495f315bc55e421984323362550c72b0dd62f8c55043478e760d1a579c3b303511a76383869c86230a9c1884347868e333a34ec69d0c152b5e6b88af893ff1cf468248b7884213ea387c6e90dc61e5c60745278852017c2af43c98dde22fa1a3c34707921c3c29386648e1f1c3c1a34725876200dc0108ad704c603a2387c673001a269c56a86c082431b7409046258c2e2bca1a3c3470e7a189228cc5190786108c32089ff255616e419d46a38d46185c3188b7e868f00345a78331001a1cf438787070fb61a449218bdb0e4a0d1c22088b72d8e1842619c0a91e292f6e64d869517ce147464e83068c771cf460f43c9879232ec1e4863b0c46312a1e4cbdb0e1a0f242024bdb879218224aec5b51a19009e0138f2d1d5611e475a490f9ada3a7c23a9158911f456c23a8ea08c9b041c9db43c98792257231ac4b504aa02a4793461d8e7a3072304c63b2c3916fe377855d8cea46f21e4c00d169d0cc6198870917b60f24334888f1036109c65c8b9287932f6c1988635079219dc3f443c986622f6c31a83c90c3a1c341988bdb0c6a157421387092706325437483890caa4b543a7455d884e58b42f085e50dca1cac1c485fb0ab90f26213800d0cde2d3c1e4962922a2117cb2786090b7d18d65ed870906621bbc386800d0c9a18d433b941f03e2454465c8a7100761fe437585d91866048c7844635921e18d265cc5b5001a45442ee95bf042a3322487c64d1a1e5174198866f17b61c349c18f8d1972243c1e7820c997319bc38486ef001a165c1c48cc501ce1952487c33117b619bc1db87488c9b2f6c198800d19fa2e4c3378d19121e1eac33289a70c99243e1988bdb19fa2e4c7f08d0f0e1a243c1e78cbc921f0cc45ed8cfd17263f843378d190dce1b9465c8d0f0dde1c340068c331296048c56a87490a521b1c4648105121d07de4a581f706cd06261da81889a4b1bdc37a873d19d5323e39e8c8e9a371074b814b338e762cca68bd383249207cc29d91ea9a27016c02f81a897b72f6c67fc73b199f1cf4563478b8b6a56ac1f695be8c6b1cf467f8635199d189652a8625158516fe0068b4f0e121bbcb268d0f1a363494aba85bf20ee1e2a5edc331001a1c243778d171a2617645ed83c908321bac69286090cca349e9c1853a9a4b1bbc38485d9001a0f243758d0f169e346c09792e49a3754041b34bdb9a2e344c031800d17b658940f98d0f12ee1992689c3310cde346439b8d129a3300342e1c6bf0b861b02689c00d06622d3caed8d0f0e1a32f25edc00d06622d3c687866f0e121bbc68985d900c6107453886eb17b6148468c4bdb8e1214ec01a8cbf17b5344e687888f0cde576c2dc8d129a2f1c34198800d169e343c7f0866f1a2e32f43048d198e6e1afa65ec3891979345e198800d2c5219bc7f08d0f111e03a429486c7020a509c8f2920725ca343c006870901d214a4198866f0d7e2d3c2dd8cbf0dce578a65dc73d197518de38488fb0e720b941b3461d8e7a187431b86251a050b460a0814305a130ce3848c329a27003429086c7258a0cea687c3d30d2a563a664c41f199132562da962d0bba433464a4d0d885a5c0a67fcccf0c762e0a30ec61d170517ee36f86e70dca1bbc2fd461d8c3a2dfa185c2d702260c2a5c9ccff0e1a393c5c986251a8133fe31d86350c462eca002c0050bc133f62da870b001a58b4219841f2ba217fa64ac6ef001a17743958c94999f2dcc31b8cc6999316d421985fe998b4544377800d0bba1b9436f8c94998711d42368e248c9b507c2f290230c993306a888d550cbd32fe10d8d552b1532f62dd821b007932ee8528b72997300342f285df08662d52641c6e719053296229902b0bc9320e7c685de98670e242f945218a4203a2613c7092b5e2854636452f99fa)))) (q (q (ReplayFast.packedGroup 6 0x122c68183170a6652aa1c9c61103fe343c1c9856911ba03221c9d02303fe1844386838f1b0a22f444e87ed1af217ec68786ef0cde38c42c9818920560e242a58031005e416c10d865513b2316418983b9124a24cc1c9454b883e10cc3848d0f0b26062437780c912ee260453885530a9617cc4a5819f25ae524a1c7cd850e1a0e3c2a68770871f184438481ff0dde1c3468785810192037c7f09575071d22f6692871687530c7460483a8891730642458c1283ff30ec0ff8cfe840f1c2418e83cf2b1e18dc6498c0483ff18440ff89350cde1bbc38694a70bf610cc4a38177076e0e24520809f005e026c1038145189222f2520cd0f01d2269c2949492928f343c38483cf18da0e2415c49358c221c240ff86ef2dfe0ab42db8433083e29c437587f90b4e09a468545fb871217ea1c7c389071d122e6118c150916307a3f4c5330e9517de2a48719128e29020ffcd8503fe101e592893483ff1c34622870d13fe3614811866f0c221cf437a87091a1e1c5c10c889d114220dc4358ac3080e3f84b1493e10b5a100433e85f70fd207fc63644078432101c55d4b258e760ada49acad70e762ccc39e8ce30d96308a203c5430a8a426409c8b25080e2c9a475ceeb0cb90bde22488eb05ee3972440c57911011ece3728cc52d550e3e3728934807b19bc7f08e99197e00f20a1c5970042050c1c74787862e48f22f0c31f0f0d0b462f086e505a25aaa2fdc5e10bf61eca5cdc4272c5915be5c3856f17351b2e09c86cb23ee1c5a6d0c53327e1367633b95f89b231cec6c88ad8857b1cbc15e4d0b8cd216dcb7f86ef294e0edc81882730ff2342a6cdc273073a04d401d4839907256726ccd5112c61362682992d69b0b408c1a347278cce1c9a41ac6670d164f82308d02301090bc63459005102a57ec8ff8610853f0bc414f41d78c5a075a3b8cff1113a20dc39e873b0ee11fa641b884f0a861fa466d8c87165220d46704929a4ae24a26a4d2230e6109ee6a4827a9b031c2460280e907a618da6bdc02f006614ea494c72f0e5a49ac4944d43960212d45714d0b9a861baa17bc8eb1ce6088c74642dd8b7a0b72178c2f71a160bdc1784d798b2654ea330cbdf0cc1236e46d8f029ae319cc39b831a9adf1074b584d6da3d650225efc69b01d10c4602d83108afb19cc2be44a1921e003a0edc1db09410bc61788bde9ac757ec441433b8af20cea440c8810b5525263348948970b1a349f0421d970a2ee20ecc21d2bf607644114d578d1a199c9e7865d0dbe184a5c2c73f17092ed640d8346953b109c40d4a13ab22206a1f0c6972dae58e413283d4840f070c08787d10565019610380651539081e1038bb507c230aa103ce391426081a6a9ca9f23c9184e0fe861307aa09e2331ceeb0cc52ffe331865d0d3653b22d3d03107de4e9a001cefb1ec6000a110c2210b4e2ffa6a5c8810d7107f68e281fd0e710eee1dd8ac89a9309d49088d6e9a8b12fc3314ce78cbe339c33043bb956a0eec5524203a60e080a6a1c733097e1972695c2450cbd1316262856d0ae234aa647c73b191d34fe04286670c5e34fa6a0c66b237934fe9f0800e9a7b59c47144bb59c92418423d8bb49a77163ca52899b26d934e66a38d15096a34d2569c06100b234ca3f7cacd0fde2b4a69bc5290d8d2f1e0e185aa80cb30ac0328bc69a67145c698c66b23b934be30a8b089a5b0acc15e866d1ec934a67f984631ff111a623490ac9a37454439590969a0341cc237906c827f046409f8f34942711ec237912c941328245098f9499bb00dc21d4be18d1620545f090048e4f1a2c3934c9d8b42009a648cc9122d531be6378d008673337473640658672019464e8d1a9a43115c0134ccb868e332a68dd10d1c65346622e80269a0f4d6c01345ed9a0e17ac2f6915e9a0f434c2f490dc9a0b091435f4d01a2b6389c7504cdda1a611bc86b4cd99cc642d423790ae999f018421d4ccd8c0a1172654c0ed01ea3c12142d0791e3a0a1485f4bc7978e32a25fcd20917f1332e7278d48852b0a54aff4cc79cba39842318e5a995339dc73884631ce52f1e5e3847b08de438a5e3cbc721d9081e74584631d19009e0138206993b11ec2348ff4992357cc7514c6f98de3a7c2358e9a98df11cc6fa490f921e3a8c8b4846f22b91a7e16d869e98cf457c86e85ed22dd30e62059649232130ae4878bda91d34fb4a4248dd91d215bc46e406fa3261da421685950cea425cb00805b00de5bf4061810724ba4832614ccdd0ada33a237ac6f50dee33aa5ffc2e50e712b1e2d9874a8d9f1654378876c8a8f1b3c2a34ab78ada0a424a8c09f01360aea457c673013e2ffa3b8cce3198e33543b88cf8911b10246bc47e999961c64666457d8afa269cb6780e88f671cbc396945e8e271c4c2b8856f18711c4e615856d18511466648856f195113166a9856f1a4108664a88218870732744464085810a1b3219dc58f01ae490421085170a6e16ac9ac833a810b146439e8383098a02121c1c73d070602142b48af9156e109ca5286e50e76576c56343838e7a2b041c1871301090e0e1c18a6f068e341c54343838f6602141a3870d0b960e0c3f4873d02922a1c55d91c11f211fa639e8347150e1cec563867315f22adc3f48a552d9a2b023d9c73d0e1a021468287ab2ded021604286cd8e7a2b122fcc05f1b19021604285198e7a) (ReplayFast.packedGroup 6 0x532a154c679055202a22f0c10d09f5050e05d81428ab30df45ac454f879e25d21e6c09f14150e5e4458b22869b49045a580d684130d3428e820886371b84372831a869b021431e8209869a15641a68569079a02143358011072e08242a745838b3202f48c045598a2e36422a7cd9106990f3656b834c872f0d342b487c0869b00441a68397141e095a1cbc011010a0d34068866b0b92168c06083b50b3244a437885790ac60e5a104c42101ae0654104434d869a1c341c3854f22d50d362d1870d070e0c24008817d0b9207d42a783cd1252058c893905921463a8c1a68fe28a9f1c342e48c70879b1c341c380850cd600442cc83cc869b08e41a6454ba4c63f8a1cbc59909f60e5ca1545318a2e1f0221fc66b23ca19749ec80b713f5099625e803a81a303041da866b0b3203441bb8bb1295a0694132826923ae049418795392b1213ea1e6cde70e6109ce47094cb04e600ea1dfc03926150c6e3098822855f0abc0074011802233fa14dc51d0cd61a2c80286c3003a0a5c14d401180220c063548084855f1a3415741798a2e1644210857912da0bcc2d59399249e13ca008c5c90e7a05e41a386310c5e18a400842818cce2e120bcc5cb060202a40bc870d070207d439d808507c240d414082e195de2e0c8288d02850302140fa83e10cda07843468d8b05c207e402f80631e120c6c18a83a719be0a04675431b98ba0a0462f4179810a02a43868c0712ca1cec61181f5207a0e045a9886d0ea6307c81a8ae702f23dba180cb1906022c6405481e1163a0c541d38b2f010a0f840fa430186de28ca069c83d01a502a639e80a885c31b9447540a9807a02a456042cf97be10fcac740a9987602a4103c73d15710376384893e815f1a347b8831a815302a4057820701ba1c241e7958f0de20c7416782e1077e1bacb3e901285c30f3c384831d0a7246d4170820c859f0374384858f079e563c18e803d059e53fc170d0c105c231b2103c0dd079e1c2413c8cfe815f02a406e83cf0e12081c39e958f0cfa02bc92182790662086437a83cd0602337c6708a1f19b50c0609c8ab7060233b21e6cb29156e2caa057c73b0e7a0cc4abd8ad7015d081e05480dd079e0cc439e873b182e308c9218c190dea2ada054c73d079a081c05480dd158a16c4198803d0b1e2a9c18b955103d214c4ab7885d10ce218c3f388a1257e04dc2a586f71579152e3a587170a5a54ca298c4010812003c179896d026e14b495f87dd0e961bdc5bc43cd8e7a081c05480dd06620f3418b85312aa207a4585854b2ade219c3f3929516ed152e2068b768a633384598840d027214c467b43cd991a2c7c64385b1081a04e41148b66840f1cf40548a970b6203744b28b19181a081c5dd873b1846343c4d386731832306c07485830cfa363a103cc0d1832306c5738b8e81531cf432280dd079a02a439d83ab0a9e07a41038317257a0e9c3ee87eb0a9608f468142078c8a0eac2a58c8e8153037405486f10e12077467f40a981ba0cc41e687090e7602a40f48207062e0f141d3840d111a337c41a86fe840f321c206820681532c645dd8c2303ce02a4333868d03ba12b46ca43cd8c8a03741e6873b0756152c5c1454f9846152e346831b9a1e0c6a1e6c0dd079a1c2439d8b830de207721e6cb7701ba0cc401e840d040e2d4c48a83c4840f30345e48207163d03762e5873d079a037462d89ab010a30540f48315074e334439d886d19a90f3639e83cc87c3159c1f043cd81ba18c438683cd03d20e0485143cd8a961be406e8631010a1c341c089650e76308c333868d18322adc60b874910da307c0ec83cd040a41e40f3854f1775152e06e86310e1a0e0460381e9214503762e580dd0a9618a4317803d0e7a0214008c70d0d46004441a8b728a971cf43868381010a00f45b086f90e762e0c333868d16f22adc5bb87490a960f342a7c2970da9152e5858915168612b461942df8cce0b7c695451995ba1fba245c559133659a42ab441b8b8217821fdc6e507f50c6e339831a873b0e7465e439f80b2106a1c9c3e914590e3e3848c2c86cf0e7c6c9431f863e24ba1b1cc9506cd0b462d98a2a8573199c7b887da850315b4365407b897e01ea109c1e91781081e09c913883bf1cec524403d807a16d486481de83fb14642b68c6083bf00f40ef8b9b0c221c2cb1585b50e1a408c1c481fd0e1a1cec39e8c6b2df610146478b830f0e308a0fec31d079e0ae4b6241df8e1a311401e95f90e5a408c308870b2c56361438683090712428c893956103fa442414089611b0a00f4b15962d0802077a0ffc3b32ac1077e7f8889d106e1cec39e86ff241233ba0eac3b32b5d01d639f86b6807b30ec0ff86110e1a164c3848075007a109c2bc874f12da0d941c486e903aa0d8c10d80311a9500f601e8ad7204600f43088d850dde3fc444d82070e76250439e957b191e08646118ac71a0500f603a86110e1a19bc29186bf0e6e0e2401e407583fe1844811838f0726122c2b488dd05a2164c38481890dde081c0fe8433083e2aa453880350b76077c2a78d81248a084c0e080750d71122e30881ff20460e3c1c9859303121bbc10387091b0a3fc444e87ed0916152c47d83b90e76250439e8c8f18d6453c611454b81ca0b42245c3931b0a3fc44508819113a408c3778611040e100439d89410e7a55ec64796fb19f2)) (q (ReplayFast.packedGroup 6 0x5f40ba422786ca3f2a0d3c1a7043b168486c41a781d6044c08681071e3a044482281a721a239b401f847f203608743ab8763218e038c113901503021e543dd80ab061a435485f827f1efe517402f865b0ca617746c642278eae1d8c3aa8113218e0b1c0868e6d00ce041c78e80930222411407582271972216c86781ad1f9647e40bd817d0f760e8c85f422781c6037c283850521a6435454f91fe843b1d5c3b190c720f2100c99e81ed9efe05f40c081c7acfa40520d3d4e121a6141c08990c7058e043473681071e3a00fc04980eb034e1f5c65d41a7822241140d581ad01c340544a58fca816302c495e407f84963d7203cc1a7049a01fa021c5bf00861af448496b10802432436f86e50cee57e48118ca5283e1bbc397937d01c201e410e8881038e1c7448785810a9a332c8b541c7867e4b0c524867f0712487c2b481c70c42077c64a8d5521763b1411c914083bf0a2434f80a4838f0cfc9618a4914b608d42fb883b10d61cfc2fa8b78826b0d5435a93c90269038686486df01c24bc41c440e1a1921b7c28e86772bf216b438e81de8087010c2df872f0a3a01e686486df0dce5ac433b90230dde1b1caf7966509ed010e02183b10b7d010e3778677219257e4b5882fb0d7a24240a484010dbe1b948118ca5043a0cd44408329243e15a4021855d15b201e43138b9f16e22c440708b5c80f335746598c4f01c22cfa021c6772bf2408ca0f85c91efa38a41138f7d1c52010c13f8f9f127e3e0c0e381ed0f5249d403c93231f5608dc7c242278472089c7c482d71f0515762ae86390c421a1468e8c9901c230c22aec55d161a2c8c5ce861f170d2c36586861f161d2c8e070873f16a515765b4861f16d90ca644086bd12120524b5890c90b5a19dcafc90230dde0e247c885810a9a0ca42ae421daaca0dfc04282250e3a08720efc6bd12120524b5890230b02153419481df1f510ca6200827f068e2c145a484050c3e32dc6b08c551ad20ca40704b1f938227ec39c46bd8b3206222c1d03d07961af42c187108a8f20f42a34b1d81ea49b258bd20324252b3611a8acc914f014441291d3114e145c17c450b8dca1b9c09a44478aa63142161c2c3050e024c03684ff255e142c2234b0b96162c5c6948ffc962f119c2368fee96173fe47fa84791fd912ae2bf851709552bae04b93c691cf239c575847508da3932575d069090e392a573c01f006610da287c6a50a1d2b4e6b7803c959710b440d495da46e4afa496c255213e4afa0b6c2ed02d916e644e81e112590ea618e8d990751104e38585b50b722574b8184312b7e4cbc209416d83ca05b2563c3cf0e7113a666c83fbad7e12142358e5c86e32a0c5278371150d0a865a880e881af007c27440738af2163c37884212482145c3e0833b01ae4d3469986e915a651340cb83b702064bec15087f907f601cc5754ab9871230aa509c1f103de00ea48ac37f0e0a0e22473cd011ca12316440960a86c71b7c37383632295222e07a80828f9b284c3379212843f132467283e928ed0486172821f218a0d0c09045ff80da026428192a0834b06a40d281252ba50bc62fd8915183a07945eb42498b9209241a3868b05e109263d585ff0e1a092404288810b9207d4347c389214517fe39e85fa897b026c05084f68493092437886671c6109263478249102a12f42de868b118a222c47383b5028617fa347c83517c1172e2e5820885e30cc469f424984921c2c1784245839e164c34783b32a763634012806300b6344c30381c1048a16943e64245813e199ca4d84bf048a5192347c1cf04ea53bc7e3868f0cce1b0255bc67523190c9e1938456955315e406b48b78a2e22da537c1f51e292936540825515690ac602d88a729220ac48e94a4181c60f520d1c4f3289a4d140d180c2946713f4264926889a3118c26843a18742531a516c04500fa5b8c07a904a943f18b48f542dd8d2e0b7235dc6bb1679283e0108cdc85df506425f423185de18e411886331ae90bbe11882ef1765282e370900893e70b64919499b8e7e29ba4baca5512c31cfc53349479c7e40a42379024926f3ccc704846f1e6d0c86190921a921310b4b5841df83be24da3c3d6dd150116ee3708786883700d401081fa86f316ec2b5896c84cf099c20d435b86f2444a15bc2b706b522ce001890908c622cc80688b31dfe3da249fce9d1aaa48ca2ddc6770b7607bc2f1456b8dca45c43fc4329889210049be856b065242ba2acc6ed04ad0de688383790ab122061b494a318891f4e33782d686fb163c440437b8fa60df41bd8c1c926b1c2c831962b0f16018c99741cd839a330206ac0d50435148629096a481ab18b406a441d883a10c45384933959613da497c51d0b8d24961d895b091bb199c68248978fd619f4826939c911b2fd409c8b1691171c2c41a86128427222c1098b4c9117079c0f58b5c90ff21fca9f81e7177d21b652c840d14b518f631e8a4d03d229aa431d563112d2066a0c84c28fdf15e406b8ad306991e1e37286e92d851d2e205874a8ad715acb1d4771886a009a3a5c4490df6487227cd35b272613e237cd0a7215211bc663454f8e12153a35cd5a10aad1a8e18e83cf28c10776384893f03b918f60f5966a8c631c241e787148adf14a433889f28adb15bc2b68571171118a622490b08c2720549ad87268bf7172463445f38d32) (q (ReplayFast.packedGroup 6 0x49c02490d1020239b4516875b0f4a06ec02490d105ae044413a81011cda28b43af88330eb61e9407b9045024e435c07580571e3a04148638159037a084486e405784ea015c82280f70302481480a410180ae09d482280f702023c740968181030a40547bf879100a6360a096c04921a2044486b810106963c7202bc04921a203dc13a9045024e0b5c08890d701d605f402b817d0092434407b8275208a049c16b811101d639b43ac8a2c80af042c08090c71e3a133c50e87670ed61e9441984bb21ba1cdc99690ce809303dc13a9045024e0b5c08890d701d604b4736810b0202015c8638f1d0126012486c944b093a434c03684ff03a207b417d8f7f033e011c16280ab0ec211d442d90cf058e08da17dc49d2ae107b613a9045025a39b402b81011e3a012486c81d1093a512c08580f70dce1b8c16b81ed21b6183c2fa8b3883db431c8229311219d07460be8181030a40547bf855321ed01260968e6d02023c7413a9045080604b473681011e3a03dc13a9045024e044486b95fd0f4e20cc0e8804907da0fbc86990d509962d3a0e8c11121ae09d482280f7024e57f43d08763025a39b40808f1d0216431c075909b015a074426583ef21a9049e0d781ad219e0d447e5404982023c7407b86e30dd2037c6ea8049008e41e47bf81270ff904b613a904500ee04b47e581ad03da1d6c3af87a51066412417d90d50806564c78e42fb8222435c27e82fa825b03dc09692e484eb0ca486880df01c6271486389911e3a0424736811121ae16b41d241d181ee038c06f827f050e0a0c83c90bf03a2018c4ed8274874b0b5c43987570ec600fc07b86e30dd203ac07180df1baa28447ee80ad04fe0a0c162907902fa42fc80a81d100c64e4413a818313b6107c4f88f7e8653037c07189c5218e264478e81091cda03dc37186e905ae044486b80eb1baa133c194901513fa28440c1827f050e3dfc83c812700be1f1c9c883e50b925762194c0e313223c7408890d7099e037c4e290c7021239b416b8a11058b03dc37386e30dd2038c6ea827f05060e9485f41ed9cda0b5c439888b1e3a041449041038b46411207bc2c51cda07b478e8103208a044486b8105218e0b5c86d89210d6603dc3ae875f0fb220cc4f28159219e08de39b90dc84230f6c11b41ed8906037c07181ed208a271486382c51cda084486c82d70222435c4398a110ebe09fc1438283106641e485f92ed28ba437432c832909fa4352241c11121ae131c26584cf21aa564486841ed858a39b401f82d70222435c80d87570ec607b486885ad0a1d07b61628e6d007e0b5c80d87570ec6044486b84cf143a237c0f642c58202042478e9045058a100e0be81850302071c7bf42c582023c7408890d7058a43441a5c4cf0216431c16b80eb143a1dac419834b0a290b1616290d307da124422b42c582023c7410890d90222435c16290d10b5a044486b84ff021241140808f1d0422436416b8b4f105e20b494e876311be3dfc2018009089612062b082268807040478e81090a1e4112162c109208a040478e82d70222435c07584cf00962d3c417882d253a201c3b19541178a53540568fcb0a7a3dfc0be81468423044486b80eb0422434c03684ff09023c74201810b218e120c86884cf058a433c86d86b309a220bc94e83df0beb1cdc2f642c58212411408590c701260b5c08890d701d60b140d7834b2605120e92b8403890208448698f1d1cda044486b84ff05ae03ac201882f0906434428685ad898e132c2aed59121a9143e07588df03da02b2241c4ff099e1432240c2d70202041473690c7090203dc86d44818222435c10890d309fe0b5c075875f1066144c08290c702220d2c86b447587b6269465c421185ae044486b944b21a2436c23a8f1d020204147368921218e50cc359875d042221c486a95cf0bce190c441834688eb375486d944b21a20b5c08890d701d6133c23a90c7021639b4241850f21ba1204399964c8a1f14042874481a1a2044486b84cf01460b5c0758dd5281a120427bd01f21a9120e201882e89033bac698939888eb044486b80a31baa436c16b82eb0d6611d424b85a3022911d622e835f15b21804362432985ae044486b80eb21b60ca435994d088070b5c95a887286971acc86d43298fae21ba17dc2d70222435c075850d09963c7408290c71bba436a16bc11121ae0b5c86c848321b50b5e08890d705ae436c23c944b21a10b5e230811121ae0ce48698463037340ac86841118226041c08690c71e3a39b408887d7129904460868e6d022208d4a7081b8846b39b4869820188ea436a0dcd0d10902436a0d3c48921b504460d390dd022241140dc81af046d06e63ad87a50eae1d8c3aa878f021a39b40889045020e3c7408990c701d6038c1008f7f030a100c50381b90f7641e413f83db217e53b40e790cf071652c49a9901484031684086823504020b5c8e684a685af044c086892114ad0a260ba9014849728447ee827f050641e43db90be846b1d5c3b1810d1cda041c78e8113218e435412590d3046a123449090d1099a50b4aeb8fdd04fe0a0c2e490790bf242fa11ad0d50496434c0d390dd1baa08d401b812702520d2a125c755034e43740868e6d00ce041c78e80930222411408990c70a0632e411bc737219d08d63ad87a5021a39b40889045020e3c743e29049202a) (ReplayFast.packedGroup 6 0x51e091858f0106013c2ab812925c9048e01681471e3a05347e58123166d05360c08049009e436404190d108ca11042b08acf0a2e596a0a3c181009e436404190d108ca053486b8517028e3f2c2b08ace8303012401682ff1e3a053486b804f21b2051c7e585610b4a41140e382e30f89051e0a690d7009e436404190d1005a051c73685a523f24114201818a829b013c86c808321a21194016804909fe12ec079803f0a1a39b44178885253a55047e54083810606048698207029a136c86a42078302434c02790d908d611cc0cb90d68303020c2aa802d03022e5a0a6c04907b6140c0168049010613b478e88730ebe20cc10e859d21ad020e10390d70106434c02790d9239e39b4239804f040e435c8e78e6d005a204478e808321a6018486c88730eaa1d6c3c18849044e14f40a68123024a3f2c80a856102ad089e02790d92ca6089a103c08321a6013c86c802d009211ac103882f256a08ac86a82371e3a21cc1ed423789be0bfa103c08321a6081c11b804f21b211ac27f850900a639b407c850d098e12a490a4237805a27c210ec0f9043a1574286422b809e4364235929d090253a2103c53d21a6013c86c846b09fe120456785730e46109c42390db101a0d2c228408380c2012411b808329c2435a041c0831e3a06040de84c70996141a0dec04f21b21214439875f10661d6c3d287570ec603b4016850d0a0213f486e90d502ea02841259015218e1f140de90448107013c86c802d1022435c1038e6d01f2121410e882f256a59fc041907925562482103c02d1022013c24892910b5506061f6802d0092048c0928fcb202a01a404a81b103023c7417f881121ae081c22b421d805a204486b804905fe013c86c80f9090a01da103c4df21aa13f423084911cda436c07c8077105e20ac95a885b01060afc26889ac8303048c7e58125202a06c404a8069005e0fb40248dd508ae1184248848d1cda435c07688730eaa503c07490dd057e4f12027c181040e013c10e90d100c2154c1f69369242a164433a84f8843b0874027818100924b44736803f09fa0d42103c207043b168486b4207809200b417f85912b52060428482070af2154c3b94207805a05220cacdd525f5060602492d11cda434c02785a121ae0ce427f80f9007e43442a98181098e1434004882e8323166c97d4181807e434407c802d0092512490a8f1d07de21cc86a875f09963e5a027c02d0af2052201fc02d09765b8c97b9268805b05f40168f1d00b206540c79045202a06ac01f90d1009e435c07e81bb0f464ad4b7181811cd9013e01f90d1005a3c740ca9045031e40540d5817d009e39b407a8206809f00b478e80590092500401f90d1005a3c740ca9045031e40540d5819d00b205f40248dd5018e013c41291d2809f09fc6ea90c701f606ec3d187ad0562474c83c82a3009e42fc86d822b03924e2201fc02d1e3a0654822818f202a06ac0ce805902fa012401f84e7093e06440cbd1cf1cd906468698dd501ea06ec3d192b5032241e4b3f8f4908e6431c86c88250ac506462738dd5056100fe0168f1d032a164c01f8e6d05f616aa01fc02d1e3a0654822818f202a06ac0be90d701fa06ec3d192b5033a01246ea803f2cfe41e4980886080ef131c26f84f6807f01dc0168f1d032a0f5a016c17d005a43440cb8e6d07aa411401f90d707ae145201fc03f202a06441ea9045032e39b401690d100c2087404e80ed02fa0124225849f21a611cc43987570eb61d8c3d281bb035e433c4e0891d217e1eec863449f8b2612343d7953b0a55112e6ea84e523a500fe1ea9045032e39b401f80ed005a43440be87c50f461e8495a876310e602b423084c70296069c86c43d78b2616aca25833887ab065c01690d102fa169416bce6d21ae0b5c86d43c183621e0c3c7885b26be534c15f83c1066a0e2c1ea90ce85af00fc24385ad0449065e16b8197005a434417d8593036e16aa0cbc02d0097473c868402d805a03b407782d71cd900b60be8049009643641b28fcb032e127c016935721ae434c23084ff00ad065e0be8e6d13fa435c2d49045032e0f5a103c1bb032f128c3d1418ba02a11fc4fe887321ae1d6c3d287c50651012e113856903161584869804b0802028c0be8dd5040e131c05687670f4a0f5c82281970b4a35048fe84f2840f17d48ed820715c5062e025817d0316204c3b3844b015a434c26385f5899a141e8ff90d4831705f48f687a502ae0f5c80a818b2089112e1f384650096550422594e921ae036428390d50b4a437482283d721361e8413f8763005202b486384c70506374c85f422590e603b49ee40819cda02044398921044a4aac78e455d89963c7228ac0fd007e21cc3ab8763015a5364263855c8a1f39b4029c0530301134696282248013436c2208e6d253a4ad4439807d01063c740048921044a22542f682db258912ee02484c7099e0bfc78e44a3a56a4ba486d448389e64d143d8447595be2b8c30b8ae087b74b4473643a58c2e34ba1a8d35b21a90d2e3128afa8653169482242d7a5924112163c149028a04a42ab42c58386411213ac5a321b108de6cf8e6c8423121c86d41ed81e6267405641d1a3f240520dec50115a243720c0c04923c104b626784a2822301249ea92e48203012404640f7ad4202b202bc4cf2d422872024c0f705ae04440758275208a))))) (q (q (q (ReplayFast.packedGroup 6 0x284024808101d9044632c91c481db13fc03680fd24d9030e00984e309c237546af8049014203a40ba81770042030c1e887248027004c8ff90d28027004c6ea80ed1cda36c48a983b50b362f7426040ed8032435c27f806d01c24114050802d1efe012407482bf01da405425f84c1006e00941fe8bdf248a510406340ed812a06ac0bf8b1c81c3168c00940c588ce436a00cc5a1002703140098f1d01c203040168f7f21b2137c8688541009a136486b8477098e006480a811b01da41e408893870f02202c86d85cd082904460168f7f009205fc16240ed818a004c78e80e109c20652070c02d1efe004c78e80c509be434426c90d721ea138c2638019202a046c0248dd501da030c0be80e1262a4112076c02d1efe43642a0804d08ee014402d8e6d20f25b8c3ab880524c2105482081eb168903160098f1d00920314a5b80c6818b52dc07690d100263c7402480c502fa0384822819b02221302070c02d1efe436400c901502364e1c3be80e082230ed46ea8bdc81db004c78e80491baa542426d95ad2892028e1da8bdc8033004c78e80a1009203a400c817d02ea05dc01a8021006e04c406280c324ba518427182630762255c16c896b0569006605190d721b2004c78e959321a211dc0168f7f0a82013402480a101d203b47e58119270e1de43c087bf101a202caa090d323fe47f4263840f003204440bb818d11724112088c645057e0e2c1388261217d03b60508049025605ec0af836106b9028e0098f1d0092375426c84bf041653040128193018e19b48e94013a1b200b47bf80a3008e004c82280ef030a023c0769015239a43442a08e1f24c63f2a076c013208a00b47bf8185011e03843be818081c31e8c0a34013a1b200b47bf80e11cda03b4009901503060c34088808e802716940708e6d21b204b4869847301da435c047817d002504b607080491cda0284016812d202a1694047817d236a05d40988134825b00b47bf818305fa071a080c4950201038607080f701464d6c8ff8d3323f903de0248dca81c3436486980f721a2473486b846b01c103de86990d9025a04ec7e5846501ee436a09dc04927560222096c4610b4a038207bd0d307ce00b47bf854100da011c04980490232158407b959b089e03642f68f35027e4e5c4fd87850f1a0c6485f8805109607240aa83a70ae903de2a0833681c3434c86c802d1efe435c04780f302fa060c80a8013a3f23f2c2b084ff009237545c681750b3e05dc15f8037002612fc92e81b5269a0e6c86740ad87ea49748ff80a10092117c2de80e90be627049754017811e065c006808f005a3dfc023822510e6264c26387550eae09fc4069261015a431c00b90151d6614f443c957d02ba176c024812d052a0b545c6865c802f431c031802d1efe038407b90dd025a1ebc869817107ca005c2b2825c825b4374a4e8db721aa04b4869848d07da4e9422c412d87d605c207bc04905b61ad2070d0c705aa224a056c27f00c60a0c96d90be811f023c16b80e0811f03840248dcb01c2023c05684c72b2102b686b90d309fe04b486c808f015a03cc0168f7f008e03da056c46b05fa434a047c12d21b2038486b802d1efe011c02490d5099604ec73680ad08c2023a056c02d1efe011c86b90d5099603cc056876b1066407a09dc485044904b686b802d1efe011c0968e6d027643542658211044904ee0968e6d01c206ec19c810321ae1454070412da4ae038686b802d1efe011c8688a1d0eca1df4096846321a6038409e853d007d04b686b90d1143a1d943be802d1efe011c096853d0a7e038409d81bd007e434a0deca1d0eca201c94e8761099e024c03681bd07ce22641ef84110e821bec0f1861506324ab2070c02d1efe046408d80e0825b28743b2877d01e6011c09680170279071e0168f7f008e413c11241bd89fe133c23181ec8377123c9ad418b8092023a0c0c02d1efe05fc08d90d9270e04420a3c049171a00b47bf879326a6051c86389d305b2174a0a3c1ab01f606ea091c2db05ce431c03890ce82234734868407181f64cb201fc049007e372c01f83ed08ae435c73680f9005a3dfc020804908c2123c03e90db23b61d7c0068833009e14049c280e921ba1a64349834705b6436c86389210d662ee2027c00d0092144c6ee86a5218e01c486e403f807e168c0274083892e0232027c03f21a2435c82280831cda014c02790d48107125c9ad808302223f2a041d0d121ae435426484fd013203f40168f7f009201a40d687451e3a026c3fb817d24da020615f80e880a75b8c97b8a32809f573c44191fc807f434486c802d1efe150402488e521b6476c578834710362374b4b8ae8805b048c869808321a200b40248147006e049480a804f00a639b4022803f21ae02043ad87a508ae145c2d282ff208a1f1478e403f80a639b40a3812321a6020c8688dd5007e1404a0790dc809f020c868804f21b2053623e90da828f020c868804f21b201240a3846108fe4d5c7364147828e40540a6850f208a020c868802d02521d6c3d287c527f23c720a6c08321a2013c01680491baa16942cf90d709764b2473681bd007e3c7428095a905fe437497d89fb12be1ae41cf41478106013c01691b5294a0522094c0452035048e04190d1009e43640168465024614f42c785570252051c7e585612ca6211c3c181570511) (ReplayFast.packedGroup 6 0x2642005c1b10a1200b47bf801321aa434c281806d0012411404c8f350ac243648ef8e6d0672010403e83c10ea9002600990d50016140c27e90d321ae0024a7090d08013002400990d5001613f486b850521ba005486c802d1efe005c736804120361d6c3d28757100a1d543df80d9009215041f4840f098e13342588f1d013627ec074815d217e048c863817d29764edc83c40178012004c86a800b0a06434c27e90d7002a43640168f7f092a473c8688541002e117422b8721006e156c86d8d230662057a00bc02d1efe43642a0801321aa3f2c08c82f900a23c7200ad0d9034e39b48e7814d21a1002e00490d90016069c7368015011e00fc78e40158012436400581a71cda012c00490d9029a002e00a90dd002e433c0d7801321aa02640168f7f0092002c736804101ea0064033400b802a437400b90cf0092011c0058029003327ec165400b8012436400990d5005a3dfc034800b00da3f2c869807121ae023c78e801921a21504264805280e301b486990d9005a3dfca70849508ae43442ad85411399011e6ea80fd01de03ec86b8f1d114e431a014c01521ba005c86781af0026435404c80490ede216c3b1879f00523c7404d80e905b6033c8634029835e00b47bf8185011e281c038827f0052431a00ac017219e06bc00990d5013200b47bf82d3002a434403b8f1d008e03bc04780ab032e019e033808081570054868800921b211840558e6d08e64e4c86940ab88c200540dc4077802a434400490d900ee02ac01f8e6c81570174024848508e6435c8698d111022139c1da849e80ef005c86782d3035e004c86a8099005a3dfc03b8e6d00ce010407a8081a4a2406a03bc01521a2005c86782d30092375400c90d300da01dc86b8d111022126c1da815b23a501de0d7801321aa026402480fd2d1e49b4419817d00ee512200cc49105f1005600b90cf05a606bc00490d90026435404c802d1efe10042a080191cda0054034800b00da3f2c86980511e3a00fc02984c7099236c486b8997092a2732029c01321aa0fa40168f7f009a103c404877f027a05f40bf81d080a3133480540158026435404c800921b2005c86781af05a60064736802d1efe005401f8f1d01de1334b76876e802b004c86a80990012436400b90cf035e0b4c00c8e6d005a3dfc2a08401002a03f407780fb21ae3c748638051104a436c0298803101a1ed4869849523b2167483c85e50abe245a029c01321aa0fa40168f7f0a8201340aa840f0b9a131c1889078802b004c86a8099035e0b4c00c8e6d07d200b47bf8541009a4a843b794510efa201c954879f081e131c2668f1d00a236c48a9817d04fe01c49c390c7002a53d479590be8033019c23f80f524a204a200bc00921b2004c86a802d1efe01244e090bf002e4344026854107d20064736806708fe03d40948757256a201420784cd1e3a026c4ab90dd15d606ac0d690151f9605ec095836102bd00660168f7f0012436400b90d10a82004c86a8049003243746df89571e3a0274266900b0236405200cc02d1efe005c868804d009200644e090bf001206dc00990d5059a014c48e809d013640540cf8c491e3a22c4266929280a7431c85f82cd00264354323867d005a3dfc86c90d10a82436c23e86a700a6434c24a8ad9192e157ca9b8d1e80a71ed42f495ba802f00640cb800921b2069c07a802d1efe010402480191382406c3ab876300a63c740c280ab050a005c86d40538eae49843aa87bf256a03d40168f7f0082019c02489c1217e0ee400990d501363444408895701d2247413f817d21ba555c15f90c71e562bac12f94bb002a06ac9c640198012436400990d5005a3dfc02490d7011e03f478e809b12ae437400c8e6d0082014c242901b13a243443aa875f0d5a01743df8833218e01dc06394f5062209fc85f907903923caa00cc00921b2435c024808f1e3a026c4ab90dd007e03f400c90d3002643541f590db0d4a52e494e882f06050066024809b12ae437400990d5003203a44e082bf05b242fc86381590d5a20c41c9885921a21a0c1f68491276900fe23082f88033004c0248dbf1382555a004c0090032434c01f80c521a100fe004801921a6495c1008e6c801316840168f7f015a39b402080f500fa1d5400c90d3011e3c740048fcb035a0202004c03f011e3c7402e809b00122b3c00c90d30026435428183eb005a3dfc0568e6d008203d403e8755101a113437d806d0ad202640248dd5010206ac09381af202a433c09594b512ae0d6486e93070bde00ec0e28741023a047c42285348103026c00990d50a0601b404c80490102216a056c03f0012062a047c02d1efe0614047403fa1a2002400990d50032434c281802d1efe168486b80fd0992014c2868e6d105a1d8c46f82f91e3900260168f7f0012434402684610026435400c90d307d6140c2d0857f21ae03f4264850d105e4a7440390db07be10442f385c9074a221c23a400988c2004c86a801921a60fac281806d005a3dfc0248499093a435c73690db01fa010403e800d00121d54406844d0bda255c86781af1c1627ec85f401980264354a2590d10b42435c00c849700a639b200cc02d0b42512c22b83f71e1200fa009c0131e3a0384822802d1efe061400c808e8027004c05690d2802700b47bf80e1208a030c80a817f0356025400984d921ae)) (q (ReplayFast.packedGroup 6 0x14ec22b81212b7d03862da95f9002a345a067c4f50d2e16d45a8870128464024918921f0dda432433b956928961e2c0908d7b07e24e640c88d52818f1c042c040a7959a0cfc2248a3e805f350c58340159e7a177a005c31d10710026004800b0cde269c360802f0d8d0026005866f0fb619bc005800916761a5491785a10d8e4b5c077857f0af60fc43e986ef0b361cc439b8701019e005464081f7076e067c0a5836506c6177200ac0090016031c3378b3b245e1c0434a85a119021b1c3e98c6c80130054005800901de031c6228259160a0384076869515aa1ccc39b80eb160203bc57180c701de096458280fb0a6619bc3778341152e28945108bb71806079417680fd235e161c25784b302ca03fc3f187cb175e0a2c1498b41099613340538e3101ee05a40b5824e81ff031c54b81e528ce35fc1958aa3196a0c4c8608c6c81fb0794063866f0dde214442987e10f9635fc5d78cb51c622d0207dca1b1a9a35945d28c3f1ace2fec1a085b30da61924abf95de81db0054622800901de031c26080ed14360e248b240ed81fe031c0778009002a096458280e1188a03b42d980fb145634d45d58c01188e189c0b68869196231fc63e40fb8b6634545cc8c3717de189c0b68869194e31fc63940ed84b203fc22e80c7001200545828c451a8e11241c4915e81c3342467d8cf105a2335a017c69512ed005633780ef007a031c386800b010a096407a8d0f0d7e540439b938313b1002e00580ff002a096400f803101de00bc82d81f301f900be00a8c45001603fc12c80ef019e031c01780fd04a625540f080ec805f03fc12c80ef019e00bc1d88100805f1bbc3378d4880170054072803104b2086c01780ef018e1cdc4ec800a802b037c00f80ef0cde1bbc917859b0b4215ec2bf87312a4e1b1c0708f30801319f4004934f2a4d002600480e50062096410d80330cfa03fc22b80df003e022401780c701f6096c0af8381010a262c62280151432081449d40fb801203ec82d800901f6096433e80ff01de033c33786ef188a3524080c2a5007a0402076c3b5188a0404042958f07721cf407641018066115c04d809d1432280c4fc89df12fe2d244d0853308923bf44e740fd81ca00c410d803308ae037c00f8089007a28644fc893b05ee277a004c67d0cde1afc33e80fb01fa2cec294931701fe096407a8b0508ba31141c0800881ff19bc9f040fd818e021433785c281f719f450240f7996a329c6578153196103d6687897681df14747b680c70cde0e0a067c0cf0cde1bbc2d2859f0c1a1b1c35f83cb054a416a076c98f121a26dc95d896481c30a949e540cf819e19bc2d1948e819f169433780cf0d7d036649b894703063872067c0cf05b61bbc46440cf8cde1b040678be70079033e34a8c45018e19bc37780cf0b2638c44c08189134225fc4ad8a27139605b449d40cf8cde34dc0e140c7818e2f9c37780c70b224d3428e85b726ea033c06385b70a3a18fc91040cf819e16dc063851d0c7e1bbc2c8934d01b20aac96b40d9818e14743e08607085a16dc32096ff0d1a2cec2c040cf97ce031a066cae32c8e292a063c7cd0d1a13aa004c009000100fe31e803e818b1ca437540c39a1a10b43b487b2815b1cfc54340aba46229a2047c4791c4100ae440802a81070be40d24081948a00f203ec401176901e633e88da80ef147c91f405380a62a62038c059024a063c0a24069879e0c74106405380a62f9a033c67b1535014e0348a830ce2232c3ed8a9500a6293cb6982050002019c1c240699a1e19c4465851d01d204148f28585284d019e19a964080a722041b8405189ea2a4c5468a910e7e2a644678c9b152e0e34545404f951a1c0454a8a8f009e508c544404f8a221d2a025c599076a030403c8376809300e401281fa808f476c892402bac160dc2014c0290e7600aa01fca7915260794530402b805230bc1c4802a805b16442c980a880573114015821303ea428a015cc7b00530c2414f81f50f0e311484e40198366382a00bcb8b0f2d004e05285250026005c76282392175005e123823b1ccd004e8a08e9704824252006c00d0136027c967802b12b5002e622800d01420e0404291631406289c25a89e88013208463340018016436c0168f7f001239b402080010026435427e80f9090e01f43af8833009d002600080f7002e436400490d7002643540168f7f21a201341f4847709921504207880310122004424889f0c8a436c1a38576802f0004024808280130404000c0010012411402481c28003002482285a321b200040168dd5002e058c2dd95c92d66153200bc01700122e548224017801241140b08001a1a600248228fcb002e434c00990d51f96000400c94e9001241142d285a321ae11ac86c4019805a3dfc00990d507d6140c0248dd5101e204c40e91ed0972055cb728645202a433c04e89572aae0ba41d1873503b500567e590d3002643540168f7f1cda010400c8235002a53a200ccfcb21a6158486c80090205005e2b08274802b204c40b91ed0ebe033479a40019f960004005d0d700120ca2000c4c7005a3dfc08c801321aa434c1f5806d0012411404c80490996132478e90d100ba1f44a84874d02fa40540d8800b01f203fc73690c723be0a6415390d9217e41e42b0800103924e5a005c1b121a60024822801321aa002c94685ff057e) (q (ReplayFast.packedGroup 6 0x11143649530817f19e405f4153807219b42e2815282f7027c6a241678cda07e40e9815384d235120a7cac703b5039e37c8cc708f611a205fc595017d037e050826481b316440a986750201021e028895d02c1011e102836d000100d6023857b188a00d42bc96f90b52021c22b838901b20024487840481b316a4b7c8389188a115c25040878e5a00d4a0295631a360efa023c035054a1cb4a02872f0de2021c1608eb70dc21ba429b85390b4a2f1c0bd80df01ce284c02396070ca9011e042837f2a8a011c02880ab160e2c0c55289ad2d99021e2d2872f0e5a501401a805f02b606640bd808701da22a2043c72d280a558c92e91e50762053c22b95350bb223bc48a8709010a036201ac72d280a0ec40c880350b4a059c2bc812327da15ec622857906aa0acc13e80230072021c22b8ab882cf169401a81910e5a50141aa83b10e5e2f1c0ad810f0046246201ac5a503220ec4396940506aa1cbc0bd81670af210a45e3810f056644ac13e8035028a3adc370871b071205520b3c72d280a05ec0c883b106aa0634a22958101524e4c06c8a39071103663969581076255146228b4902ce31bc2bd855301b22d220bdc72f23be05ea0b3cd39193e34d40b3902683231cb4a0281a0831b1ad425b810f11ed013e02780c903171cf456040c9801233fa027c6cd0e7a013c57c8122809f02140c5858f0ad20cec064804f031a33fc47483bc81931cf42b48cff1a1e2364064418f8f5633fa0c6c0850e1217240c586f10e1a31142b4834701520784293955102b60c4c18b84171ada46d40fa892502c1062e38689fe8313002456b4185865a2a5a0c1d42723c9060656a80e90e720b64361417f8e7e2afa0bdc109178d05c616d89f282db0294055416b952e0d1c78140318062007c0f941698af20e5a0b0c16102d62abc3809423024602ac319805102d207a45558c39155905ae0b5873f154d05ae0048ab282d328e40b0cab50e7a2a9a03fc61b05da079c03f415b858e157a094c1230c5604a437685910eda02ac0f48559118a058439f815a82c32314055873f03d22a9c51b8abf062e059c873839507fe2b0a0adcaa712622b12094c129133629fa094c12902b6199c53e85b1024619c42e480ab0c7a18cc2e88865107a058453b8a730246482c53a857b1a764d741fb845a82c304a40ad866714fa16c409180ab0c6618f42e88865107a17240fa867114e629dc9058a750af64d743148a7a82b7048c0948a7702b629ec22e8619089202ac0afc5c903d207d4858415b825200ac37681230e064d74804856914ea102c055863d0c660cbc1e28a2f1c6229b2094c02b0dda056c45f858f0b92057c2bd812882bf15ec339851d16fd056e37688bf01561724091815b086a2b7433986ed03d218cc0af88d3215645541df82a5122a487c2b18d2082bf048c31981e90b92056c21a8add029219cc36390ab22aa44d47cc864d08a624541bf8eb1243e0cd411685a9087a0d24874415b815618cc37685910eda07a40ad83172aa2057c5e68aec82bf07a420583c482b72aac51a840b027207a419982290a8e1f92091c12307f10566abb84610a3105568cc80aa8253282c245412781c60f4c1678636815704a4a3e8975025202ac09b812714b2055453088cf14ca235452d838d14bd02ae094802b0dda049c0aa8a61015621b452d8549107e1f9c0288f8b257e54b401f8a5314a21c1452a921f0e7e299c2cd9596815702ac46a812997a229a2055c12906d230ec055412997a229a40948bd114d2049c028815502b200fc19987e5107a29640aa8a6114ba4e8c51c8a5a82b32f4453486ed076a295439f8a670ce62182093ca55024e1cf4534412794aa049c2f88960824f29544b0815503ea00fc2c888c314ba1c0453086710a3a1f6ca118a6308ba049c08083fb0e9613a42bd8a5a82af1cec53341538baa0f0c998815282ab00244ba41038d16040a023c881008d054e4c484aa829b11841184143884e0de2083c3b50285039607282de800f041c00341478b822faa09fc6670b0904f644096028277303c62a413593b6366a098c72d154104b63848c6c82570ed42be412994720522093cb7307e6048e004800e820716f4333875102061b0208fc4192ad104762db8669004a10cc8b882ad097e2ffa078ccfd000101360f585b1062e095495e919b29c61f8c3ee804d0f9621ec3f584d321de192c327939d01e2060c26682d30a0a06cc951411b84aa220495f892d112e1f7208ccfa708f63e62081d05327e5040617c808d2056178207fcd4f191d03f639f830681e7177c014405781e6015a07dc73d144503de0088c2e81df2f7c38840ada84200f2029c3890a9d014602780ad00a5013e0288a930cf6013c54d4067a322491c5d64051801202b454c404f809e2a543838a8720121cfc02886911531013e033804f0d562a22027ca8700ce1cfc0278a9914d603bc5e68a96809f1c043768a870bce2a2c5d6873f153209fc432882910ba21d42048a9101ee2a5c0ee871f0af6013a07bc7011196546c1c684b5150a2a34a0189c70af6032451840ef8e02232c39f8a9900a619cca1187db15162a2454a8409175a186443288291522595c34485090cfa269c36140ed884e163c3a7857900be0b1a067c7012846402491886ed0b6a13d4067841301da58b43c592070686080a076d3832492) (ReplayFast.packedGroup 6 0x13fcab8902b1f2245545ed85fd00ad013655b803c806b399485b846f216100be564800780a21cfc584800916022c0c003802f015e2bec55283e10a662c144808a68805f1cfc58480070be2014401a8aa5062a01345258b010e7e2c240178099138e05841dd890715f500be0178051006a2a9418a873f161200245818b070b622c043798da115f5026639f8b09000e19cc482808781d2269c69b4035960e1cfc58480070ce600245818b01120a343c07489a70a521b0c332867d00d62b8c344840d08122bc456d8b91006a0df2035c5290ce602e40c14007800e013439f8b0900122c0c028813d11fe2a043c3806b010e2c1c2d88099154a025c08d8160813316c4a3387e310f62d6a04bc3890c61021e39f8b090d5201ae39f8b0900121e1c0268051027a033403586670d1a021c25680dd070e29ba035c04d019a2b8c39f8b0900121e1c5258b0300a22c1c01785b1276250dc57884010812163c56d88890af20bcc260833d02b6017c78b404d8e7e2c240048b031602014409e806b15021e1c0268ae301821cb43338b070b62031c0b08afb0a6626c45528d0f184d013639f8b09001201ac3c3859300a204f4482804d010e0ecc04c8245012d021e580873f16122bec29980090f0e2c0c028813d02c20ae418b92bd078e2c12026c0070e7e2c24004806b0f0e2a045818051027a23fc583826d02c2293402680b107ba021a060c73f1612002403587871502164c5818b0100a204f44828ae301822c1c06381610766006c8d085691669031e95e957f2a3503060358a810e7e2c240048b031602014457d8533018238c40ee86b1154a163458240c18e7e2c243468ae3001201ac3c38b030de21b6457888230cba1034ac882451b8d01ae39f8b09120a19cc45f86d70db2007403580c10d1a09e46c780e501d1030601784c111e5026606e949b070e371204bc1f50766166433586bd2abe0ddc00e8582809704dc0254095952e30dc58d8c47182218d45e140618e121b5c0428701238e095c2c891a10dbe1f0425e873302c610fc32f809509f6025c2a98061018e118445682af1b1a03ca04bc19f20aa18fc67f4095833a02dc0c984df01d2458413780bc80f31cb427796b9035204942234007800e1cf403c4093863a07548da83ae812316d410b869c80f71c34004813a80f3001c03c873b138501e60608007012a026403c890b0b2600244dc896300f602144c18209135202444a180a30f5600744d789b52692539429186b68123024c04b84d32696595203dc09112c6030400489b9012a025c06e80af131a01ec4a1409192c600244dc80791216025404c89bf020e516c4a1887d0f56215404889ae8183001c440898306ea249a03cc095012e258c06080df0206466c4c6807901ba26fa03cc0791286258c08380da80f301e44b1809701820254081919b131a26d409689af0b2a1bc4acb410392c600244dc81e9124d037e0be80070022036e00489b88183001c440836f130501e64b1800702fa00244dc80110662220405481e1012a025c8cd898d079e0374384873900f226fa003c00711ad0246a2a89b4800f001c09088c6800f2304003805101b62332003c73f000e02444bc81e514cd02460048007012207ac0f2892a800f001c4bc8007012217240604091923e024c04888f5137a25c2048c12102062a5c48f897105da037a003c121033623f40038103032d001e09081f512061c143768091012a0264049809711ea001c7888f171de2544478781111e3617ac78c4111873a0442003c12103ea240c38280910132025c3d88169000e421ca88907d118206944f04007824202443d88007029d05a6a118902829f10e4a4c80e7001d036e1b583150126025c17681e501b504b604a809901262132090c0950132048442b858911d90486147812112061bb42c794710fea05842c580508243025404c81690f3a1e6c3f092250fd6162448187010dda024448989b512de27ac2c58139132a460c1d889850ffe1ddcad895af079e1a8c18e812d236a053c0d3940d024105a604888bb030e238a060c979001225c2048c095013206542c980910f9248943f58875032228044cf9455076627bc37880c114520024a4d8a0d28b62892060c1950e7e2722048c195012225644e48093012e51b45148009141a556c49c4091832a03044f381ad012202640498a010356214c413887b036628944d1826b02a628340d780bb09aa102420689dd02d227ba0d9c19502fa2d24a2d8a0d0dde0dca0d7c1951392024c04b81ae818306b40ca89c90126025c06086bd141a28040d5885310f6516c512826b035f365c45f873f145106b60ca899f032a06443f98855140206ae0ca8095013251ac4fb41a78e0a0ea20d2c10513a50686a3f832501dd06560d083b50329068635581a50342258c4b4893d0126069c4b8935d11ea16bc30c8c21123d069e004873f12f106860ca83b3034106962b4857b032a0ecc4718095013206844b189690e7e25e400489710816470c4b741a18126025c46b88c711a2162c3f887cb09a651b4478819b801223f20cbc8f9020e23c20cac28f17e1061e04a8093030e01420c8c58b12f9041e049809713c5037e049809703ce516ca41828c80f707ac8cd403b8dca14e429b815300f6041c01d40bd8b3219ac50b84fb017a037a08dc04d0235063619888810e2e)))) (q (q (ReplayFast.packedGroup 6 0x16d40268881001a22743ef809d257a07842f18401000a01d435e8935019620dc072873b17f22fca072c1e502ad0276002807501b61af404e40db81960134006889d106e1f7c440803d03c24af406d8ca119464824200803d03c24af4831815081b70134440800d113a1f7c01e81e106560134440800d113a1f7c01e81e1257a032c002870b106e0c4c06d873b195632b49058ad881b716d4377866f20c600549fb407581960134006889d0fbe220403a803d03c2036a06fcca10d962c8203ac0cb000a037c0f0962b01ca01d426240e5801a227402680cb01be0784b1587ed01ca03e408183170e762e7c0f28bf30b7e2d4407982a082070784b158cab0e7e321a07cc73b13d9039633a85b501be07842f1843108022b4c026800d113a20dc19888810d960392079ca9f017208f42e340e58b6a1bbc2a192090a5a24445c540df81960134440800d113a1f7c06dd2bd06661cec0048922819701342da80ad001a22743ef81e111024af40b0409d926a323a04ad2491a4d0016002870d071101b634b86690b6a0c7447594bc809b0024607404583e245d401e400d99fe1cf419888810012343c00c8717117a1bdc92189b319d230646b8800d17a5006602780179ee21aba006c1eb0319001600283312a9600ba002d2030b6a1bbc3858881000a01140a39133002e00647f0954b2c5a57e41218b9b219210643968a15001a27545388b8b02662f8c09895551f22032c40c80952142223200cc0170b6a0114899888122ba001490184610bce0d4c7518019009a56b48b19651102e1d7c036809b10e63cea036c881008a457423085e70032005c9018005009a56b48b19651102647b421584190b6a051c37789d501ca2e2a026c5b522662204b0995db061648c414f9126803316d4022913306a6005c440915d095200642524017808a005c8114045809a16d4377870b08aa18143fd80450cd25bfc8118a9d14260382022c881000a0134901939b22c601b48b486050b6a011424784972c26576c8aa84c92a962e641848920808b0014022406d8c0a480c23085b50b92124c24a848d0e423a8cb16961322aa524479d95d7099a24844f4815c809b001444092030b6a1c2c3058e9300da4e6c0268493091a1c84b1696132bb60c2ca488a152a9e3b04601406da406037a026d1690b6a182c901939b009a123c022404da2c6480c2da961322aa28542648ec12a963542022c721005d001602285b5009a480c440913322ba036c8b580170032584caed9155000a0c2ca488a152a9e3cec92484c322c61cec2668bec803322041a98ea30932176c8b48019162e458a00cc0f909fe01b423085e711025944409929d23da03cc18e831f0dba0d3c04e91092292006481640f3884e16d4377870b297a080c072c881066a045c09781331fc649dc8164017910216d489983531d46085c0a3920308c21bbc38586692dfe206c00a811f002e27540998be3097e35148168f9118964b7413f83e31e75036e2da9133009a0d4c10b888122ba051c90184610dde1c2c19a8569009e129cb7f84190856005c4ea8117025e04cc25f8fe3205a0f648b1404581ca16d444092030dde1c2c22a860501b645a4022804f0cd25bfc18f96c2808b11842e4888122d6123c24b881b22aa3a8c261804501f2458c39d821e81cb16d4026920308c21724385888122de182c749835308aa036c75191690a0203948b5848f2c26206c8aa8a1509860114760881f22c5039602780dfa3fe13aa06dc493091a45ac40d804e8133358cb6840078b92001c04c846101be07d406d887f01c9036e921954b01b60d14b2040e581e62ea406f80f3168e2dec083809920b61aec00380e500a20bac23087010b921bb42d7810329522d8c43388811a1e1f3c3f38e2b05164af41268b6b08ba037403480e7141e14e419040f3820e026406f905b000e039402881090d761184079815e8213001c230845c820f2afc06f887f000e042430c81070b9207d4849846108ba42c42248ba305da2fda084c1071886042406f85c919ea2ff40f581f517520bb48494109800e0394083c701243e026434885a10d89040e0f59531288503ce85b88d308de399206fc0990be2037a072c6330c322ea206fd34f013248c400384610b920dfc06f9243068a036a06fc67308c21c0422e84610d8e4024469877081b71c04348936a819b3d94316827c81631cfc57f409982fe2bfa003c0990162001c6b986ab15b1001e04c80b10012003c355800719f502c605880cd01820e44063c0c70e7a002467940c78e1a0d6c06d873d1836322418b80c717aa599c0f58cf7074e1ac467a40c7936e306c386835b0d02031a06dc281068d033605880df0182033406d873d1911036e338870d06b60c5c39e89b719e61f6c063ccf5074e07a45bd40b181621c3406f800f0182031c04b8084818f1c341ad823f01ba0764104838101b502c605880c701bf002406040c7818e0304042870d06b63dc433387db03ea0e040ec80a901b621fc6e28e3081b7310463c8d6b008e2e9a063c0c1018e1cf467940c7818e033639e8c1a818f0374198870d06b61cf45ea8443113a013c11740b18e1a031c35180b0818f02143a980c18e7a33e2058c0850e120f3c35183890e29026604c873b0e7e33ea04cc6ab1b5d02361d98bf080af06fc0468109021a45a417c8f3b22ba) (q (ReplayFast.packedGroup 6 0x1a4003802e80d31cf455f40678e1a024406e809680c30cd404280690152019c005806103e901a619a8011185e147419a813f0109019e19a80f680c31a343368b91053a339a02ac3bf08ad013e37686f1001600ba022c0450dde002c38480ad03de1fe48a88be8809b34f46618e22803b1c3435180dd0051006e04f80a127b1006619183ac80030ecc042864502fa1c3413f866d134609ac2b3837b003235f415d950b2d0a0e044cc83bf22123cec00082c903964d8c75180550a36059a00cc09b016a02ec0d0817301dd002e0058cfe801f003444e87df110200f40f0807e8017002c0078009009e0034450887b003a1cf400c8f6d04b60eac4c789bb128a26aca8d89b68033003c005804f001a227400e873d1576228c41e889b244a228443d8d0f066200242c9898101d2006410c80f50a861514016804d026e006c03087750b0e1cb40b2819f020a363c33e86910a5e522c6428bcf2a46334a030c0c72c45006e00d83b30eea33ca00ecd0f0012164c1da812b117e22bc00e898101d2344c05a8424809f164c042868d04f2199c3548ce729662c7c0e08a411b1e0ecc350404d81ba4d240ee81050e525612016c13f0add002e03a804d001200b4006889d066230ec005804f0e7a2cb458984431631013e026802d066230ec00c86cb0cf501360168331080d00b6016801118761cf455d8c63183a2cb4679813918525462016c08518761c34004802d080a1cec39e8c0f15de2ccc37f8cf9027215c4a8c402d801600b42df83b7001e02042118d332bc24d02016c70d005a2204008837b00120422016c04f005a013c054800b001e013403080a903c2003444e804d10be01a41e994ed181e1b54033406981520134006889d10be078439c8c0f0d1a019e39e806680c3003c1e780690e71013e05481e10016003c0278061001a0f3c44e87390fbe0ccc0348009018204e437f4069863a003c20d804900d205d429d82f5018a56c2060c00916650186048800900c10246008818a809f02a4005804f001207d2027c04f0662018638680f90dfd013e060889d15ae3fc2005c0611102003444e804f0d4602440058c0f018302a40f087df00fd0246030800b009e254c167851f0172003444e88370cda47742008ad70e7a2aec10c854280ff4af4647407d96a219e41508a9f017251146a9404f8016018419888810dfe303c599804f0d95002e004800b1eda1544054400b8ce60184687800f015e0024006889d0fbe217c1988881134e03a46c7806b0cfa1a4405481e12a021cdc00580190e7a2aec033852f257a522c06f406782d63072030c00f010a2ef40088c2f010a0f8400489490e1a0e0439d873d05c1011e0238d02801f1b5c38480e500c201fc007897b005b004439e8c0f00123072007c07f00c2013403f80610e0e18ec03f8061181e01fc03e80e50dbe1b5c34688230cce19740078523269207d401680a9097e526c01c87b8801f0394383806100fe024403e80d10de6003c389861d17ca019c5ab82908123259c3118281001d01fe3808061184a01fc626800901f501fe0308701184a01f461b8c3f0e0e2c14068870900ce30d407d8b0501e201fa03ec06101ca1c0438487070dbe1b5c6a0807d160a030462680db0d1a208c6d6829700ff2f0c612809116be311403f40db8e02261a060c7010012261a03ec0e500c21aa4607406181ca034438487070e021bcc36f86d701b601f46a080f30012040c28d810700c203fc0f08d85055a1004086889d106e1c6439d80c0821b1c5c084c73b056d03fe5c98aef06de03fa030c6d71a8219ac36f8423156e145c699819900c1041e2b487d50a62108c55b81991a65040e380870901a2036c079800901f103ce06d870900fa172c0c540d3a47a2df203ec07d01b6039406887090e0e1b5c079897b0152078406940f380fa036c06887090e0e1cf417880d38e7a2b040698c5b18be2d9463240d38e7a0dbc18a941d074e1f9466880d315e901f606d80e501a21c0438486f30dae0024334803d03c2040c71881070e76323c07987bd056e150c03e8d4e820f062406d410381b6002406887010e1203e6599873b0e7a2b5c5778139056e546467c40f3907e1f9ca0e8aee81e3148c58286730702311404880f081cb1c043848085005d036e380802e81a3034400486ff1235034638087090e0e01d45828d59187a31dc6ad89011741032e0eb8220812b4e0c50f809518a5027696d8d448127094c2a882a912a1015e02b890e80db1c3461d806c8123302c1028b5e80eb1cf455d406f8e063202036c38522d5016e0748ad50d820b6439c403195ee303a002c0050e1601d404e827f0dde16d418e86eb079e024404995e1019609da002c0750dde01b433a91c700620854006889d0fbe013444085b5015a0784199813700da19d4002870b05ba01ba018c5b500da19d42ca809d015a09fc03a86ef0e160c74375853700621fe4664805b2c02032e38583cf2bc901b603a85b5015a027413f806c813b01d437785b50e160c74375809d01a21bf4065856a813b0274068c005126a31aa036c6ef0b6a1c2c18e86eb00da0f3c048945d0125027603a83b10b7e0272065c1ef04cd027638585b500ea1bbc18e80050cee3e0203ac005009a003444e87df1102032c03a809d009e07f495e800903c200f4068856d03ca1e6204ec0db0cea) (ReplayFast.packedGroup 6 0x3a3c2cd85a30026008c396808300c9012607a92388047004c917934f0afe048c50b91dd26b60be401340138e0248bc01a80e3163e15ec9a7857f1d1e166c2d1800300f25864068808d0302013402e819d2b26064c33080130876012406082a10e8619f417281df0155004e01a80e3245e15ec9a7857f1d1e1c040c080030b36168cb0c944b02e2013c20e82a10e86049c33e802325ca04bc43c80130155013e38081630f12013c038837f012a0552038c50b16a9013691785a30b3601e4046803501c615ec9a7857f1d1e1c04a9c958107de1a6c167807101ee03fa01ad22f0af64d3c2bf8e8f0b36168c38080e9006a02dc0268079011a54e4ac083ef00e2067c07f94c71bae16dc02c4071999e111c2db809a809b02dc279874700ee4d1c335925c806b01c4917857b0292166c9a7857f0246000c0fa80a5011e512c026957713ae00fc3198034811f07d40a4808f2aee275c01f8633216e399423d90aa814b495c04589290906009406f925c80a305240268051149101c633a8063086248bca2580090af605249a7857f0246000c38080d901c2035402689d700e203d40f9407186120292031c675245e4d3c2bf8123000631d4ab487b11a31015685382871e7d010eb4e924515e605d2001d22f000615fc22985a10afe010c22e939328c6000c2bf80550087168c021405181fa0142021c57b0006010c2c983b500e244a2021c0030086166c038404380061c042bd80f50afe048c021802700c601be067806e8087000c380857b01ea15fc0918043004e018e21a8063141e164433c8932808715ec0a480030e0203d42bf812304fe002449f80270bb2239c0268a49067e187c01180ab014e1a1c7fc943b1e8d008e38080d2800709fc01180b5060a042c0898105245e15fc001859100fe19e427c80430af605242bf812301b60132001d22f0af615fc01180b5020a044c087810b0e02033422e9393018e115c6ce8037268e000c2c98d86800715fc091857b02ea001c047810d02b21a5c00180f2819b48bc2bf8123004602d42bd81050226042c1828027086a589490384471b3a0f244fa80ab009a292419f902303be19fc96140b5a45e008c2bf81230af605c405a801f0066035c22b80cd086e3272066cf6d061d02d60b880e880471c0405a82b3163e48bc2d18023016a168408a40238afe048c2bd80eb01c602d408182b304fe1c04ab8902b202e022c0df905d1b0e008c010802525ca05d408084bf01ba01d40668ab1179a0ab44fa814d19022c2c19a86030466042423181591f3d04268198107230a3d0c87481b104460b0a06ec57f0116009405a810320ba55c46c3802102ea15ec29d80e30e021cb406e95b11901040633c8100820f44d4236912c81e7291c5218a3d071a28ea047c0f302de023c71240f3823238a206dc0510af615fcabb8129149102d6917857f05f20f3438080b5017203a4640874305ca05b205ac3cd245e02d42bf82f90af6168406d805d086a19dc79840db82461c04013845d01b62d4408380f281b7048c013845d0e02031c08488b501b5043638088b519010426448816c816b15fc17c857b079202d42ac84350b4201962bf81230e020424150825101d2168c0b1923307a20d5c1bf80f300c9042668c8122820f0ec43ff41038e560af207fc19f248a375c3bd8a0e81ef48cc380866909d652744e08a4107320d9c93980f681971c043349611011a09ec2d3404ba57a4afc0f0804a807b165c0a1803d0cd216dc92485270139013e02780ca812b013c04a40fb809e25ea066c04f019903e60278b7481ef013c17740a3809e028a009c04f0025038602780e081eb013c50f40f3809e0c9a078c04f103103be02781dc81ab013c06a40e5809e4ee206fc04f1a8103760278d2c81b7013c38740d3809e3012068c04f2379031e027835e818b013ca4d40c1809e588205ec04f21e502ee0278e308163013c9fb409b809e2f8a04bc04f10c101ce02784dc80e3013c97d4059809e1baa00cc0190cf219ac0bc40199552165445b80590af20d3400c84210b2a22ac335916700e5006604b83b3084222ac55485171a66050405e80710031025e3f7833a80eb013ca38406d8e7a3232020c00b002b02842298091016201b404286690b6e0054020406daac6346a020c04f0082163c04880850cd202c45728091014202ec04285b70cd201b46a296ff0cd2073c3fc8163026a1d22036c70d070e02440428c3b1036048c2a9845700e9010638683870182024404296ff017602c4050809b1876048c0f881ef0ad6182406280372e02010440d855300d901062c796ff0a7a048c78488431d463e44020809726b6015c40885a902c6416465485fd0a95025e027866902463a1422b8096818b07c450981451a35030604d8d90817702445658084816302ec048808501620284060841f086607cc04880a10cd216dc0e78d448183024440d80848177013c0428597014502c6061809081431844048409b8012024639e8090812f158c02b4091824602040279609002218bc042870d12f6311457c85cb0e2e227442f87df012e1024048409798b63054b2a8bce812317ec2eb40818e7a318c60e8315024602045eb80d319d10206027873d18c601844bd808480ff013c12b40759922223c23884891d3501a60278597076a526a003cabf000e2bf400480b0800f))) (q (ReplayFast.packedGroup 6 0x16dc0029023039a1c34029401b97a2009439d80050e1a0e044a480090e7a011c5774005804a001c002801b010200b441a8026805b009433680990037009400d86971169006e002801b006a009a00dc01b006a1c2c00280250cce20d430981f5017602a200dc039004a1c2c01a85bd00b2001401680370b2219ac2de801b0d1614744708dad0c7e14ec6c48a0f0a4100b6012870b018e19ac2de801b006a016429c80370d1614743938dad04e636240164037806a00140134035800a009401a8007053630ba01ac00b004a19b42de870b00b2198c3a4829d076a02a2002c00500820094334942f001500ce00c8014804b001c064800b004a33fc3d58085001a22743ef802b0e1a0e240ff873d183a0bc495e8c8a804b03240038c2f01920214384800b1a1e019c2c78025015207d42a88673010d009633880e50a3a3db449783b701720602010c0c30015004600a80190af200f2003c021000e22040194007804200940058035006e1b9429b80110662003444e885f000e02a40f085d708021024091803b0cda054c6a2809f0ff2017c179403b80220cc4006889d10be009400380a903c2174436887df065605aa003c0370dd2002c01086e1004a00ec07880110662001c01a870d008612d41c49162808700dc0058021008619cc012803b1281010e0109405001500ee29b86e50075004600580370a6e1b940128021010a004401dc66d02f600ea01bc0210066003444e87df10be0cc40058025009602a4026804f026e010caca84012ade00dc2e74043809a1c341c486310016009402580a9009e05042238137009a0124006889d0fbe217c01a8051152e253c021405183d24afc39e8b66809f0134024800b004a012c054800d113a217c19896ab080255bc54b81e90e7a2e02026c00b004a012c054859701460082025c00d113a217c198804b0069012601a8331001a227442f804880970784024c5d70802002c204804392da048a01bc6d1030900d639d873d001600940108c1519aa1eac01b8035190900de01085c90f56019a01ac025002202a42dc800c8067021407d8010804b002c01086cf006e00cc104800d113a213c3f687df11360084003803500965bc401285b10e7a4b9c5984035808600d401b82090042002c33c85950662003444e885f2ade10048b380bf00fe17240a2870900fa03e2021c0330412003444e8035026e57d40f4803716dd00d61048331001a2274019803710be01240f4804300161f0c01086db006a323a024c2090662003444e803710be3c0c0364043880255bc5b74037804219e4005859500ea00cc01b8209001a22743ef8c8f257a07a40ab403780161c341c4803904120cc401b88630086147402b81228087116c9ad88148073006400540338066082401080af181d00de0348020806b181c1558be6806700841048331001a227442f8a972ade10040b581e110ee16c405980330e12303c33c806b00b500ce01086790b92024c3979166805b1654217402180421724013c70d0051009637b87e88043009c0108f6d005900860128021005b00941988881006a1cf40168bcf08863052012c0250b9200ca01ac0250b9222740068033812202142e580318016355c18d959112d900b6012870d10ee002c1248c45000e2af437a8533005a30345dd8c1f2a3616bc54b84d701de301a016c025005a2f245ec83172ce500b63ef844303d659541988617257a315a013c0270b2200941db8011001a227419888810b9203940184027804a0edc008800d113a1f7c42f8331110202a40f08f030ba21b441958a97001617242c780c50061009601383b30e1a172404b8025010a199c01440278e1a31142e480110662003444e806700610096ad783cf071e2854328958e804700440308c6280431474687802d01d1004e00680a0800748bc2bf8123269e008c00980270042004c917857f0006115c01c802507ee48c438081f302da333405e92328043004c011934f245e15fc0918027004200cc22b402182e203a40828013004648bc2d1934f0afe048c2bd8003004e117422b8039006e00949a38043033e023c0f9962c802748bc2bf80d7002605c47154013a45e15fc17c80230026168c9a781230af6000c2298049006a022cab88021004a010c25f819f116628bc5048b14809348bc2bf81be806b00d4024847908c63d1c858828722750126083805508da3d0c14390aa806b00d40248467226242a41438f40809344f485b82871e9500d67a29137050e42b2011d22f0afe008c17c80030026008ca8480e30069008e0118013245e15fc0a5857b240e168c021819e806b48bc009857f0af610d4b12802301962b9c004814b0b36168c9a780030e0203a4184811500ba02c403780090e0223ec1d096350e5a320a011d22f0afe15ec00985a3269e000c0119559086a495c00483090229008e91785a30b365864009922f0afe15ec21a800928964d3c0264013a45e166c2d1934f0afe15ec001803501c6004c011944b1082586402491e50ce2013602881228093008c009803500061c0410780731aee0eda011c013006a48bc2bd934f0afe166c2d181230006018c01191dd09e21ec4683402381c6048c380872d0cd61ffc0bb802326b649740128089004d008e0a481230e02120c27981a30092009422b803f01cd004e01a817101c648bc2bd934f0afe) (q (ReplayFast.packedGroup 3 0x2435180008013009400283b30016165c062870d005219a404b4005801a009400485b72dfe0014336800b008a0052006c02500125bfc0028143001500260028025000e30bc39e80af004500160028c0f001207d40548301000e00240028973181e1abc01240098e7601ec002cbd1001207d4002800f03ca00ac003870d029255dc1998f7b0fce0e14452800c801f00240038a78800b00240fa80a90056001c00c8013113a1f7c002800f179600fc95e400f83ea02a400c8091003a0092002c00903ea02a400c870d000a195c5e8802b03ca1a3a004c0250b6e006c00490230016343400780ed0029006e00d80250cd2) (ReplayFast.packedGroup 2 0x600bc00280250e1a002c00380090002005c01486690b6e02b40109249013900060048007004a1c3400f80010d5e00a2000c00b000200140128021023900260058033002a000400380250062002c3868007000a009401496ff0021001e002818f001500060028025000e0ecc0058597018a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37406 : (runProg 6 (evenMask 217) (s37406,get4 s37406 0) p37406).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2883 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3922 := (m.poolC true [31] [2, 4] 0 1 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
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
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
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
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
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
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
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
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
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
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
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
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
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
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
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
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h64 h76 h84 h90 h96 h111 h112 h116 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u47 := (R u111 Z2401 111)
  have u109 := (R u127 (R u112 (R u111 Z2430 111) 112) 127)
  have u107 := (R u127 (R u112 (R u111 Z2433 111) 112) 127)
  have u103 := (R u127 (R u112 (R u111 Z2435 111) 112) 127)
  have u79 := (R u127 (R u112 (R u111 Z2437 111) 112) 127)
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
  have good : Claims4 f s37406 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3620,Z7294,(R u1 Z3 1)⟩,⟨Z919,(R Z4643 u109 109),Z919,Z919⟩,⟨Z1712,(R Z5290 u109 109),Z1712,Z1712⟩,⟨Z2656,Z6717,Z2656,Z2656⟩⟩,⟨⟨(R Z165 u12 12),Z3818,Z7500,(R Z165 u12 12)⟩,⟨Z1077,(R (R Z4782 u12 12) u76 76),Z1077,Z1077⟩,⟨Z1834,Z5506,Z1834,Z1834⟩,⟨(R Z2847 u63 63),Z6820,(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4042 u12 12) u76 76),Z7637,(R u71 Z361 71)⟩,⟨Z1207,(R (R (R Z4881 u12 12) u76 76) u109 109),Z1207,Z1207⟩,⟨(R u7 Z1987 7),(R Z5640 u96 96),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z6928,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨Z654,(R Z4318 u96 96),Z7798,Z654⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R Z5123 u84 84) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨(R (R Z2292 u76 76) u107 107),Z5866,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3420,Z7101,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3668,Z7345,(R u65 Z21 65)⟩,⟨Z969,Z4713,Z969,Z969⟩,⟨Z1749,(R (R Z5348 u90 90) u96 96),Z1749,Z1749⟩,⟨Z2673,Z6740,Z2673,Z2673⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3862,Z7527,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1110,(R (R (R Z4804 u12 12) u76 76) u107 107),Z1110,Z1110⟩,⟨(R Z1865 u116 116),Z5532,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨Z2878,Z6844,Z2878,Z2878⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4128 u84 84) u90 90),(R Z7683 u116 116),(R u1 Z398 1)⟩,⟨(R u121 Z1277 121),Z4968,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2072,Z5669,Z2072,Z2072⟩,⟨(R Z3121 u116 116),Z6964,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z700,Z4416,Z7829,Z700⟩,⟨Z1485,(R Z5155 u84 84),Z1485,Z1485⟩,⟨(R u112 (R u111 Z2485 111) 112),Z6082,(R u112 (R u111 Z2485 111) 112),(R u112 (R u111 Z2485 111) 112)⟩,⟨Z3470,Z7158,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3716,Z7404,(R u1 Z37 1)⟩,⟨Z986,(R (R (R Z4743 u12 12) u76 76) u109 109),Z986,Z986⟩,⟨Z1765,(R (R Z5391 u90 90) u109 109),Z1765,Z1765⟩,⟨Z2690,Z6770,Z2690,Z2690⟩⟩,⟨⟨Z293,(R (R (R Z3979 u12 12) u76 76) u84 84),Z7569,Z293⟩,⟨(R u7 Z1132 7),(R (R (R Z4832 u12 12) u76 76) u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z1921 u103 103) u109 109),(R Z5592 u96 96),(R (R Z1921 u103 103) u109 109),(R (R Z1921 u103 103) u109 109)⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z6879 u116 116),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨Z473,(R Z4202 u96 96),(R Z7732 u116 116),Z473⟩,⟨Z1363,Z5052,Z1363,Z1363⟩,⟨Z2151,Z5699,Z2151,Z2151⟩,⟨Z3317,Z7011,Z3317,Z3317⟩⟩,⟨⟨(R u112 Z799 112),(R Z4456 u96 96),(R u112 Z799 112),(R u112 Z799 112)⟩,⟨Z1564,(R Z5205 u90 90),Z1564,Z1564⟩,⟨(R u121 Z2548 121),Z6350,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3519,Z7195,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3778,Z7463,(R u65 Z70 65)⟩,⟨Z1049,(R (R (R Z4762 u12 12) u76 76) u84 84),Z1049,Z1049⟩,⟨Z1818,(R (R Z5435 u96 96) u109 109),Z1818,Z1818⟩,⟨(R Z2769 u125 125),Z6801,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4010 u12 12) u76 76),Z7599,(R u71 Z319 71)⟩,⟨(R u71 Z1171 71),(R (R Z4854 u12 12) u76 76),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1959,(R Z5613 u96 96),Z1959,Z1959⟩,⟨(R u121 Z2956 121),Z6897,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R (R Z541 u76 76) u79 79) u107 107),(R (R Z4262 u90 90) u96 96),Z7755,(R (R (R Z541 u76 76) u79 79) u107 107)⟩,⟨Z1390,(R (R Z5089 u84 84) u96 96),Z1390,Z1390⟩,⟨Z2198,Z5786,Z2198,Z2198⟩,⟨Z3372,Z7059,Z3372,Z3372⟩⟩,⟨⟨Z864,Z4531,Z864,Z864⟩,⟨Z1623,Z5248,Z1623,Z1623⟩,⟨(R Z2610 u116 116),Z6546,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3566,Z7253,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3637,Z7299,(R u1 Z7 1)⟩,⟨Z935,Z4680,Z935,Z935⟩,⟨Z1724,(R (R Z5318 u90 90) u107 107),Z1724,Z1724⟩,⟨(R Z2660 u116 116),Z6721,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R Z190 u84 84),Z3825,(R Z7510 u116 116),(R Z190 u84 84)⟩,⟨(R Z1097 u30 30),(R (R (R Z4787 u12 12) u76 76) u90 90),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1838,(R (R Z5513 u96 96) u109 109),Z1838,Z1838⟩,⟨(R Z2851 u63 63),Z6830,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4060 u90 90),(R Z7650 u116 116),(R u71 Z365 71)⟩,⟨(R (R Z1230 u84 84) u96 96),(R (R Z4901 u12 12) u76 76),(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨Z2030,(R Z5648 u96 96),Z2030,Z2030⟩,⟨(R u127 (R u121 Z3057 121) 127),Z6938,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4362,(R Z7806 u116 116),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96),(R (R Z5129 u84 84) u107 107),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96)⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),Z6002,(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,⟨Z3427,(R Z7126 u116 116),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3677,Z7357,(R u65 Z25 65)⟩,⟨Z974,Z4723,Z974,Z974⟩,⟨Z1753,(R Z5353 u90 90),Z1753,Z1753⟩,⟨Z2677,(R Z6746 u116 116),Z2677,Z2677⟩⟩,⟨⟨Z267,Z3868,Z7541,Z267⟩,⟨Z1115,(R (R Z4814 u12 12) u76 76),Z1115,Z1115⟩,⟨(R Z1869 u116 116),(R Z5542 u107 107),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u64 Z2886 64),Z6852,(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4147 u84 84),Z7696,(R u65 Z422 65)⟩,⟨Z1290,(R Z4981 u96 96),Z1290,Z1290⟩,⟨(R u112 Z2076 112),(R Z5676 u107 107),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u126 Z3206 126),(R Z6980 u116 116),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z704,(R Z4427 u96 96),(R Z7844 u116 116),Z704⟩,⟨(R Z1496 u125 125),(R (R Z5167 u84 84) u109 109),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u112 Z2498 112),Z6130,(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3488,(R Z7168 u116 116),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3729,Z7417,(R u1 Z41 1)⟩,⟨Z990,(R (R Z4748 u12 12) u76 76),Z990,Z990⟩,⟨Z1773,(R Z5403 u90 90),Z1773,Z1773⟩,⟨(R (R Z2740 u54 54) u61 61),Z6785,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z297,(R (R (R Z3986 u12 12) u76 76) u90 90),Z7581,Z297⟩,⟨(R u7 Z1141 7),(R (R (R Z4836 u12 12) u76 76) u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1925,(R Z5596 u96 96),Z1925,Z1925⟩,⟨(R u57 Z2939 57),Z6885,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4211,(R Z7739 u116 116),(R (R Z489 u76 76) u90 90)⟩,⟨Z1375,(R Z5067 u84 84),Z1375,Z1375⟩,⟨(R (R Z2162 u46 46) u58 58),Z5705,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3322,(R Z7025 u116 116),Z3322,Z3322⟩⟩,⟨⟨(R u1 Z817 1),(R Z4463 u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1578 u63 63),(R Z5222 u96 96),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2560,Z6374,Z2560,Z2560⟩,⟨Z3527,(R Z7213 u116 116),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3784,Z7469,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1056,(R (R (R Z4766 u12 12) u76 76) u84 84),Z1056,Z1056⟩,⟨Z1822,(R Z5440 u96 96),Z1822,Z1822⟩,⟨(R u126 Z2803 126),Z6806,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u103 103),(R (R (R Z4016 u12 12) u76 76) u107 107),(R Z7610 u116 116),(R (R (R u71 Z333 71) u79 79) u103 103)⟩,⟨Z1177,(R (R Z4862 u12 12) u76 76),Z1177,Z1177⟩,⟨Z1965,(R (R Z5619 u96 96) u107 107),Z1965,Z1965⟩,⟨(R u121 Z2963 121),Z6906,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z615,(R Z4267 u90 90),(R Z7761 u116 116),Z615⟩,⟨Z1394,(R Z5103 u84 84),Z1394,Z1394⟩,⟨Z2242,(R Z5814 u107 107),Z2242,Z2242⟩,⟨Z3378,Z7063,Z3378,Z3378⟩⟩,⟨⟨Z879,Z4548,Z879,Z879⟩,⟨(R u1 Z1666 1),Z5255,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2619,Z6566,Z2619,Z2619⟩,⟨Z3572,Z7260,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3645,Z7313,(R u1 Z13 1)⟩,⟨Z943,Z4694,Z943,Z943⟩,⟨Z1735,(R Z5338 u90 90),Z1735,Z1735⟩,⟨(R Z2664 u116 116),Z6727,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z194,Z3837,Z7516,Z194⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R (R (R Z4791 u12 12) u76 76) u90 90) u109 109),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1848,Z5522,Z1848,Z1848⟩,⟨(R u127 Z2856 127),Z6834,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4088 u107 107),Z7668,(R u71 Z369 71)⟩,⟨(R (R Z1234 u84 84) u96 96),(R Z4918 u84 84),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨(R Z2054 u48 48),(R Z5655 u109 109),(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u64 Z3089 64),Z6947,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨Z684,Z4376,(R Z7813 u116 116),Z684⟩,⟨Z1464,(R Z5134 u84 84),Z1464,Z1464⟩,⟨(R u126 (R u112 Z2388 112) 126),Z6030,(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,⟨Z3443,(R Z7135 u116 116),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3694,Z7373,(R u65 Z29 65)⟩,⟨Z978,(R (R (R Z4735 u12 12) u76 76) u90 90),Z978,Z978⟩,⟨Z1757,(R Z5358 u90 90),Z1757,Z1757⟩,⟨Z2681,Z6756,Z2681,Z2681⟩⟩,⟨⟨Z271,Z3898,(R Z7550 u116 116),Z271⟩,⟨Z1121,(R (R Z4821 u12 12) u76 76),Z1121,Z1121⟩,⟨Z1874,(R Z5564 u109 109),Z1874,Z1874⟩,⟨(R u64 Z2896 64),(R Z6861 u116 116),(R u64 Z2896 64),(R u64 Z2896 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4172 u84 84),Z7707,(R u65 Z430 65)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z4987 u96 96),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u57 Z2089 57),(R Z5683 u109 109),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),Z6992,(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4434 u96 96) u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u126 Z1535 126),(R Z5181 u84 84),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u57 Z2512 57),Z6206,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3498,Z7179,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3737,Z7437,(R u65 Z62 65)⟩,⟨Z1028,(R (R (R Z4753 u12 12) u76 76) u84 84),Z1028,Z1028⟩,⟨Z1790,(R Z5412 u90 90),Z1790,Z1790⟩,⟨Z2749,(R Z6791 u116 116),Z2749,Z2749⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z3995 u12 12) u76 76),Z7589,(R u7 Z306 7)⟩,⟨(R u7 Z1148 7),(R (R (R Z4841 u12 12) u76 76) u109 109),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5603 u96 96),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u57 Z2946 57),Z6889,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z493,Z4242,Z7743,Z493⟩,⟨Z1379,(R (R Z5073 u84 84) u90 90),Z1379,Z1379⟩,⟨Z2173,Z5748,Z2173,Z2173⟩,⟨Z3333,Z7038,Z3333,Z3333⟩⟩,⟨⟨(R u65 Z845 65),(R Z4480 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u127 Z1594 127),(R Z5237 u96 96),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6394 u116 116),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3545,Z7227,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3799,Z7479,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1064,(R (R Z4772 u12 12) u76 76),Z1064,Z1064⟩,⟨Z1826,Z5451,Z1826,Z1826⟩,⟨(R u126 Z2812 126),Z6810,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4027 u12 12) u76 76),(R Z7616 u116 116),(R u7 Z337 7)⟩,⟨Z1195,(R (R Z4866 u12 12) u76 76),Z1195,Z1195⟩,⟨Z1971,(R (R Z5623 u96 96) u107 107),Z1971,Z1971⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6918,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z625,(R Z4291 u90 90),Z7772,Z625⟩,⟨Z1399,(R Z5112 u84 84),Z1399,Z1399⟩,⟨Z2256,(R Z5833 u109 109),Z2256,Z2256⟩,⟨Z3385,Z7073,Z3385,Z3385⟩⟩,⟨⟨Z909,(R Z4600 u107 107),Z909,Z909⟩,⟨(R u65 Z1694 65),(R Z5268 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2630,(R Z6622 u116 116),Z2630,Z2630⟩,⟨Z3594,Z7268,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3656,Z7325,(R u1 Z17 1)⟩,⟨(R Z964 u84 84),Z4704,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1741,(R (R (R Z5343 u90 90) u96 96) u107 107),Z1741,Z1741⟩,⟨Z2669,Z6736,Z2669,Z2669⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3854,Z7523,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1105,(R (R (R Z4796 u12 12) u76 76) u90 90),Z1105,Z1105⟩,⟨Z1855,Z5527,Z1855,Z1855⟩,⟨Z2864,Z6840,Z2864,Z2864⟩⟩,⟨⟨(R u1 Z389 1),Z4116,Z7673,(R u1 Z389 1)⟩,⟨(R u57 Z1244 57),(R (R Z4939 u90 90) u96 96),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2068,(R Z5664 u109 109),Z2068,Z2068⟩,⟨Z3107,(R Z6957 u116 116),Z3107,Z3107⟩⟩,⟨⟨Z692,Z4404,Z7822,Z692⟩,⟨Z1475,(R Z5146 u84 84),Z1475,Z1475⟩,⟨(R u126 Z2394 126),Z6062,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3449,(R Z7150 u116 116),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3710,Z7384,(R u65 Z33 65)⟩,⟨Z982,(R (R Z4739 u12 12) u76 76),Z982,Z982⟩,⟨Z1761,(R (R Z5373 u90 90) u107 107),Z1761,Z1761⟩,⟨Z2685,(R Z6762 u116 116),Z2685,Z2685⟩⟩,⟨⟨Z289,(R (R Z3974 u12 12) u76 76),(R Z7562 u116 116),Z289⟩,⟨Z1126,(R (R (R Z4827 u12 12) u76 76) u96 96),Z1126,Z1126⟩,⟨Z1894,(R Z5587 u96 96),Z1894,Z1894⟩,⟨Z2908,(R Z6867 u116 116),Z2908,Z2908⟩⟩,⟨⟨Z459,(R Z4183 u84 84),Z7714,Z459⟩,⟨Z1349,Z4997,Z1349,Z1349⟩,⟨(R u121 Z2119 121),Z5694,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z6997,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨(R Z779 u12 12),(R Z4447 u96 96),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1553,(R Z5190 u84 84),Z1553,Z1553⟩,⟨(R u121 Z2541 121),Z6294,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3505,(R Z7186 u116 116),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3756,(R Z7451 u116 116),(R u65 Z66 65)⟩,⟨Z1041,(R (R (R Z4757 u12 12) u76 76) u84 84),Z1041,Z1041⟩,⟨(R Z1814 u103 103),(R Z5431 u96 96),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2761,Z6796,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4000 u12 12) u76 76) u96 96),Z7593,(R u7 Z315 7)⟩,⟨(R u71 Z1163 71),(R (R Z4846 u12 12) u76 76),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1954,(R (R Z5608 u96 96) u107 107),Z1954,Z1954⟩,⟨(R u121 Z2951 121),Z6893,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z517 u12 12),Z4247,Z7749,(R Z517 u12 12)⟩,⟨Z1386,(R (R (R Z5080 u84 84) u90 90) u109 109),Z1386,Z1386⟩,⟨Z2185,(R Z5766 u109 109),Z2185,Z2185⟩,⟨Z3353,(R Z7051 u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z853 65),Z4502,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1612,(R Z5242 u96 96),Z1612,Z1612⟩,⟨Z2596,Z6430,Z2596,Z2596⟩,⟨Z3550,Z7243,Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z160,Z3805,Z7491,Z160⟩,⟨Z1073,(R (R Z4778 u12 12) u76 76),Z1073,Z1073⟩,⟨Z1830,(R Z5482 u109 109),Z1830,Z1830⟩,⟨(R u126 Z2818 126),Z6814,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4035 u12 12) u76 76),(R Z7632 u116 116),(R u7 Z341 7)⟩,⟨Z1201,(R (R (R Z4873 u12 12) u76 76) u107 107),Z1201,Z1201⟩,⟨Z1975,(R (R Z5629 u96 96) u109 109),Z1975,Z1975⟩,⟨(R u57 Z3022 57),Z6923,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z650 u109 109),(R Z4303 u90 90),(R Z7780 u116 116),(R Z650 u109 109)⟩,⟨Z1407,(R (R (R Z5118 u84 84) u96 96) u107 107),Z1407,Z1407⟩,⟨(R u112 Z2279 112),Z5857,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3412,(R Z7080 u116 116),Z3412,Z3412⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z4616 u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u65 Z1701 65),(R Z5282 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2637,(R Z6682 u116 116),Z2637,Z2637⟩,⟨Z3609,(R Z7276 u116 116),Z3609,Z3609⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3632,Z7295,(R u1 Z4 1)⟩,⟨Z922,(R Z4644 u109 109),Z922,Z922⟩,⟨Z1713,Z5308,Z1713,Z1713⟩,⟨Z2657,Z6718,Z2657,Z2657⟩⟩,⟨⟨(R Z166 u12 12),Z3821,Z7501,(R Z166 u12 12)⟩,⟨Z1079,(R (R (R Z4784 u12 12) u76 76) u90 90),Z1079,Z1079⟩,⟨Z1835,(R Z5509 u96 96),Z1835,Z1835⟩,⟨Z2848,Z6822,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4043 u12 12) u76 76),(R Z7641 u116 116),(R u71 Z362 71)⟩,⟨Z1212,(R (R Z4892 u12 12) u76 76),Z1212,Z1212⟩,⟨(R u7 Z1990 7),(R Z5644 u96 96),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3046 121),Z6934,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z657,(R Z4319 u96 96),Z7799,Z657⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R Z5124 u84 84) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨Z2313,Z5869,Z2313,Z2313⟩,⟨Z3422,(R Z7105 u116 116),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3670,Z7346,(R u65 Z22 65)⟩,⟨Z971,Z4714,Z971,Z971⟩,⟨Z1750,(R (R Z5349 u90 90) u96 96),Z1750,Z1750⟩,⟨Z2674,Z6741,Z2674,Z2674⟩⟩,⟨⟨Z247,Z3863,(R Z7529 u116 116),Z247⟩,⟨Z1112,(R (R Z4809 u12 12) u76 76),Z1112,Z1112⟩,⟨Z1866,(R Z5533 u107 107),Z1866,Z1866⟩,⟨(R u64 Z2883 64),(R Z6846 u116 116),(R u64 Z2883 64),(R u64 Z2883 64)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4131 u84 84),Z7691,(R u65 Z415 65)⟩,⟨(R u121 Z1279 121),Z4976,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u112 Z2073 112),Z5670,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z3123 u116 116) u128 128),Z6965,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z701,(R Z4422 u96 96),(R Z7832 u116 116),Z701⟩,⟨Z1487,(R (R (R Z5157 u84 84) u107 107) u109 109),Z1487,Z1487⟩,⟨(R u112 (R u111 Z2487 111) 112),(R Z6094 u116 116),(R u112 (R u111 Z2487 111) 112),(R u112 (R u111 Z2487 111) 112)⟩,⟨Z3471,Z7159,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3719,(R Z7409 u116 116),(R u1 Z38 1)⟩,⟨Z987,(R (R Z4745 u12 12) u76 76),Z987,Z987⟩,⟨Z1767,(R (R Z5392 u90 90) u109 109),Z1767,Z1767⟩,⟨Z2691,Z6772,Z2691,Z2691⟩⟩,⟨⟨Z294,(R (R (R Z3980 u12 12) u76 76) u84 84),Z7571,Z294⟩,⟨(R u7 Z1135 7),(R (R (R Z4833 u12 12) u76 76) u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1922 u109 109),(R Z5593 u96 96),(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨(R Z2928 u128 128),Z6880,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z484,(R Z4203 u96 96),Z7734,Z484⟩,⟨Z1369,(R (R Z5060 u84 84) u96 96),Z1369,Z1369⟩,⟨(R (R Z2157 u46 46) u58 58),Z5700,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3318,(R Z7014 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R (R (R Z805 u76 76) u79 79) u96 96),(R Z4459 u96 96),(R (R (R Z805 u76 76) u79 79) u96 96),(R (R (R Z805 u76 76) u79 79) u96 96)⟩,⟨Z1574,(R Z5206 u90 90),Z1574,Z1574⟩,⟨(R u121 Z2550 121),Z6354,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3521,Z7197,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3780,Z7464,(R u65 Z71 65)⟩,⟨Z1051,(R (R (R Z4763 u12 12) u76 76) u84 84),Z1051,Z1051⟩,⟨Z1819,(R Z5437 u96 96),Z1819,Z1819⟩,⟨(R Z2770 u125 125),Z6802,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4011 u12 12) u76 76),Z7605,(R u71 Z321 71)⟩,⟨(R u71 Z1172 71),(R (R Z4857 u12 12) u76 76),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1960,(R Z5614 u96 96),Z1960,Z1960⟩,⟨(R u121 Z2957 121),(R Z6899 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u107 107),(R (R Z4263 u90 90) u96 96),(R Z7757 u116 116),(R (R (R Z544 u76 76) u79 79) u107 107)⟩,⟨Z1391,(R (R Z5094 u84 84) u109 109),Z1391,Z1391⟩,⟨(R Z2210 u47 47),(R (R Z5793 u107 107) u109 109),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3373,Z7060,Z3373,Z3373⟩⟩,⟨⟨Z873,Z4539,Z873,Z873⟩,⟨(R u64 Z1626 64),(R Z5249 u107 107),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2611,Z6550,Z2611,Z2611⟩,⟨Z3568,(R Z7255 u116 116),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3641,Z7300,(R u1 Z9 1)⟩,⟨Z938,Z4683,Z938,Z938⟩,⟨Z1726,(R Z5325 u90 90),Z1726,Z1726⟩,⟨(R Z2661 u116 116),Z6722,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3830,Z7512,(R (R Z191 u76 76) u84 84)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R (R Z4788 u12 12) u76 76) u90 90),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1839,(R Z5515 u96 96),Z1839,Z1839⟩,⟨Z2852,Z6831,Z2852,Z2852⟩⟩,⟨⟨(R u71 Z366 71),(R Z4071 u96 96),Z7661,(R u71 Z366 71)⟩,⟨(R Z1231 u84 84),(R (R Z4908 u84 84) u96 96),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2042,(R Z5650 u96 96),Z2042,Z2042⟩,⟨(R u121 Z3059 121),Z6939,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z679,Z4364,Z7807,Z679⟩,⟨Z1447,(R (R Z5130 u84 84) u109 109),Z1447,Z1447⟩,⟨(R (R Z2320 u46 46) u61 61),Z6010,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3428,Z7130,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3689,Z7358,(R u65 Z26 65)⟩,⟨Z975,Z4724,Z975,Z975⟩,⟨Z1754,(R (R Z5354 u90 90) u107 107),Z1754,Z1754⟩,⟨Z2678,Z6751,Z2678,Z2678⟩⟩,⟨⟨Z268,Z3875,(R Z7544 u116 116),Z268⟩,⟨Z1116,(R (R Z4816 u12 12) u76 76),Z1116,Z1116⟩,⟨(R Z1870 u116 116),Z5548,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u64 Z2887 64),Z6856,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4167 u84 84),Z7698,(R u65 Z424 65)⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z4982 u96 96) u107 107),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R Z2079 u103 103),(R Z5677 u107 107),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u126 Z3207 126),Z6983,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4428 u96 96),(R Z7848 u116 116),(R u7 Z707 7)⟩,⟨(R Z1497 u125 125),(R (R Z5170 u84 84) u109 109),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R u112 Z2506 112) u128 128),Z6138,(R (R u112 Z2506 112) u128 128),(R (R u112 Z2506 112) u128 128)⟩,⟨Z3489,(R Z7172 u116 116),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3732,Z7418,(R u1 Z42 1)⟩,⟨Z992,(R (R Z4749 u12 12) u76 76),Z992,Z992⟩,⟨Z1787,(R Z5405 u90 90),Z1787,Z1787⟩,⟨(R (R Z2741 u54 54) u61 61),Z6786,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z298,(R (R (R Z3988 u12 12) u76 76) u90 90),Z7582,Z298⟩,⟨(R u7 Z1143 7),(R (R Z4838 u12 12) u76 76),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1928,(R Z5598 u96 96),Z1928,Z1928⟩,⟨(R u57 Z2940 57),Z6886,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4231,Z7740,(R (R Z490 u76 76) u90 90)⟩,⟨Z1376,(R Z5068 u84 84),Z1376,Z1376⟩,⟨Z2164,Z5714,Z2164,Z2164⟩,⟨Z3323,(R Z7029 u116 116),Z3323,Z3323⟩⟩,⟨⟨(R u1 Z823 1),(R Z4464 u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1579 u63 63),Z5229,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2563,Z6378,Z2563,Z2563⟩,⟨Z3531,Z7217,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3789,Z7470,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1058,(R (R (R Z4768 u12 12) u76 76) u90 90),Z1058,Z1058⟩,⟨Z1823,(R Z5441 u96 96),Z1823,Z1823⟩,⟨(R u126 Z2806 126),Z6807,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z334,(R (R (R Z4018 u12 12) u76 76) u109 109),Z7612,Z334⟩,⟨Z1182,(R (R Z4863 u12 12) u76 76),Z1182,Z1182⟩,⟨Z1966,(R (R Z5620 u96 96) u107 107),Z1966,Z1966⟩,⟨(R (R u121 Z2964 121) u125 125),Z6907,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z618,(R Z4271 u90 90),(R Z7764 u116 116),Z618⟩,⟨Z1395,(R (R Z5107 u84 84) u109 109),Z1395,Z1395⟩,⟨Z2244,(R Z5823 u109 109),Z2244,Z2244⟩,⟨Z3380,Z7069,Z3380,Z3380⟩⟩,⟨⟨Z882,(R Z4559 u109 109),Z882,Z882⟩,⟨(R u1 Z1672 1),Z5256,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2620,Z6602,Z2620,Z2620⟩,⟨Z3589,(R Z7263 u116 116),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3647,Z7314,(R u1 Z14 1)⟩,⟨Z954,Z4696,Z954,Z954⟩,⟨Z1736,(R (R Z5340 u90 90) u96 96),Z1736,Z1736⟩,⟨Z2665,Z6732,Z2665,Z2665⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3839,(R Z7520 u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R (R Z4793 u12 12) u76 76) u90 90),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1849,(R Z5523 u107 107),Z1849,Z1849⟩,⟨Z2858,Z6835,Z2858,Z2858⟩⟩,⟨⟨(R u71 Z370 71),(R Z4091 u109 109),Z7669,(R u71 Z370 71)⟩,⟨Z1235,(R Z4924 u96 96),Z1235,Z1235⟩,⟨(R Z2055 u48 48),Z5660,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u64 Z3090 64),Z6948,(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨Z686,Z4384,Z7814,Z686⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5135 u84 84),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u126 (R u112 Z2390 112) 126),Z6042,(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,⟨Z3445,Z7140,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3696,(R Z7375 u116 116),(R u65 Z30 65)⟩,⟨Z979,(R (R Z4736 u12 12) u76 76),Z979,Z979⟩,⟨Z1758,(R Z5360 u90 90),Z1758,Z1758⟩,⟨Z2682,Z6757,Z2682,Z2682⟩⟩,⟨⟨Z284,(R Z3922 u96 96),(R Z7555 u116 116),Z284⟩,⟨Z1123,(R (R Z4823 u12 12) u76 76),Z1123,Z1123⟩,⟨Z1876,Z5578,Z1876,Z1876⟩,⟨Z2897,Z6863,Z2897,Z2897⟩⟩,⟨⟨(R u65 Z431 65),(R Z4176 u84 84),Z7708,(R u65 Z431 65)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z4988 u96 96),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u57 Z2095 57),(R Z5684 u109 109),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u127 (R u111 Z3254 111) 127),Z6994,(R u127 (R u111 Z3254 111) 127),(R u127 (R u111 Z3254 111) 127)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4436 u96 96) u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u126 Z1536 126),(R Z5184 u84 84),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u57 Z2518 57),Z6238,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3500,Z7181,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3738,Z7447,(R u65 Z63 65)⟩,⟨Z1030,(R (R (R Z4754 u12 12) u76 76) u84 84),Z1030,Z1030⟩,⟨Z1791,(R Z5413 u90 90),Z1791,Z1791⟩,⟨Z2755,Z6793,Z2755,Z2755⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z3996 u12 12) u76 76),Z7590,(R u7 Z308 7)⟩,⟨(R u7 Z1149 7),(R (R Z4843 u12 12) u76 76),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5604 u96 96),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u57 Z2947 57),Z6890,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z512,Z4243,Z7744,Z512⟩,⟨Z1381,(R (R (R Z5075 u84 84) u90 90) u96 96),Z1381,Z1381⟩,⟨Z2177,(R Z5758 u107 107),Z2177,Z2177⟩,⟨Z3341,Z7042,Z3341,Z3341⟩⟩,⟨⟨(R u65 Z847 65),(R Z4484 u109 109),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u127 Z1597 127),(R (R Z5238 u96 96) u107 107),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R Z2584 u58 58),Z6398,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3546,Z7232,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3800,(R Z7481 u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1067,(R (R Z4773 u12 12) u76 76),Z1067,Z1067⟩,⟨Z1827,Z5462,Z1827,Z1827⟩,⟨(R u126 Z2813 126),Z6811,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4030 u12 12) u76 76),Z7617,(R u7 Z338 7)⟩,⟨Z1197,(R (R (R Z4870 u12 12) u76 76) u107 107),Z1197,Z1197⟩,⟨Z1972,(R (R Z5626 u96 96) u109 109),Z1972,Z1972⟩,⟨Z3018,Z6919,Z3018,Z3018⟩⟩,⟨⟨Z631,(R Z4292 u90 90),(R Z7774 u116 116),Z631⟩,⟨Z1401,(R (R Z5115 u84 84) u96 96),Z1401,Z1401⟩,⟨(R (R Z2264 u12 12) u48 48),(R Z5835 u109 109),(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨Z3386,Z7074,Z3386,Z3386⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z4610 u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u65 Z1695 65),Z5274,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2632,Z6634,Z2632,Z2632⟩,⟨Z3595,(R Z7270 u116 116),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3661,Z7326,(R u1 Z18 1)⟩,⟨(R Z966 u84 84),Z4710,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1743,(R (R (R Z5344 u90 90) u96 96) u109 109),Z1743,Z1743⟩,⟨Z2670,Z6737,Z2670,Z2670⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3858,Z7524,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1106,(R (R (R Z4797 u12 12) u76 76) u90 90),Z1106,Z1106⟩,⟨Z1857,Z5528,Z1857,Z1857⟩,⟨(R u127 Z2866 127),Z6841,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4123 u84 84),Z7674,(R u1 Z392 1)⟩,⟨(R u57 Z1248 57),(R Z4950 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2069,Z5666,Z2069,Z2069⟩,⟨(R (R Z3118 u116 116) u128 128),Z6958,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z693,Z4408,Z7823,Z693⟩,⟨Z1476,(R (R Z5148 u84 84) u107 107),Z1476,Z1476⟩,⟨(R u112 (R u111 Z2481 111) 112),Z6070,(R u112 (R u111 Z2481 111) 112),(R u112 (R u111 Z2481 111) 112)⟩,⟨Z3451,Z7153,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3712,(R Z7390 u116 116),(R u65 Z34 65)⟩,⟨Z983,(R (R Z4740 u12 12) u76 76),Z983,Z983⟩,⟨Z1762,(R Z5379 u90 90),Z1762,Z1762⟩,⟨Z2686,Z6764,Z2686,Z2686⟩⟩,⟨⟨Z290,(R (R Z3975 u12 12) u76 76),(R Z7566 u116 116),Z290⟩,⟨Z1127,(R (R (R Z4828 u12 12) u76 76) u96 96),Z1127,Z1127⟩,⟨Z1895,(R Z5588 u96 96),Z1895,Z1895⟩,⟨Z2914,Z6868,Z2914,Z2914⟩⟩,⟨⟨(R Z461 u12 12),(R Z4184 u84 84),(R Z7716 u116 116),(R Z461 u12 12)⟩,⟨Z1352,Z4999,Z1352,Z1352⟩,⟨(R (R Z2131 u107 107) u109 109),Z5695,(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨(R u64 (R u62 Z3275 62) 64),(R Z6999 u116 116),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R (R Z780 u12 12) u48 48),(R Z4448 u96 96),(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨Z1554,(R (R Z5195 u90 90) u96 96),Z1554,Z1554⟩,⟨(R u121 Z2542 121),Z6310,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3506,Z7190,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3763,Z7452,(R u65 Z67 65)⟩,⟨Z1044,(R (R (R Z4758 u12 12) u76 76) u84 84),Z1044,Z1044⟩,⟨(R Z1815 u107 107),(R Z5432 u96 96),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2764,Z6798,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4002 u12 12) u76 76),(R Z7595 u116 116),(R u7 Z316 7)⟩,⟨(R u71 Z1165 71),(R (R Z4847 u12 12) u76 76),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1955,(R (R Z5609 u96 96) u109 109),Z1955,Z1955⟩,⟨(R u121 Z2952 121),Z6894,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z518 u12 12),Z4248,Z7750,(R Z518 u12 12)⟩,⟨Z1387,(R (R Z5082 u84 84) u90 90),Z1387,Z1387⟩,⟨Z2186,Z5777,Z2186,Z2186⟩,⟨Z3355,Z7055,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z854 65),Z4506,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1614,(R Z5243 u96 96),Z1614,Z1614⟩,⟨Z2605,Z6474,Z2605,Z2605⟩,⟨Z3551,(R Z7246 u116 116),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3806,Z7494,(R Z162 u12 12)⟩,⟨Z1074,(R (R Z4779 u12 12) u76 76),Z1074,Z1074⟩,⟨Z1831,(R Z5485 u109 109),Z1831,Z1831⟩,⟨Z2821,(R Z6816 u116 116),Z2821,Z2821⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4038 u12 12) u76 76),Z7633,(R u7 Z342 7)⟩,⟨Z1203,(R (R (R Z4874 u12 12) u76 76) u107 107),Z1203,Z1203⟩,⟨Z1976,(R (R Z5630 u96 96) u109 109),Z1976,Z1976⟩,⟨(R u57 Z3032 57),Z6924,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R Z4306 u90 90),Z7783,(R (R Z651 u79 79) u109 109)⟩,⟨Z1409,(R (R (R Z5119 u84 84) u96 96) u109 109),Z1409,Z1409⟩,⟨(R u112 Z2280 112),Z5858,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3413,Z7085,Z3413,Z3413⟩⟩,⟨⟨(R Z915 u90 90),(R Z4627 u109 109),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u65 Z1703 65),(R Z5283 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2651,Z6713,Z2651,Z2651⟩,⟨Z3610,(R Z7281 u116 116),Z3610,Z3610⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3633,Z7297,(R u1 Z5 1)⟩,⟨Z926,Z4676,Z926,Z926⟩,⟨Z1714,Z5310,Z1714,Z1714⟩,⟨Z2658,Z6719,Z2658,Z2658⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3823,Z7502,(R (R Z188 u76 76) u84 84)⟩,⟨Z1082,(R (R (R Z4785 u12 12) u76 76) u90 90),Z1082,Z1082⟩,⟨Z1836,(R Z5510 u96 96),Z1836,Z1836⟩,⟨(R Z2849 u63 63),Z6823,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4044 u12 12) u76 76),Z7646,(R u71 Z363 71)⟩,⟨Z1224,(R (R Z4896 u12 12) u76 76),Z1224,Z1224⟩,⟨(R u7 Z1993 7),(R Z5645 u96 96),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3048 121),Z6936,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z663,(R Z4339 u109 109),(R Z7801 u116 116),Z663⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5125 u84 84) u96 96),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),Z5990,(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,⟨Z3424,(R Z7116 u116 116),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3671,Z7355,(R u65 Z23 65)⟩,⟨Z972,Z4715,Z972,Z972⟩,⟨Z1751,(R (R Z5350 u90 90) u96 96),Z1751,Z1751⟩,⟨Z2675,Z6743,Z2675,Z2675⟩⟩,⟨⟨Z265,Z3864,Z7530,Z265⟩,⟨Z1113,(R (R Z4811 u12 12) u76 76),Z1113,Z1113⟩,⟨(R Z1867 u116 116),Z5539,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2884,Z6849,Z2884,Z2884⟩⟩,⟨⟨(R u65 Z418 65),(R Z4136 u84 84),Z7693,(R u65 Z418 65)⟩,⟨(R u121 Z1280 121),(R Z4979 u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u112 Z2074 112),(R (R Z5672 u107 107) u109 109),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u126 Z3204 126),Z6971,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z702,(R Z4423 u96 96),(R Z7835 u116 116),Z702⟩,⟨Z1490,(R (R Z5163 u84 84) u107 107),Z1490,Z1490⟩,⟨(R u112 (R u111 Z2489 111) 112),Z6098,(R u112 (R u111 Z2489 111) 112),(R u112 (R u111 Z2489 111) 112)⟩,⟨Z3472,Z7163,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3722,Z7413,(R u1 Z39 1)⟩,⟨Z988,(R (R Z4746 u12 12) u76 76),Z988,Z988⟩,⟨Z1770,(R (R Z5394 u90 90) u109 109),Z1770,Z1770⟩,⟨Z2719,Z6780,Z2719,Z2719⟩⟩,⟨⟨Z295,(R (R Z3982 u12 12) u76 76),Z7577,Z295⟩,⟨(R u7 Z1137 7),(R (R (R Z4834 u12 12) u76 76) u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z1923 u103 103) u109 109),(R Z5594 u96 96),(R (R Z1923 u103 103) u109 109),(R (R Z1923 u103 103) u109 109)⟩,⟨(R (R Z2929 u116 116) u128 128),(R Z6883 u116 116),(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4204 u96 96),Z7735,(R (R Z487 u76 76) u90 90)⟩,⟨Z1372,(R Z5063 u84 84),Z1372,Z1372⟩,⟨(R (R Z2159 u46 46) u58 58),Z5702,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3319,Z7017,Z3319,Z3319⟩⟩,⟨⟨Z811,(R Z4460 u96 96),Z811,Z811⟩,⟨(R Z1576 u63 63),(R Z5209 u96 96),(R Z1576 u63 63),(R Z1576 u63 63)⟩,⟨(R u121 Z2551 121),Z6362,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3524,Z7204,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z88,Z3782,(R Z7466 u116 116),Z88⟩,⟨Z1053,(R (R (R Z4764 u12 12) u76 76) u84 84),Z1053,Z1053⟩,⟨Z1820,(R Z5438 u96 96),Z1820,Z1820⟩,⟨(R Z2771 u125 125),(R Z6804 u116 116),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4012 u12 12) u76 76),Z7607,(R u71 Z325 71)⟩,⟨(R u71 Z1174 71),(R (R (R Z4859 u12 12) u76 76) u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1962,(R Z5615 u96 96),Z1962,Z1962⟩,⟨(R u121 Z2961 121),Z6900,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z599,(R (R Z4264 u90 90) u96 96),Z7758,Z599⟩,⟨Z1392,(R Z5098 u84 84),Z1392,Z1392⟩,⟨(R Z2211 u47 47),(R (R Z5794 u107 107) u109 109),(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨Z3375,Z7061,Z3375,Z3375⟩⟩,⟨⟨Z875,Z4543,Z875,Z875⟩,⟨Z1659,(R Z5250 u109 109),Z1659,Z1659⟩,⟨(R Z2612 u116 116),Z6554,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3569,Z7258,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3642,Z7302,(R u1 Z11 1)⟩,⟨Z940,Z4687,Z940,Z940⟩,⟨Z1729,(R (R Z5327 u90 90) u96 96),Z1729,Z1729⟩,⟨(R Z2662 u116 116),Z6724,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3833,Z7513,(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1099 u54 54),(R (R (R Z4789 u12 12) u76 76) u90 90),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z1845,(R Z5517 u96 96),Z1845,Z1845⟩,⟨(R u127 Z2853 127),Z6832,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4072 u96 96),Z7663,(R u71 Z367 71)⟩,⟨(R Z1232 u96 96),(R Z4909 u84 84),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R Z2052 u48 48),Z5653,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z3071,Z6941,Z3071,Z3071⟩⟩,⟨⟨Z680,(R Z4371 u96 96),Z7808,Z680⟩,⟨Z1459,(R Z5132 u84 84),Z1459,Z1459⟩,⟨(R (R Z2321 u47 47) u61 61),Z6014,(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,⟨Z3430,Z7131,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3690,(R Z7360 u116 116),(R u65 Z27 65)⟩,⟨Z976,(R (R (R Z4733 u12 12) u76 76) u84 84),Z976,Z976⟩,⟨Z1755,(R (R Z5355 u90 90) u109 109),Z1755,Z1755⟩,⟨Z2679,Z6754,Z2679,Z2679⟩⟩,⟨⟨Z269,Z3881,Z7547,Z269⟩,⟨Z1118,(R (R (R Z4817 u12 12) u76 76) u107 107),Z1118,Z1118⟩,⟨Z1871,(R Z5556 u107 107),Z1871,Z1871⟩,⟨Z2888,Z6858,Z2888,Z2888⟩⟩,⟨⟨(R u65 Z427 65),(R Z4168 u84 84),Z7705,(R u65 Z427 65)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z4985 u96 96),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2083,(R Z5681 u109 109),Z2083,Z2083⟩,⟨(R u126 Z3208 126),Z6986,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4430 u96 96),(R Z7851 u116 116),(R u7 Z710 7)⟩,⟨(R Z1498 u125 125),(R Z5178 u84 84),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2507,Z6150,Z2507,Z2507⟩,⟨Z3491,Z7173,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3733,Z7427,(R u1 Z44 1)⟩,⟨Z1023,(R (R (R Z4751 u12 12) u76 76) u84 84),Z1023,Z1023⟩,⟨Z1788,(R Z5406 u90 90),Z1788,Z1788⟩,⟨(R (R Z2743 u54 54) u61 61),Z6788,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z3991 u12 12) u76 76),(R Z7586 u116 116),(R u7 Z304 7)⟩,⟨(R u7 Z1145 7),(R (R Z4839 u12 12) u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1931,(R (R Z5600 u96 96) u109 109),Z1931,Z1931⟩,⟨(R u57 Z2941 57),Z6887,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z491 u90 90),Z4232,Z7741,(R Z491 u90 90)⟩,⟨Z1377,(R Z5070 u84 84),Z1377,Z1377⟩,⟨Z2166,(R Z5723 u107 107),Z2166,Z2166⟩,⟨Z3326,(R Z7032 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z840 65),Z4473,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1590,(R Z5235 u96 96),Z1590,Z1590⟩,⟨Z2576,Z6382,Z2576,Z2576⟩,⟨Z3533,Z7218,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3793,(R Z7472 u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1060,(R (R Z4770 u12 12) u76 76),Z1060,Z1060⟩,⟨Z1824,Z5444,Z1824,Z1824⟩,⟨(R u126 Z2807 126),Z6808,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4019 u12 12) u76 76) u109 109),Z7613,(R u7 Z335 7)⟩,⟨Z1193,(R (R Z4864 u12 12) u76 76),Z1193,Z1193⟩,⟨Z1968,(R (R Z5621 u96 96) u107 107),Z1968,Z1968⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6912,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z620,(R Z4275 u90 90),Z7765,Z620⟩,⟨Z1396,(R Z5110 u84 84),Z1396,Z1396⟩,⟨Z2245,(R Z5830 u109 109),Z2245,Z2245⟩,⟨Z3382,Z7070,Z3382,Z3382⟩⟩,⟨⟨Z887,Z4580,Z887,Z887⟩,⟨(R u65 Z1689 65),Z5265,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2623,Z6610,Z2623,Z2623⟩,⟨Z3591,Z7265,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3649,Z7322,(R u1 Z15 1)⟩,⟨Z958,Z4698,Z958,Z958⟩,⟨Z1738,(R (R Z5341 u90 90) u96 96),Z1738,Z1738⟩,⟨Z2667,Z6733,Z2667,Z2667⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3840,Z7521,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1103,(R (R (R Z4794 u12 12) u76 76) u90 90),Z1103,Z1103⟩,⟨Z1851,(R Z5524 u109 109),Z1851,Z1851⟩,⟨(R u127 Z2860 127),(R Z6837 u116 116),(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨Z386,Z4100,(R Z7671 u116 116),Z386⟩,⟨(R u57 Z1239 57),Z4926,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2056 u48 48),Z5661,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨Z3091,Z6949,Z3091,Z3091⟩⟩,⟨⟨Z689,(R Z4391 u109 109),(R Z7817 u116 116),Z689⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5136 u84 84),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 Z2391 126),Z6046,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3446,Z7146,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3707,Z7377,(R u65 Z31 65)⟩,⟨Z980,(R (R Z4737 u12 12) u76 76),Z980,Z980⟩,⟨Z1759,(R Z5361 u90 90),Z1759,Z1759⟩,⟨Z2683,Z6759,Z2683,Z2683⟩⟩,⟨⟨Z287,Z3931,Z7557,Z287⟩,⟨Z1124,(R (R Z4824 u12 12) u76 76),Z1124,Z1124⟩,⟨Z1879,Z5582,Z1879,Z1879⟩,⟨(R u64 Z2898 64),Z6864,(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨Z436,(R Z4177 u84 84),(R Z7710 u116 116),Z436⟩,⟨Z1341,Z4992,Z1341,Z1341⟩,⟨(R u57 Z2099 57),(R Z5685 u109 109),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u127 (R u111 Z3256 111) 127),Z6995,(R u127 (R u111 Z3256 111) 127),(R u127 (R u111 Z3256 111) 127)⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4439 u96 96) u109 109),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u126 Z1546 126),(R Z5185 u84 84),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2535 121),Z6254,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3501,Z7182,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3739,Z7448,(R u65 Z64 65)⟩,⟨Z1032,(R (R (R (R Z4755 u12 12) u76 76) u84 84) u96 96),Z1032,Z1032⟩,⟨Z1794,(R Z5415 u90 90),Z1794,Z1794⟩,⟨Z2757,Z6794,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z310 7),(R (R (R Z3998 u12 12) u76 76) u96 96),Z7591,(R u7 Z310 7)⟩,⟨(R u71 Z1158 71),(R (R Z4844 u12 12) u76 76),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5605 u96 96),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6891,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z514 u12 12),Z4244,(R Z7746 u116 116),(R Z514 u12 12)⟩,⟨Z1384,(R (R Z5076 u84 84) u90 90),Z1384,Z1384⟩,⟨Z2180,(R Z5759 u107 107),Z2180,Z2180⟩,⟨Z3351,Z7047,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z849 65),Z4492,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1600 u79 79) u96 96),(R (R Z5239 u96 96) u109 109),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6410,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3547,(R Z7236 u116 116),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3801,(R Z7484 u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1070,(R (R Z4774 u12 12) u76 76),Z1070,Z1070⟩,⟨Z1828,Z5470,Z1828,Z1828⟩,⟨(R u126 Z2815 126),Z6812,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4031 u12 12) u76 76),Z7622,(R u7 Z339 7)⟩,⟨Z1198,(R (R (R Z4871 u12 12) u76 76) u107 107),Z1198,Z1198⟩,⟨Z1973,(R (R Z5627 u96 96) u109 109),Z1973,Z1973⟩,⟨(R u57 Z3020 57),Z6920,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z647 u79 79) u109 109),(R Z4299 u90 90),Z7777,(R (R Z647 u79 79) u109 109)⟩,⟨Z1403,(R (R Z5116 u84 84) u96 96),Z1403,Z1403⟩,⟨(R Z2266 u12 12),Z5854,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3388,Z7075,Z3388,Z3388⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z4614 u107 107),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u65 Z1698 65),Z5275,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2634,Z6638,Z2634,Z2634⟩,⟨Z3596,Z7273,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3663,Z7336,(R u65 Z19 65)⟩,⟨(R Z967 u84 84),Z4711,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1744,(R (R Z5346 u90 90) u96 96),Z1744,Z1744⟩,⟨Z2671,Z6738,Z2671,Z2671⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3859,Z7525,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1107,(R (R (R Z4800 u12 12) u76 76) u96 96),Z1107,Z1107⟩,⟨Z1859,Z5529,Z1859,Z1859⟩,⟨(R u127 Z2869 127),Z6842,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4124 u84 84),(R Z7676 u116 116),(R u1 Z395 1)⟩,⟨(R u121 Z1274 121),(R Z4953 u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u112 Z2070 112),Z5667,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z3119 u116 116) u128 128),Z6961,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z695,Z4412,(R Z7825 u116 116),Z695⟩,⟨Z1481,(R Z5152 u84 84),Z1481,Z1481⟩,⟨(R u112 (R u111 Z2482 111) 112),Z6074,(R u112 (R u111 Z2482 111) 112),(R u112 (R u111 Z2482 111) 112)⟩,⟨Z3454,Z7154,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z35,Z3713,(R Z7393 u116 116),Z35⟩,⟨Z984,(R (R Z4741 u12 12) u76 76),Z984,Z984⟩,⟨Z1763,(R Z5380 u90 90),Z1763,Z1763⟩,⟨Z2687,Z6766,Z2687,Z2687⟩⟩,⟨⟨Z291,(R (R Z3976 u12 12) u76 76),Z7567,Z291⟩,⟨Z1128,(R (R (R (R Z4829 u12 12) u76 76) u96 96) u107 107),Z1128,Z1128⟩,⟨Z1903,(R (R Z5589 u96 96) u107 107),Z1903,Z1903⟩,⟨Z2920,Z6874,Z2920,Z2920⟩⟩,⟨⟨(R Z462 u12 12),(R Z4191 u90 90),(R Z7725 u116 116),(R Z462 u12 12)⟩,⟨Z1358,Z5000,Z1358,Z1358⟩,⟨Z2136,Z5696,Z2136,Z2136⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7000,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R (R Z783 u12 12) u48 48),(R Z4454 u96 96),(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨Z1555,(R Z5196 u90 90),Z1555,Z1555⟩,⟨(R u121 Z2544 121),Z6318,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3509,Z7191,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3775,Z7454,(R u65 Z68 65)⟩,⟨Z1046,(R (R (R (R Z4759 u12 12) u76 76) u84 84) u107 107),Z1046,Z1046⟩,⟨(R (R Z1816 u103 103) u107 107),(R Z5433 u96 96),(R (R Z1816 u103 103) u107 107),(R (R Z1816 u103 103) u107 107)⟩,⟨(R Z2766 u125 125),Z6799,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4004 u12 12) u76 76),Z7596,(R u7 Z317 7)⟩,⟨(R u71 Z1167 71),(R (R Z4849 u12 12) u76 76),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1956,(R Z5611 u96 96),Z1956,Z1956⟩,⟨(R u121 Z2953 121),Z6895,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z519,(R Z4254 u90 90),(R Z7752 u116 116),Z519⟩,⟨Z1388,(R (R Z5085 u84 84) u90 90),Z1388,Z1388⟩,⟨Z2187,Z5780,Z2187,Z2187⟩,⟨Z3357,Z7056,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z856 65),Z4507,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u64 Z1615 64),(R Z5244 u96 96),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R Z2607 u116 116),Z6538,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3563,Z7250,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3808,Z7495,(R Z163 u12 12)⟩,⟨Z1075,(R (R Z4780 u12 12) u76 76),Z1075,Z1075⟩,⟨Z1832,(R Z5486 u109 109),Z1832,Z1832⟩,⟨Z2825,Z6817,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4039 u12 12) u76 76),Z7634,(R u7 Z343 7)⟩,⟨Z1205,(R (R (R Z4877 u12 12) u76 76) u109 109),Z1205,Z1205⟩,⟨(R u7 Z1981 7),(R Z5638 u96 96),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3033 57),Z6925,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z652,(R Z4307 u90 90),(R Z7789 u116 116),Z652⟩,⟨Z1412,(R (R Z5121 u84 84) u96 96),Z1412,Z1412⟩,⟨Z2282,Z5860,Z2282,Z2282⟩,⟨Z3415,(R Z7093 u116 116),Z3415,Z3415⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z4635 u109 109),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u65 Z1704 65),(R Z5287 u109 109),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2652,Z6715,Z2652,Z2652⟩,⟨Z3611,(R Z7285 u116 116),Z3611,Z3611⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3635,Z7298,(R u1 Z6 1)⟩,⟨Z928,Z4679,Z928,Z928⟩,⟨Z1723,(R (R Z5314 u90 90) u96 96),Z1723,Z1723⟩,⟨Z2659,Z6720,Z2659,Z2659⟩⟩,⟨⟨(R Z189 u76 76),Z3824,Z7506,(R Z189 u76 76)⟩,⟨Z1088,(R (R (R (R Z4786 u12 12) u76 76) u90 90) u96 96),Z1088,Z1088⟩,⟨Z1837,(R Z5511 u96 96),Z1837,Z1837⟩,⟨(R Z2850 u63 63),Z6829,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4052 u84 84),Z7648,(R u71 Z364 71)⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R Z4899 u12 12) u76 76),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u7 Z1996 7),(R Z5647 u96 96),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z6937,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4358,Z7803,(R (R Z677 u30 30) u46 46)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R Z5128 u84 84),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),Z5998,(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,⟨Z3425,Z7123,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3675,Z7356,(R u65 Z24 65)⟩,⟨Z973,Z4716,Z973,Z973⟩,⟨Z1752,(R Z5352 u90 90),Z1752,Z1752⟩,⟨Z2676,Z6744,Z2676,Z2676⟩⟩,⟨⟨Z266,Z3866,Z7539,Z266⟩,⟨Z1114,(R (R (R Z4813 u12 12) u76 76) u96 96),Z1114,Z1114⟩,⟨(R Z1868 u116 116),Z5540,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2885,Z6850,Z2885,Z2885⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4139 u84 84) u96 96),(R Z7695 u116 116),(R u65 Z421 65)⟩,⟨(R Z1282 u90 90),(R Z4980 u96 96),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2075,(R Z5674 u107 107),Z2075,Z2075⟩,⟨(R u126 Z3205 126),Z6976,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z703,(R Z4424 u96 96),(R Z7838 u116 116),Z703⟩,⟨(R Z1495 u125 125),(R (R Z5166 u84 84) u109 109),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u112 Z2491 112),Z6114,(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨Z3475,(R Z7165 u116 116),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3725,Z7416,(R u1 Z40 1)⟩,⟨Z989,(R (R Z4747 u12 12) u76 76),Z989,Z989⟩,⟨Z1771,(R (R Z5395 u90 90) u109 109),Z1771,Z1771⟩,⟨Z2735,Z6782,Z2735,Z2735⟩⟩,⟨⟨Z296,(R (R Z3983 u12 12) u76 76),Z7578,Z296⟩,⟨(R u7 Z1139 7),(R (R (R Z4835 u12 12) u76 76) u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1924,(R Z5595 u96 96),Z1924,Z1924⟩,⟨(R (R Z2930 u116 116) u128 128),Z6884,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨(R Z488 u76 76),Z4206,Z7737,(R Z488 u76 76)⟩,⟨Z1373,(R (R Z5065 u84 84) u109 109),Z1373,Z1373⟩,⟨(R (R Z2161 u46 46) u58 58),Z5703,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3321,(R Z7020 u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u1 Z814 1),(R Z4462 u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1577 u63 63),Z5220,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2556,Z6370,Z2556,Z2556⟩,⟨Z3525,Z7205,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3783,Z7468,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1054,(R (R (R Z4765 u12 12) u76 76) u84 84),Z1054,Z1054⟩,⟨Z1821,(R Z5439 u96 96),Z1821,Z1821⟩,⟨(R u126 Z2800 126),Z6805,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4014 u12 12) u76 76) u107 107),Z7608,(R u71 Z328 71)⟩,⟨(R u71 Z1175 71),(R (R (R Z4860 u12 12) u76 76) u109 109),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1963,(R (R (R Z5617 u96 96) u107 107) u109 109),Z1963,Z1963⟩,⟨(R u121 Z2962 121),Z6902,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z609,(R Z4266 u90 90),Z7759,Z609⟩,⟨Z1393,(R (R Z5102 u84 84) u96 96),Z1393,Z1393⟩,⟨(R Z2212 u47 47),(R Z5812 u107 107),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3376,Z7062,Z3376,Z3376⟩⟩,⟨⟨Z877,Z4547,Z877,Z877⟩,⟨(R u1 Z1663 1),Z5252,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2613,(R Z6562 u116 116),Z2613,Z2613⟩,⟨Z3570,Z7259,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3644,Z7309,(R u1 Z12 1)⟩,⟨Z942,Z4688,Z942,Z942⟩,⟨Z1734,(R Z5337 u90 90),Z1734,Z1734⟩,⟨(R Z2663 u116 116),Z6726,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3835,Z7515,(R (R Z193 u76 76) u84 84)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R (R (R Z4790 u12 12) u76 76) u90 90) u107 107),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1846,(R Z5518 u96 96),Z1846,Z1846⟩,⟨Z2855,Z6833,Z2855,Z2855⟩⟩,⟨⟨(R u71 Z368 71),Z4076,(R Z7665 u116 116),(R u71 Z368 71)⟩,⟨(R (R Z1233 u84 84) u96 96),(R Z4916 u84 84),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨Z2053,(R Z5654 u107 107),Z2053,Z2053⟩,⟨(R u64 Z3088 64),Z6946,(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨Z683,(R Z4372 u96 96),(R Z7810 u116 116),Z683⟩,⟨Z1461,(R Z5133 u84 84),Z1461,Z1461⟩,⟨(R u126 (R u112 Z2386 112) 126),(R Z6022 u116 116),(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,⟨Z3441,Z7132,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3691,Z7370,(R u65 Z28 65)⟩,⟨Z977,(R (R Z4734 u12 12) u76 76),Z977,Z977⟩,⟨Z1756,(R Z5357 u90 90),Z1756,Z1756⟩,⟨Z2680,Z6755,Z2680,Z2680⟩⟩,⟨⟨Z270,(R (R Z3895 u12 12) u76 76),Z7548,Z270⟩,⟨Z1119,(R (R Z4820 u12 12) u76 76),Z1119,Z1119⟩,⟨Z1873,(R Z5557 u107 107),Z1873,Z1873⟩,⟨(R u64 Z2895 64),Z6859,(R u64 Z2895 64),(R u64 Z2895 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4170 u84 84),Z7706,(R u65 Z428 65)⟩,⟨(R Z1312 u58 58),(R Z4986 u96 96),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u57 Z2086 57),(R Z5682 u109 109),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3209 126),(R Z6990 u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4431 u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1499 u125 125),(R Z5180 u84 84),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u57 Z2509 57),Z6194,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3495,Z7177,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3735,Z7428,(R u1 Z45 1)⟩,⟨Z1025,(R (R (R (R Z4752 u12 12) u76 76) u84 84) u90 90),Z1025,Z1025⟩,⟨Z1789,(R Z5409 u90 90),Z1789,Z1789⟩,⟨(R (R Z2744 u54 54) u61 61),Z6789,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z3994 u12 12) u76 76),Z7588,(R u7 Z305 7)⟩,⟨(R u7 Z1146 7),(R (R (R Z4840 u12 12) u76 76) u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1937,(R Z5602 u96 96),Z1937,Z1937⟩,⟨(R u57 Z2945 57),Z6888,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4239,Z7742,(R (R Z492 u76 76) u90 90)⟩,⟨Z1378,(R Z5071 u84 84),Z1378,Z1378⟩,⟨Z2171,(R Z5730 u109 109),Z2171,Z2171⟩,⟨Z3328,Z7037,Z3328,Z3328⟩⟩,⟨⟨(R u65 Z843 65),Z4476,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u127 Z1592 127),(R Z5236 u96 96),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6386,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3534,Z7220,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3795,Z7474,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1062,(R (R (R Z4771 u12 12) u76 76) u96 96),Z1062,Z1062⟩,⟨Z1825,Z5448,Z1825,Z1825⟩,⟨(R u126 Z2809 126),Z6809,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4026 u12 12) u76 76),Z7614,(R u7 Z336 7)⟩,⟨Z1194,(R (R Z4865 u12 12) u76 76),Z1194,Z1194⟩,⟨Z1969,(R (R Z5622 u96 96) u107 107),Z1969,Z1969⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6915 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z621,(R (R Z4283 u90 90) u109 109),(R Z7768 u116 116),Z621⟩,⟨Z1398,(R Z5111 u84 84),Z1398,Z1398⟩,⟨Z2250,(R Z5832 u109 109),Z2250,Z2250⟩,⟨Z3384,Z7072,Z3384,Z3384⟩⟩,⟨⟨Z897,Z4583,Z897,Z897⟩,⟨(R u65 Z1692 65),Z5266,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2625,Z6614,Z2625,Z2625⟩,⟨Z3593,Z7267,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3651,Z7323,(R u1 Z16 1)⟩,⟨Z961,Z4700,Z961,Z961⟩,⟨Z1740,(R (R Z5342 u90 90) u96 96),Z1740,Z1740⟩,⟨Z2668,Z6735,Z2668,Z2668⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3841,Z7522,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1104,(R (R (R Z4795 u12 12) u76 76) u90 90),Z1104,Z1104⟩,⟨Z1853,Z5526,Z1853,Z1853⟩,⟨(R u127 Z2862 127),Z6838,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z387,Z4104,Z7672,Z387⟩,⟨(R u57 Z1242 57),Z4935,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u112 Z2067 112),(R Z5663 u107 107),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z3095 u58 58),Z6953,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨Z690,Z4400,(R Z7821 u116 116),Z690⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5143 u84 84),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u126 Z2393 126),Z6054,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3447,Z7147,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3708,Z7378,(R u65 Z32 65)⟩,⟨Z981,(R (R (R Z4738 u12 12) u76 76) u96 96),Z981,Z981⟩,⟨Z1760,(R Z5371 u90 90),Z1760,Z1760⟩,⟨Z2684,Z6760,Z2684,Z2684⟩⟩,⟨⟨Z288,Z3966,(R Z7559 u116 116),Z288⟩,⟨Z1125,(R (R (R Z4826 u12 12) u76 76) u96 96),Z1125,Z1125⟩,⟨Z1893,Z5584,Z1893,Z1893⟩,⟨Z2907,Z6865,Z2907,Z2907⟩⟩,⟨⟨Z440,(R Z4179 u84 84),Z7713,Z440⟩,⟨Z1346,Z4996,Z1346,Z1346⟩,⟨(R u121 Z2117 121),Z5693,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u127 (R u111 Z3257 111) 127),Z6996,(R u127 (R u111 Z3257 111) 127),(R u127 (R u111 Z3257 111) 127)⟩⟩,⟨⟨Z758,(R (R Z4440 u96 96) u109 109),Z758,Z758⟩,⟨(R (R Z1547 u90 90) u96 96),(R Z5188 u84 84),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u121 Z2538 121),Z6266,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3503,Z7183,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3741,Z7449,(R u65 Z65 65)⟩,⟨Z1038,(R (R (R Z4756 u12 12) u76 76) u84 84),Z1038,Z1038⟩,⟨(R (R Z1813 u103 103) u107 107),Z5426,(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,⟨Z2758,Z6795,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z3999 u12 12) u76 76) u96 96),Z7592,(R u7 Z314 7)⟩,⟨(R u71 Z1161 71),(R (R Z4845 u12 12) u76 76),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1951,(R Z5606 u96 96),Z1951,Z1951⟩,⟨(R u121 Z2949 121),Z6892,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z515 u12 12),Z4246,Z7748,(R Z515 u12 12)⟩,⟨Z1385,(R (R (R Z5079 u84 84) u90 90) u107 107),Z1385,Z1385⟩,⟨Z2183,(R Z5765 u109 109),Z2183,Z2183⟩,⟨Z3352,Z7048,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z851 65),Z4496,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1611,(R Z5241 u96 96),Z1611,Z1611⟩,⟨(R (R Z2586 u54 54) u58 58),Z6422,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3548,Z7241,Z3548,Z3548⟩⟩⟩,⟨⟨⟨Z141,Z3803,Z7490,Z141⟩,⟨Z1072,(R (R (R Z4775 u12 12) u76 76) u107 107),Z1072,Z1072⟩,⟨Z1829,Z5471,Z1829,Z1829⟩,⟨(R u126 Z2816 126),Z6813,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4032 u12 12) u76 76),(R Z7628 u116 116),(R u7 Z340 7)⟩,⟨Z1200,(R (R (R Z4872 u12 12) u76 76) u107 107),Z1200,Z1200⟩,⟨Z1974,(R (R Z5628 u96 96) u109 109),Z1974,Z1974⟩,⟨(R u57 Z3021 57),Z6922,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R Z649 u79 79) u109 109),(R Z4302 u90 90),Z7778,(R (R Z649 u79 79) u109 109)⟩,⟨Z1405,(R (R Z5117 u84 84) u96 96),Z1405,Z1405⟩,⟨(R (R Z2268 u12 12) u48 48),Z5855,(R (R Z2268 u12 12) u48 48),(R (R Z2268 u12 12) u48 48)⟩,⟨Z3390,Z7077,Z3390,Z3390⟩⟩,⟨⟨(R Z913 u84 84),(R Z4615 u107 107),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u65 Z1700 65),(R (R Z5277 u107 107) u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2635,(R Z6646 u116 116),Z2635,Z2635⟩,⟨Z3608,Z7274,Z3608,Z3608⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3665,Z7337,(R u65 Z20 65)⟩,⟨(R Z968 u84 84),Z4712,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1746,(R (R Z5347 u90 90) u96 96),Z1746,Z1746⟩,⟨Z2672,Z6739,Z2672,Z2672⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3861,Z7526,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1108,(R (R Z4801 u12 12) u76 76),Z1108,Z1108⟩,⟨Z1862,Z5530,Z1862,Z1862⟩,⟨(R Z2874 u103 103),Z6843,(R Z2874 u103 103),(R Z2874 u103 103)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4127 u84 84) u90 90),(R Z7680 u116 116),(R u1 Z396 1)⟩,⟨(R u121 Z1276 121),(R Z4966 u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u112 Z2071 112),Z5668,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z3120 u128 128),Z6962,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z699,Z4415,(R Z7828 u116 116),Z699⟩,⟨Z1484,(R Z5154 u84 84),Z1484,Z1484⟩,⟨(R u112 (R u111 Z2484 111) 112),Z6078,(R u112 (R u111 Z2484 111) 112),(R u112 (R u111 Z2484 111) 112)⟩,⟨Z3469,(R Z7156 u116 116),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3715,Z7401,(R u1 Z36 1)⟩,⟨Z985,(R (R (R Z4742 u12 12) u76 76) u107 107),Z985,Z985⟩,⟨Z1764,(R (R Z5388 u90 90) u107 107),Z1764,Z1764⟩,⟨Z2689,Z6769,Z2689,Z2689⟩⟩,⟨⟨Z292,(R (R (R Z3978 u12 12) u76 76) u84 84),Z7568,Z292⟩,⟨Z1129,(R (R (R (R Z4830 u12 12) u76 76) u96 96) u109 109),Z1129,Z1129⟩,⟨(R (R Z1919 u103 103) u109 109),(R (R Z5590 u96 96) u109 109),(R (R Z1919 u103 103) u109 109),(R (R Z1919 u103 103) u109 109)⟩,⟨(R (R Z2925 u116 116) u128 128),(R Z6876 u116 116),(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨(R Z464 u12 12),Z4200,(R Z7728 u116 116),(R Z464 u12 12)⟩,⟨Z1359,Z5048,Z1359,Z1359⟩,⟨Z2145,Z5698,Z2145,Z2145⟩,⟨(R u64 (R u62 Z3279 62) 64),Z7009,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R (R Z784 u12 12) u48 48),(R Z4455 u96 96),(R (R Z784 u12 12) u48 48),(R (R Z784 u12 12) u48 48)⟩,⟨Z1556,(R (R Z5200 u90 90) u109 109),Z1556,Z1556⟩,⟨(R u121 Z2547 121),Z6322,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3517,Z7193,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3776,Z7461,(R u65 Z69 65)⟩,⟨Z1047,(R (R (R (R Z4760 u12 12) u76 76) u84 84) u109 109),Z1047,Z1047⟩,⟨(R (R Z1817 u103 103) u107 107),(R (R Z5434 u96 96) u107 107),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R Z2767 u125 125),Z6800,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4006 u12 12) u76 76),Z7598,(R u71 Z318 71)⟩,⟨(R u71 Z1169 71),(R (R Z4853 u12 12) u76 76),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1957,(R Z5612 u96 96),Z1957,Z1957⟩,⟨(R u121 Z2955 121),Z6896,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R Z4260 u90 90),Z7753,(R (R Z540 u76 76) u79 79)⟩,⟨Z1389,(R (R Z5086 u84 84) u90 90),Z1389,Z1389⟩,⟨Z2188,Z5784,Z2188,Z2188⟩,⟨Z3359,Z7058,Z3359,Z3359⟩⟩,⟨⟨Z859,Z4508,Z859,Z859⟩,⟨(R u64 Z1616 64),(R Z5245 u96 96),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R Z2608 u116 116),Z6542,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3564,Z7252,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z164,Z3809,(R Z7499 u116 116),Z164⟩,⟨Z1076,(R (R Z4781 u12 12) u76 76),Z1076,Z1076⟩,⟨Z1833,Z5504,Z1833,Z1833⟩,⟨Z2826,Z6818,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4041 u12 12) u76 76),Z7636,(R u7 Z344 7)⟩,⟨Z1206,(R (R (R Z4880 u12 12) u76 76) u109 109),Z1206,Z1206⟩,⟨(R u7 Z1984 7),(R Z5639 u96 96),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3034 57),Z6927,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z653,(R Z4308 u90 90),(R Z7792 u116 116),Z653⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96),(R (R Z5122 u84 84) u96 96),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96)⟩,⟨(R u112 Z2285 112),Z5864,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3417,Z7097,Z3417,Z3417⟩⟩,⟨⟨Z917,(R Z4639 u109 109),Z917,Z917⟩,⟨Z1706,(R Z5289 u109 109),Z1706,Z1706⟩,⟨Z2655,Z6716,Z2655,Z2655⟩,⟨Z3613,(R Z7288 u116 116),Z3613,Z3613⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37406 ok37406)
