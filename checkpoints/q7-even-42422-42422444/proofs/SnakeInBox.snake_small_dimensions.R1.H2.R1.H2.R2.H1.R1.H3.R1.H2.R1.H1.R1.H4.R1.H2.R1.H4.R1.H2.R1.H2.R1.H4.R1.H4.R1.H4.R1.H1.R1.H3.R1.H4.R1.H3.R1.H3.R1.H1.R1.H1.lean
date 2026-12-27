import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1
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
private def s42412 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3252619) (lf 57349) (lf 57349)) (node (lf 2885984291) (lf 837764092583575592) (lf 2885984291) (lf 2885984291)) (node (lf 105015911211163) (lf 1103473177297993736) (lf 105015911211163) (lf 105015911211163)) (node (lf 47834326425623) (lf 7674728321559367811092) (lf 47834326425623) (lf 47834326425623))) (node (node (lf 352267) (lf 3309867) (lf 352267) (lf 352267)) (node (lf 57727649128485) (lf 6862999537914772619308) (lf 57727649128485) (lf 57727649128485)) (node (lf 5570601027) (lf 1103483074781839396) (lf 5570601027) (lf 5570601027)) (node (lf 1826911) (lf 6789149501329412243482) (lf 1826911) (lf 1826911))) (node (node (lf 14161191059) (lf 3227993) (lf 14161191059) (lf 14161191059)) (node (lf 3154468903) (lf 9150503894947532996662) (lf 3154468903) (lf 3154468903)) (node (lf 15637995657) (lf 1103509466953613406) (lf 15637995657) (lf 15637995657)) (node (lf 15504007367) (lf 8191147093527231856678) (lf 15504007367) (lf 15504007367))) (node (node (lf 85231410240267290920763402) (lf 864790093561856052) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 34638441930791) (lf 9150611993433217990732) (lf 34638441930791) (lf 34638441930791)) (node (lf 5436465227) (lf 8559964867118130970636) (lf 5436465227) (lf 5436465227)) (node (lf 2023669) (lf 8191327254005001420868) (lf 2023669) (lf 2023669)))) (node (node (node (lf 1597573) (lf 3195149) (lf 1597573) (lf 1597573)) (node (lf 55528894308389) (lf 1026919677798285352) (lf 55528894308389) (lf 55528894308389)) (node (lf 12684992669) (lf 1103478675124649996) (lf 12684992669) (lf 12684992669)) (node (lf 135804116066455) (lf 936831191234117654) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 918820095555379332) (lf 3522869) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 90068884478223274941366282) (lf 116559775957036) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 46734412128261) (lf 1103500667102363686) (lf 46734412128261) (lf 46734412128261)) (node (lf 7181475939) (lf 882795691481792544) (lf 7181475939) (lf 7181475939))) (node (node (lf 14295408787) (lf 3424613) (lf 14295408787) (lf 14295408787)) (node (lf 35737416605737) (lf 1116992771199991862) (lf 35737416605737) (lf 35737416605737)) (node (lf 1044953874766004360) (lf 792708304429383688) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 66528037642281) (lf 8191327237512327004198) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 981886983952621714) (lf 1026937272333533268) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 101717107859607) (lf 9150611997831264501844) (lf 101717107859607) (lf 101717107859607)) (node (lf 1712209) (lf 8560027917512914272268) (lf 1712209) (lf 1712209)) (lf 8121147495))) (node (node (node (lf 2483200005) (lf 3162391) (lf 2483200005) (lf 2483200005)) (node (lf 1026919682631049348) (lf 963875879145439272) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 12953575611) (lf 1103490770289606676) (lf 12953575611) (lf 12953575611)) (node (lf 16711885015) (lf 8560054944608236683286) (lf 16711885015) (lf 16711885015))) (node (node (lf 1302663) (lf 3350935) (lf 1302663) (lf 1302663)) (node (lf 1417261) (lf 819754095744565300) (lf 1417261) (lf 1417261)) (node (lf 15369674949) (lf 1103500667773452336) (lf 15369674949) (lf 15369674949)) (node (lf 57731139018789) (lf 6494001601647080685604) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 47832447049751) (lf 3285391) (lf 47832447049751) (lf 47832447049751)) (node (lf 3691421747) (lf 9150611983537613340730) (lf 3691421747) (lf 3691421747)) (node (lf 981897982156300482) (lf 7305703361494888349704) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 130307900137643) (lf 7453313364872084783152) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 846763051944411276) (lf 963856087935942684) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 35737953558581) (lf 1117010363386036310) (lf 35737953558581) (lf 35737953558581)) (node (lf 14698602707) (lf 7674701295563557027852) (lf 14698602707) (lf 14698602707)) (lf 2039929))) (node (node (node (lf 319495) (lf 3211553) (lf 319495) (lf 319495)) (node (lf 1035923583015338118) (lf 1117010363385823272) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 35738356162593) (lf 1103472078994309146) (lf 35738356162593) (lf 35738356162593)) (node (lf 122610245066955) (lf 8560199059796312801302) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 5436088337) (lf 3342667) (lf 5436088337) (lf 5436088337)) (node (lf 97318390243469) (lf 125356405981236) (lf 97318390243469) (lf 97318390243469)) (node (lf 13893165251) (lf 1103490773510832196) (lf 13893165251) (lf 13893165251)) (node (lf 9003056068993060733092) (lf 8191147092427720228900) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 14563860629) (lf 3219847) (lf 14563860629) (lf 14563860629)) (node (lf 1387139475112869924) (lf 126456722931776) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 130305886871749) (lf 6493920523659648335884) (lf 130305886871749) (lf 130305886871749)) (node (lf 1925295) (lf 7969885253729721565240) (lf 1925295) (lf 1925295))) (node (node (lf 6375858207) (lf 963856089681149980) (lf 6375858207) (lf 6375858207)) (node (lf 16711622839) (lf 136354877866086) (lf 16711622839) (lf 16711622839)) (node (lf 121510330785989) (lf 8559982885914686996500) (lf 121510330785989) (lf 121510330785989)) (lf 1941725)))) (node (node (node (node (lf 548869) (lf 3326211) (lf 548869) (lf 548869)) (node (lf 12013838499) (lf 963864884028997672) (lf 12013838499) (lf 12013838499)) (node (lf 855787295844155546) (lf 1103486371437723656) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 103367511432038939215151174) (lf 7969903248337021779988) (lf 103367511432038939215151174) (lf 103367511432038939215151174))) (node (node (lf 80999653353768227677749252) (lf 3522861) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 31339370061833) (lf 8486313016404165951532) (lf 31339370061833) (lf 31339370061833)) (node (lf 13356277955) (lf 1103492970386636836) (lf 13356277955) (lf 13356277955)) (node (lf 1576312102153994270) (lf 7674638252865355120666) (lf 1576312102153994270) (lf 1576312102153994270))) (node (node (lf 12013756563) (lf 3440987) (lf 12013756563) (lf 12013756563)) (node (lf 11879702695) (lf 8486466144289054965814) (lf 11879702695) (lf 11879702695)) (node (lf 15638143173) (lf 6493884492663606050824) (lf 15638143173) (lf 15638143173)) (node (lf 15503777959) (lf 7305739406784581795878) (lf 15503777959) (lf 15503777959))) (node (node (lf 102815008792731) (lf 1026919680147488820) (lf 102815008792731) (lf 102815008792731)) (node (lf 34638307680279) (lf 1117004865827897420) (lf 34638307680279) (lf 34638307680279)) (node (lf 6375989323) (lf 6789095450437302304780) (lf 6375989323) (lf 6375989323)) (node (lf 2023651) (lf 8191327255104513048646) (lf 2023651) (lf 2023651)))) (node (node (node (lf 1335443) (lf 3326221) (lf 1335443) (lf 1335443)) (node (lf 99517413499043) (lf 837769590141796392) (lf 99517413499043) (lf 99517413499043)) (node (lf 35738356244527) (lf 1103490769752735756) (lf 35738356244527) (lf 35738356244527)) (node (lf 9076770979996205891734) (lf 6493992586751244533782) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 385041) (lf 3522871) (lf 385041) (lf 385041)) (node (lf 129204361732267) (lf 119858310889516) (lf 129204361732267) (lf 129204361732267)) (node (lf 11953940561512599404548) (lf 1103486373719425066) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15504023779) (lf 792724797103849504) (lf 15504023779) (lf 15504023779))) (node (node (lf 12147990677) (lf 3359079) (lf 12147990677) (lf 12147990677)) (node (lf 91880723694654925561987088) (lf 9150503897146556252218) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 58829979623499) (lf 6789140484234552836104) (lf 58829979623499) (lf 58829979623499)) (node (lf 136904835916005) (lf 7969786166841337839658) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 15944730714125) (lf 1035945571099918422) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015642841239) (lf 119861129461846) (lf 105015642841239) (lf 105015642841239)) (node (lf 1513271052884082704) (lf 7453250294686092181516) (lf 1513271052884082704) (lf 1513271052884082704)) (lf 7986798647))) (node (node (node (lf 10000343173) (lf 3293463) (lf 10000343173) (lf 10000343173)) (node (lf 56628540153895) (lf 1035933474257109032) (lf 56628540153895) (lf 56628540153895)) (node (lf 12953575599) (lf 134700240994326) (lf 12953575599) (lf 12953575599)) (node (lf 1777877) (lf 8560081966206000955414) (lf 1777877) (lf 1777877))) (node (node (lf 1695903) (lf 3227973) (lf 1695903) (lf 1695903)) (node (lf 26941055082509) (lf 7822284277342989189172) (lf 26941055082509) (lf 26941055082509)) (node (lf 117111747289221) (lf 1103489673193881656) (lf 117111747289221) (lf 117111747289221)) (node (lf 1603336999258325028) (lf 7674593222366639472676) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 10256777044239291965446) (lf 3391859) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 3691405347) (lf 7822338327135587500096) (lf 3691405347) (lf 3691405347)) (node (lf 1053962173398212802) (lf 7969822176946659196936) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1062978719843958954) (lf 7674737344151785357360) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 8117414155484147122316) (lf 85769423487004) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 66524816023607) (lf 14630649946) (lf 66524816023607) (lf 66524816023607)) (node (lf 14698569875) (lf 7969903243938975268876) (lf 14698569875) (lf 14698569875)) (lf 66527500640313))) (node (node (node (lf 1368199) (lf 3195173) (lf 1368199) (lf 1368199)) (node (lf 26940786663461) (lf 15435874344) (lf 26940786663461) (lf 26940786663461)) (node (lf 106115691421881) (lf 134701314785312) (lf 106115691421881) (lf 106115691421881)) (node (lf 999920078253867210) (lf 8191327228716233981974) (lf 999920078253867210) (lf 999920078253867210))) (node (node (lf 14026940557) (lf 3244369) (lf 14026940557) (lf 14026940557)) (node (lf 103915460010125) (lf 1026919678603984948) (lf 103915460010125) (lf 103915460010125)) (node (lf 15503843527) (lf 1103509465208782916) (lf 15503843527) (lf 15503843527)) (node (lf 57731273482311) (lf 7969930278730879074340) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 12416360585) (lf 9060024331) (lf 12416360585) (lf 12416360585)) (node (lf 101716973740197) (lf 9150611986836148224064) (lf 101716973740197) (lf 101716973740197)) (node (lf 114912724033677) (lf 7305577262904345001996) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584161873) (lf 7969930289725995352120) (lf 7584161873) (lf 7584161873))) (node (node (lf 12819095703) (lf 125354795368476) (lf 12819095703) (lf 12819095703)) (node (lf 16711688377) (lf 1035953266137808996) (lf 16711688377) (lf 16711688377)) (node (lf 119311307415701) (lf 891794094777696276) (lf 119311307415701) (lf 119311307415701)) (lf 2023647)))) (node (node (node (node (lf 548875) (lf 3383707) (lf 548875) (lf 548875)) (node (lf 15235080355) (lf 1053936877918584872) (lf 15235080355) (lf 15235080355)) (node (lf 12685107381) (lf 1103496267042521096) (lf 12685107381) (lf 12685107381)) (node (lf 122610110881943) (lf 7010456384819777716246) (lf 122610110881943) (lf 122610110881943))) (node (node (lf 95118293082253) (lf 3260721) (lf 95118293082253) (lf 95118293082253)) (node (lf 89464347826477860678582308) (lf 9150404810258172526636) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 13624729795) (lf 1103509463061299236) (lf 13624729795) (lf 13624729795)) (node (lf 122610245099679) (lf 8560181047596826542106) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 46732801122323) (lf 3211615) (lf 46732801122323) (lf 46732801122323)) (node (lf 12819226795) (lf 125356540198966) (lf 12819226795) (lf 12819226795)) (node (lf 14564335753) (lf 6051207670890045292552) (lf 14564335753) (lf 14564335753)) (node (lf 66527500755045) (lf 8191183122324250886182) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 120409073885339) (lf 12483354682) (lf 120409073885339) (lf 120409073885339)) (node (lf 93696104730989123407855638) (lf 8412697198885266473044) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14966989007) (lf 747674506507845644) (lf 14966989007) (lf 14966989007)) (node (lf 1859763) (lf 8560262142076933308496) (lf 1859763) (lf 1859763)))) (node (node (node (lf 1089541) (lf 3260687) (lf 1089541) (lf 1089541)) (node (lf 125906229502117) (lf 1035927976698888232) (lf 125906229502117) (lf 125906229502117)) (node (lf 11732417495893935570990) (lf 1103509461450686476) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 66526426882133) (lf 6789149499130388987926) (lf 66526426882133) (lf 66526426882133))) (node (node (lf 385055) (lf 3440955) (lf 385055) (lf 385055)) (node (lf 102816082649251) (lf 136350985551916) (lf 102816082649251) (lf 102816082649251)) (node (lf 14295802051) (lf 1103503965905731626) (lf 14295802051) (lf 14295802051)) (node (lf 15772475619) (lf 1044931877552914464) (lf 15772475619) (lf 15772475619))) (node (node (lf 14295670933) (lf 3228009) (lf 14295670933) (lf 14295670933)) (node (lf 106114751766673) (lf 117660227125306) (lf 106114751766673) (lf 106114751766673)) (node (lf 113813212455107) (lf 6494001586253917896712) (lf 113813212455107) (lf 113813212455107)) (node (lf 136355080093924) (lf 8560181056392919564330) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1279039888305586188) (lf 15435874315) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 135801968320663) (lf 125358687682646) (lf 135801968320663) (lf 135801968320663)) (node (lf 1728595) (lf 7969786150348663422988) (lf 1728595) (lf 1728595)) (lf 16712130775))) (node (node (node (lf 11074117765) (lf 3244315) (lf 11074117765) (lf 11074117765)) (node (lf 88859811084653856798556166) (lf 963886874261880872) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12819325103) (lf 1103478675795738646) (lf 12819325103) (lf 12819325103)) (node (lf 52232909840411) (lf 7453340372176197894166) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 1140957193) (lf 3211591) (lf 1140957193) (lf 1140957193)) (node (lf 97318390292645) (lf 9150449850652492824628) (lf 97318390292645) (lf 97318390292645)) (node (lf 1630279) (lf 1103500668310323256) (lf 1630279) (lf 1630279)) (node (lf 130307497681093) (lf 7969759141945038684196) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 12282224791) (lf 3539315) (lf 12282224791) (lf 12282224791)) (node (lf 12148170899) (lf 116561118134336) (lf 12148170899) (lf 12148170899)) (node (lf 42336231399437) (lf 8191327221019652587528) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906676941) (lf 8560226095687728234544) (lf 15906676941) (lf 15906676941))) (node (node (lf 2214846487) (lf 100066027552796) (lf 2214846487) (lf 2214846487)) (node (lf 66524279119913) (lf 9150621008329054142554) (lf 66524279119913) (lf 66524279119913)) (node (lf 48933972369429) (lf 7305586274501646270484) (lf 48933972369429) (lf 48933972369429)) (lf 1121531563521933528))) (node (node (node (lf 1188959098322862084) (lf 3227943) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 31339370061863) (lf 1035953265466703912) (lf 31339370061863) (lf 31339370061863)) (node (lf 869299194305118384) (lf 134703328296992) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 999919527894007962) (lf 747682203089240090) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 936845489248239752) (lf 3375445) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 8707655931444491223180) (lf 1116991671688364084) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14564253893) (lf 1103509465343000646) (lf 14564253893) (lf 14564253893)) (node (lf 13208400238163494748198) (lf 6789167522324991524902) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 101165137297544) (lf 116557292929064) (lf 101165137297544) (lf 101165137297544)) (node (lf 101716973625493) (lf 9150539935839179931724) (lf 101716973625493) (lf 101716973625493)) (node (lf 130305886822541) (lf 8191020978444014092300) (lf 130305886822541) (lf 130305886822541)) (node (lf 1657386792259289136) (lf 8560289150480558047288) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 35736342749213) (lf 8486529180390187106332) (lf 35736342749213) (lf 35736342749213)) (node (lf 34638576050203) (lf 1117019159479058534) (lf 34638576050203) (lf 34638576050203)) (node (lf 9002984002601856041108) (lf 6494001592850987663380) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16510599358)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260681) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 864790088797028392) (lf 1351717) (lf 1351717)) (node (lf 12953559213) (lf 1103463281961631756) (lf 12953559213) (lf 12953559213)) (node (lf 118211661586583) (lf 8559982887014198624278) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 112710479093893) (lf 3391797) (lf 112710479093893) (lf 112710479093893)) (node (lf 1400875) (lf 9150449846254446313516) (lf 1400875) (lf 1400875)) (node (lf 15235375299) (lf 1103489671985922086) (lf 15235375299) (lf 15235375299)) (node (lf 14967038111) (lf 8560226083593100328986) (lf 14967038111) (lf 14967038111))) (node (node (lf 10182981046450943836164) (lf 3342687) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1564847) (lf 136351656640566) (lf 1564847) (lf 1564847)) (node (lf 972891882010476680) (lf 8191029983444245594120) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 66527500754985) (lf 8191246172719034187814) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 837756402579759250) (lf 12886007872) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 101717107957911) (lf 128657088397396) (lf 101717107957911) (lf 101717107957911)) (node (lf 1695947) (lf 6493992581253686394892) (lf 1695947) (lf 1695947)) (lf 2007269))) (node (node (node (lf 4630585349) (lf 3195157) (lf 4630585349) (lf 4630585349)) (node (lf 1026919682631049378) (lf 102262098051112) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 11732412989545260630046) (lf 1103475377126588436) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 189124053770324) (lf 6789167513528898502678) (lf 189124053770324) (lf 189124053770324))) (node (node (lf 1187975) (lf 3162431) (lf 1187975) (lf 1187975)) (node (lf 1053937981860438178) (lf 1116987273641852972) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 125908377182403) (lf 1103489672657010736) (lf 125908377182403) (lf 125908377182403)) (node (lf 15772442787) (lf 972886377069330464) (lf 15772442787) (lf 15772442787))) (node (node (lf 117110136283269) (lf 3391851) (lf 117110136283269) (lf 117110136283269)) (node (lf 864788446912544912) (lf 126456320278586) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 129206375243971) (lf 7969741112153366380552) (lf 129206375243971) (lf 129206375243971)) (node (lf 199018786078762) (lf 8560226092389193351210) (lf 199018786078762) (lf 199018786078762))) (node (node (lf 103914386186381) (lf 16644104312) (lf 103914386186381) (lf 103914386186381)) (node (lf 9076626847213796245654) (lf 1026938370301657174) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14430150867) (lf 7674674273965792755724) (lf 14430150867) (lf 14430150867)) (lf 2023607))) (node (node (node (lf 13221798021) (lf 3375389) (lf 13221798021) (lf 13221798021)) (node (lf 100617059360931) (lf 1117009263874179112) (lf 100617059360931) (lf 100617059360931)) (node (lf 7084410014100092207262) (lf 1103496267982045206) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1558295504352788506) (lf 7674728322658879438870) (lf 1558295504352788506) (lf 1558295504352788506))) (node (node (lf 2214731785) (lf 3342663) (lf 2214731785) (lf 2214731785)) (node (lf 103915460059301) (lf 9150539922645040398388) (lf 103915460059301) (lf 103915460059301)) (node (lf 12027736546106338197510) (lf 1103490773108179006) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 128108474179749) (lf 7305703376888051138596) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 118209782145171) (lf 3449251) (lf 118209782145171) (lf 118209782145171)) (node (lf 12550824099) (lf 119859653066816) (lf 12550824099) (lf 12550824099)) (node (lf 121510062301387) (lf 666609712812425228) (lf 121510062301387) (lf 121510062301387)) (node (lf 1925351) (lf 7453367412465659838520) (lf 1925351) (lf 1925351))) (node (node (lf 4228112411) (lf 105563585773596) (lf 4228112411) (lf 4228112411)) (node (lf 12416639157) (lf 15301738596) (lf 12416639157) (lf 12416639157)) (node (lf 1531272257522515988) (lf 6051225691885624573972) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 1121530463204868280))) (node (node (node (lf 1122437) (lf 3457321) (lf 1122437) (lf 1122437)) (node (lf 57728185999399) (lf 1117019159478976552) (lf 57728185999399) (lf 57728185999399)) (node (lf 106115490054320) (lf 134705744511008) (lf 106115490054320) (lf 106115490054320)) (node (lf 14832804045) (lf 6125057707475405668378) (lf 14832804045) (lf 14832804045))) (node (node (lf 1812127763) (lf 3539285) (lf 1812127763) (lf 1812127763)) (node (lf 1433647) (lf 7896071254737473241142) (lf 1433647) (lf 1433647)) (node (lf 15638077639) (lf 1103500669920936016) (lf 15638077639) (lf 15638077639)) (node (lf 15638257863) (lf 7231916401692590342182) (lf 15638257863) (lf 15638257863))) (node (node (lf 118759605059720) (lf 126452897726504) (lf 118759605059720) (lf 118759605059720)) (node (lf 9002839869819446395028) (lf 125358016593996) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8707854109071898132620) (lf 6493929530858903093260) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 811091) (lf 7969903271426765963326) (lf 811091) (lf 811091))) (node (node (lf 1297071879269629968) (lf 9150620974244193681436) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 105016045559979) (lf 1103464381204840456) (lf 105016045559979) (lf 105016045559979)) (node (lf 52232775721031) (lf 8560081965106489327636) (lf 52232775721031) (lf 52232775721031)) (lf 211114286514240))))) (node (node (node (node (node (lf 90117) (lf 3260675) (lf 90117) (lf 90117)) (node (lf 2886000675) (lf 864785690750451752) (lf 2886000675) (lf 2886000675)) (node (lf 102816351084699) (lf 1103475376321282056) (lf 102816351084699) (lf 102816351084699)) (node (lf 65427317907527) (lf 7674737328758622568468) (lf 65427317907527) (lf 65427317907527))) (node (node (lf 614411) (lf 3326251) (lf 614411) (lf 614411)) (node (lf 31338833158153) (lf 7822230229749414133804) (lf 31338833158153) (lf 31338833158153)) (node (lf 6644342851) (lf 1103486373316771876) (lf 6644342851) (lf 6644342851)) (node (lf 1576312102422495310) (lf 8560036932408750424090) (lf 1576312102422495310) (lf 1576312102422495310))) (node (node (lf 10403111059) (lf 3277145) (lf 10403111059) (lf 10403111059)) (node (lf 4228243499) (lf 116560447045686) (lf 4228243499) (lf 4228243499)) (node (lf 14564335813) (lf 5460866824533992112136) (lf 14564335813) (lf 14564335813)) (node (lf 15504007335) (lf 8560081975002093977638) (lf 15504007335) (lf 15504007335))) (node (node (lf 85232590831888008332066826) (lf 954862086109429812) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 34638441930775) (lf 1035940071998275660) (lf 34638441930775) (lf 34638441930775)) (node (lf 5436465223) (lf 6051225687487578062860) (lf 5436465223) (lf 5436465223)) (node (lf 2007267) (lf 8560199086184591867974) (lf 2007267) (lf 2007267)))) (node (node (node (lf 1204359) (lf 3244301) (lf 1204359) (lf 1204359)) (node (lf 55528894341157) (lf 1035926877187244072) (lf 55528894341157) (lf 55528894341157)) (node (lf 7084401006900703232156) (lf 1103483073171226636) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 9076798002144061571270) (lf 1044917583901622294) (lf 9076798002144061571270) (lf 9076798002144061571270))) (node (node (lf 918828891648401540) (lf 3359031) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 90068884532267570048622602) (lf 9150539918246993887276) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 55531042021381) (lf 1103503965637296166) (lf 55531042021381) (lf 55531042021381)) (node (lf 7181492323) (lf 909817289648668704) (lf 7181492323) (lf 7181492323))) (node (node (lf 99516339626131) (lf 3457381) (lf 99516339626131) (lf 99516339626131)) (node (lf 62125695672361) (lf 7822284280641524072506) (lf 62125695672361) (lf 62125695672361)) (node (lf 1663051) (lf 6125057697579801018376) (lf 1663051) (lf 1663051)) (node (lf 13282160193960349040680) (lf 8560262118987189125158) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 1286173) (lf 116557293158484) (lf 1286173) (lf 1286173)) (node (lf 135802102669479) (lf 1035944470044786772) (lf 135802102669479) (lf 135802102669479)) (node (lf 1513254010252525584) (lf 6272640659568023879692) (lf 1513254010252525584) (lf 1513254010252525584)) (lf 8121147479))) (node (node (node (lf 4630683653) (lf 3211543) (lf 4630683653) (lf 4630683653)) (node (lf 1368103) (lf 981890277923356712) (lf 1368103) (lf 1368103)) (node (lf 106115691372719) (lf 1103496267847827476) (lf 106115691372719) (lf 106115691372719)) (node (lf 1777879) (lf 7305703369191469744150) (lf 1777879) (lf 1777879))) (node (node (lf 1433735) (lf 3547567) (lf 1433735) (lf 1433735)) (node (lf 26941055131685) (lf 9150404814656219037748) (lf 26941055131685) (lf 26941055131685)) (node (lf 14295801989) (lf 1103503966308384816) (lf 14295801989) (lf 14295801989)) (node (lf 1603338648727339076) (lf 6789149506826970382372) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 10256632915856606773254) (lf 3408241) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 3959857203) (lf 1035930176393625658) (lf 3959857203) (lf 3959857203)) (node (lf 1053955576194228418) (lf 7969786148149640167432) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 15772442827) (lf 7674674293757002055728) (lf 15772442827) (lf 15772442827))) (node (node (lf 990878240020267148) (lf 10469310492) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 31339772813353) (lf 125358956118106) (lf 31339772813353) (lf 31339772813353)) (node (lf 14430134467) (lf 7674737324360576057356) (lf 14430134467) (lf 14430134467)) (lf 8121032793))) (node (node (node (lf 581639) (lf 3244321) (lf 581639) (lf 581639)) (node (lf 1035927981061849222) (lf 14630469672) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 4362592289) (lf 1103489671180615706) (lf 4362592289) (lf 4362592289)) (node (lf 122610245066907) (lf 7969930271034297679894) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 5436219409) (lf 3375437) (lf 5436219409) (lf 5436219409)) (node (lf 130304007577765) (lf 128654940913716) (lf 130304007577765) (lf 130304007577765)) (node (lf 14430036163) (lf 1103496271069052996) (lf 14430036163) (lf 14430036163)) (node (lf 9003074083391570215076) (lf 8560081973902582349860) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 12416376969) (lf 3416479) (lf 12416376969) (lf 12416376969)) (node (lf 1387139475112869908) (lf 128655746220096) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 112713566560397) (lf 6789068428839538032652) (lf 112713566560397) (lf 112713566560397)) (node (lf 1892559) (lf 8560181064089500958776) (lf 1892559) (lf 1892559))) (node (node (lf 10671579287) (lf 9150548916650155622428) (lf 10671579287) (lf 10671579287)) (node (lf 12953526453) (lf 15704391786) (lf 12953526453) (lf 12953526453)) (node (lf 121510330785941) (lf 738671705165398036) (lf 121510330785941) (lf 121510330785941)) (lf 1941693)))) (node (node (node (node (lf 155655) (lf 3350935) (lf 155655) (lf 155655)) (node (lf 15235063971) (lf 11543085096) (lf 15235063971) (lf 15235063971)) (node (lf 846779546229620890) (lf 1103489669972656136) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 122610110882003) (lf 8560226080294565445652) (lf 122610110882003) (lf 122610110882003))) (node (node (lf 81000833945388945089052676) (lf 3178801) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 57728186064937) (lf 810742498443296812) (lf 57728186064937) (lf 57728186064937)) (node (lf 13624713411) (lf 1103496268921569316) (lf 13624713411) (lf 13624713411)) (node (lf 12913148743045081579550) (lf 8560117997202043240474) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 14161240211) (lf 3473755) (lf 14161240211) (lf 14161240211)) (node (lf 12819243183) (lf 963870383332311094) (lf 12819243183) (lf 12819243183)) (node (lf 14564237449) (lf 6051198663690790535176) (lf 14564237449) (lf 14564237449)) (node (lf 9076843046387410583718) (lf 7453313359374526644262) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 120407194837147) (lf 98965107114036) (lf 120407194837147) (lf 120407194837147)) (node (lf 34638307581975) (lf 117661971955796) (lf 34638307581975) (lf 34638307581975)) (node (lf 6375989319) (lf 7305604284502109274124) (lf 6375989319) (lf 6375989319)) (node (lf 2023635) (lf 8560226109981379395658) (lf 2023635) (lf 2023635)))) (node (node (node (lf 1597587) (lf 3162383) (lf 1597587) (lf 1597587)) (node (lf 125905692565667) (lf 864791188308672552) (lf 125905692565667) (lf 125905692565667)) (node (lf 35738356211759) (lf 1103492968776024076) (lf 35738356211759) (lf 35738356211759)) (node (lf 9076798002144061472918) (lf 7231862349700968775702) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 647185) (lf 3309881) (lf 647185) (lf 647185)) (node (lf 102815948431523) (lf 125355869110316) (lf 102815948431523) (lf 102815948431523)) (node (lf 11953940565910645915652) (lf 1103489672254357546) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15772459235) (lf 828753594659684384) (lf 15772459235) (lf 15772459235))) (node (node (lf 14295474325) (lf 3408231) (lf 14295474325) (lf 14295474325)) (node (lf 91882494582086001678942224) (lf 116560715481146) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 99739700883462732043010058) (lf 7305649318299359805448) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15638257893) (lf 8560081977201117233194) (lf 15638257893) (lf 15638257893))) (node (node (lf 18143888187405) (lf 117656804786262) (lf 18143888187405) (lf 18143888187405)) (node (lf 100617327796375) (lf 8412697199984778100822) (lf 100617327796375) (lf 100617327796375)) (node (lf 14027448525) (lf 7969759128750899150860) (lf 14027448525) (lf 14027448525)) (lf 7986667575))) (node (node (node (lf 11074084997) (lf 3326231) (lf 11074084997) (lf 11074084997)) (node (lf 56628540137507) (lf 105560632983592) (lf 56628540137507) (lf 56628540137507)) (node (lf 12953575583) (lf 1103472078725873686) (lf 12953575583) (lf 12953575583)) (node (lf 16711885013) (lf 7674674279463350894614) (lf 16711885013) (lf 16711885013))) (node (node (lf 1695919) (lf 3260741) (lf 1695919) (lf 1695919)) (node (lf 1351106279510458404) (lf 105565196386356) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 125907840311429) (lf 1103490772705525816) (lf 125907840311429) (lf 125907840311429)) (node (lf 1603338648727093284) (lf 7969741127546529169444) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 84023517546408279781031942) (lf 3424627) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12282405043) (lf 112163071557696) (lf 12282405043) (lf 12282405043)) (node (lf 1679437) (lf 8560117987306438590472) (lf 1679437) (lf 1679437)) (node (lf 15906726117) (lf 8191246178216592326704) (lf 15906726117) (lf 15906726117))) (node (node (lf 990895282651824268) (lf 1116978477548240924) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 66524279136297) (lf 136354072559706) (lf 66524279136297) (lf 66524279136297)) (node (lf 8043744303020015894674) (lf 7969930265536739541004) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 13872496543862660726840))) (node (node (node (lf 1630343) (lf 3309861) (lf 1630343) (lf 1630343)) (node (lf 31338833174565) (lf 15704342568) (lf 31338833174565) (lf 31338833174565)) (node (lf 106115691421873) (lf 134701583253536) (lf 106115691421873) (lf 106115691421873)) (node (lf 999920078253867162) (lf 8560262110191096102934) (lf 999920078253867162) (lf 999920078253867162))) (node (node (lf 11879456905) (lf 3260753) (lf 11879456905) (lf 11879456905)) (node (lf 130303739076749) (lf 9150611980239078457396) (lf 130303739076749) (lf 130303739076749)) (node (lf 15503909063) (lf 1103496271203270726) (lf 15503909063) (lf 15503909063)) (node (lf 57731273252903) (lf 8560226089090658467876) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 14563844233) (lf 98965106622504) (lf 14563844233) (lf 14563844233)) (node (lf 101716973740181) (lf 1035933474928508992) (lf 101716973740181) (lf 101716973740181)) (node (lf 121510062301325) (lf 7453151215494289850380) (lf 121510062301325) (lf 121510062301325)) (node (lf 7584161841) (lf 8560226100085774745656) (lf 7584161841) (lf 7584161841))) (node (node (lf 14966579351) (lf 126454307012636) (lf 14966579351) (lf 14966579351)) (node (lf 1116998273120780468) (lf 9150621013826612281444) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 121510330671253) (lf 6125057704176870785044) (lf 121510330671253) (lf 121510330671253)) (lf 2023615)))) (node (node (node (node (lf 286739) (lf 3178761) (lf 286739) (lf 286739)) (node (lf 12013887651) (lf 94565516541992) (lf 12013887651) (lf 12013887651)) (node (lf 12685107373) (lf 1103500665089097736) (lf 12685107373) (lf 12685107373)) (node (lf 135804250415255) (lf 7305604289999667413014) (lf 135804250415255) (lf 135804250415255))) (node (node (lf 112710479126669) (lf 3309873) (lf 112710479126669) (lf 112710479126669)) (node (lf 89464347826474012186542088) (lf 837764096207568940) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 14161600707) (lf 1103475378334548006) (lf 14161600707) (lf 14161600707)) (node (lf 14967070927) (lf 7674755346455666966554) (lf 14967070927) (lf 14967070927))) (node (node (lf 46732801187861) (lf 3244383) (lf 46732801187861) (lf 46732801187861)) (node (lf 1433771) (lf 126456051843126) (lf 1433771) (lf 1433771)) (node (lf 15638077577) (lf 6124994647185017716744) (lf 15638077577) (lf 15638077577)) (node (lf 57731273498665) (lf 8560118003799113007142) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 102815008776339) (lf 954868683179196480) (lf 102815008776339) (lf 102815008776339)) (node (lf 93696104703966975552176150) (lf 9150566961834990714964) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1712335) (lf 828739301008474124) (lf 1712335) (lf 1712335)) (node (lf 1728691) (lf 8560289168072744091736) (lf 1728691) (lf 1728691)))) (node (node (node (lf 872488965) (lf 3293455) (lf 872488965) (lf 872488965)) (node (lf 125905692565637) (lf 1116992771199516712) (lf 125905692565637) (lf 125905692565637)) (node (lf 11732417495893935570974) (lf 1103464382010146836) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 189121973370964) (lf 8191102048734865047574) (lf 189121973370964) (lf 189121973370964))) (node (node (lf 647199) (lf 3473723) (lf 647199) (lf 647199)) (node (lf 129205167055019) (lf 1026915280557473836) (lf 129205167055019) (lf 129205167055019)) (node (lf 15369543875) (lf 1103509463463952426) (lf 15369543875) (lf 15369543875)) (node (lf 15504007363) (lf 1044936275599491104) (lf 15504007363) (lf 15504007363))) (node (node (lf 99516339626117) (lf 3309929) (lf 99516339626117) (lf 99516339626117)) (node (lf 864788446912544912) (lf 119859250413626) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 120410416455883) (lf 6789149491433807593480) (lf 120410416455883) (lf 120410416455883)) (node (lf 1925227) (lf 7674755355251759988778) (lf 1925227) (lf 1925227))) (node (node (lf 86322065875085) (lf 917511) (lf 86322065875085) (lf 86322065875085)) (node (lf 7010591510958326464662) (lf 128657222615126) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5839167571) (lf 8560081960708442816524) (lf 5839167571) (lf 5839167571)) (lf 16712130743))) (node (node (node (lf 13221601413) (lf 3277083) (lf 13221601413) (lf 13221601413)) (node (lf 88859811120682653817520134) (lf 14227767336) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12819325087) (lf 1103483073842315286) (lf 12819325087) (lf 12819325087)) (node (lf 50033349713947) (lf 7674701301061115166742) (lf 50033349713947) (lf 50033349713947))) (node (node (lf 2214731789) (lf 3227975) (lf 2214731789) (lf 2214731789)) (node (lf 103915728511147) (lf 9150503893848021368884) (lf 103915728511147) (lf 103915728511147)) (node (lf 56630687883331) (lf 1103503966845255736) (lf 56630687883331) (lf 56630687883331)) (node (lf 125909316706469) (lf 8560054952304818077732) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 14429708439) (lf 3252619) (lf 14429708439) (lf 14429708439)) (node (lf 12550856883) (lf 9150539929242110165056) (lf 12550856883) (lf 12550856883)) (node (lf 44535388872717) (lf 8560262102494514708488) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906676909) (lf 8191327243009885143088) (lf 15906676909) (lf 15906676909))) (node (node (lf 4228128799) (lf 9150404801462079504412) (lf 4228128799) (lf 4228128799)) (node (lf 66524816023593) (lf 1117012562409291866) (lf 66524816023593) (lf 66524816023593)) (node (lf 46734814781461) (lf 7453160227091591118868) (lf 46734814781461) (lf 46734814781461)) (lf 1121531563521933496))) (node (node (node (lf 9740061023700435124228) (lf 3260711) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 26940786663433) (lf 125351842578472) (lf 26940786663433) (lf 26940786663433)) (node (lf 106115624304824) (lf 134703462531104) (lf 106115624304824) (lf 106115624304824)) (node (lf 14832853205) (lf 828746997589868570) (lf 14832853205) (lf 14832853205))) (node (node (lf 1204243) (lf 3391829) (lf 1204243) (lf 1204243)) (node (lf 8707709976289488486540) (lf 102266795671606) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15637995717) (lf 1103496271471706186) (lf 15637995717) (lf 15637995717)) (node (lf 15638257891) (lf 7969759143044550311974) (lf 15638257891) (lf 15638257891))) (node (node (lf 118757323341960) (lf 117656804573224) (lf 118757323341960) (lf 118757323341960)) (node (lf 103915996881045) (lf 117661435084876) (lf 103915996881045) (lf 103915996881045)) (node (lf 8707854109071898132676) (lf 8559955859918876213260) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 974947) (lf 7674737351848366751806) (lf 974947) (lf 974947))) (node (node (lf 10625612834976808796176) (lf 8634103132980131954716) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1414164371814629418) (lf 1117021358502314090) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 9003002017000365523092) (lf 6789149498030877360148) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 991345)))) (node (node (node (node (lf 1106053) (lf 3293449) (lf 1106053) (lf 1106053)) (node (lf 55528894275619) (lf 918833285130780712) (lf 55528894275619) (lf 55528894275619)) (node (lf 12953559197) (lf 1103472078054785036) (lf 12953559197) (lf 12953559197)) (node (lf 135804653068487) (lf 765694402843901974) (lf 135804653068487) (lf 135804653068487))) (node (node (lf 112711552835717) (lf 3424565) (lf 112711552835717) (lf 112711552835717)) (node (lf 58827831877675) (lf 918828889500385324) (lf 58827831877675) (lf 58827831877675)) (node (lf 8338874188302428700867) (lf 1103490771497566246) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1004422578034032798) (lf 8560262112390119358490) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 10182981059645083369476) (lf 3514795) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1450033) (lf 9150611981338590085174) (lf 1450033) (lf 1450033)) (node (lf 1044949476048404616) (lf 6051225685288554807304) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 66528037642341) (lf 8560181054193896308774) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 981871590655615122) (lf 12885426187) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 105015777091751) (lf 14227996756) (lf 105015777091751) (lf 105015777091751)) (node (lf 14966972615) (lf 7231862344203410636812) (lf 14966972615) (lf 14966972615)) (lf 2007253))) (node (node (node (lf 1409392645) (lf 3227925) (lf 1409392645) (lf 1409392645)) (node (lf 1026915284114751620) (lf 1116994970222805032) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 106115691405495) (lf 1103478675661520916) (lf 106115691405495) (lf 106115691405495)) (node (lf 14564384981) (lf 7305676347593705472022) (lf 14564384981) (lf 14564384981))) (node (node (lf 1302673) (lf 3244351) (lf 1302673) (lf 1302673)) (node (lf 1053944579064430763) (lf 7084369478396991160372) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 14295867589) (lf 1103490772168654896) (lf 14295867589) (lf 14295867589)) (node (lf 8634112179769926238370) (lf 1044943972181000224) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 7822230220957683957892) (lf 3441003) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105564995960976) (lf 128655343566906) (lf 105564995960976) (lf 105564995960976)) (node (lf 129207314784459) (lf 8560036922513145774088) (lf 129207314784459) (lf 129207314784459)) (node (lf 199018785882154) (lf 8560262121186212380714) (lf 199018785882154) (lf 199018785882154))) (node (node (lf 121506572230797) (lf 16643981323) (lf 121506572230797) (lf 121506572230797)) (node (lf 9076653869361651826838) (lf 9150611998930776129622) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14698586323) (lf 7969822179145682452492) (lf 14698586323) (lf 14698586323)) (lf 16577781975))) (node (node (node (lf 1105927) (lf 3440925) (lf 1105927) (lf 1105927)) (node (lf 127005875298467) (lf 14362001448) (lf 127005875298467) (lf 127005875298467)) (node (lf 1581121) (lf 1103500666028621846) (lf 1581121) (lf 1581121)) (node (lf 122610379350219) (lf 7674737329858134196246) (lf 122610379350219) (lf 122610379350219))) (node (node (lf 3288473609) (lf 3162443) (lf 3288473609) (lf 3288473609)) (node (lf 95119232770189) (lf 117659824472116) (lf 95119232770189) (lf 95119232770189)) (node (lf 12027736550504384708614) (lf 1103496270666399806) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 130307497435301) (lf 7453277329477995986980) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 7896026205551422750854) (lf 3506553) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12550824083) (lf 8412697187890150195264) (lf 12550824083) (lf 12550824083)) (node (lf 130306155323595) (lf 6051198665889813790732) (lf 130306155323595) (lf 130306155323595)) (node (lf 15772475599) (lf 7674728341350577111096) (lf 15772475599) (lf 15772475599))) (node (node (lf 6375596059) (lf 116558702215196) (lf 6375596059) (lf 6375596059)) (node (lf 136901614297269) (lf 136354743648356) (lf 136901614297269) (lf 136901614297269)) (node (lf 1531270608053633044) (lf 6125012668180596998164) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 2007277))) (node (node (node (lf 1187977) (lf 3162411) (lf 1187977) (lf 1187977)) (node (lf 57727112241161) (lf 1117021358502264872) (lf 57727112241161) (lf 57727112241161)) (node (lf 1597507) (lf 1103473179177041956) (lf 1597507) (lf 1597507)) (node (lf 14832803997) (lf 6493992588950267789338) (lf 14832803997) (lf 14832803997))) (node (node (lf 10134659219) (lf 3490135) (lf 10134659219) (lf 10134659219)) (node (lf 3288719403) (lf 8043645207327418089526) (lf 3288719403) (lf 3288719403)) (node (lf 14027382921) (lf 1103509466014089296) (lf 14027382921) (lf 14027382921)) (node (lf 15638257831) (lf 7305703377987562766374) (lf 15638257831) (lf 15638257831))) (node (node (lf 118759605043336) (lf 810742499986800684) (lf 118759605043336) (lf 118759605043336)) (node (lf 9002857884217955877012) (lf 128656551526476) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8707854107422429315212) (lf 7231799293808627335180) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 811059) (lf 7969930293024530235454) (lf 811059) (lf 811059))) (node (node (lf 1297071879269613584) (lf 9150638988642703196188) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 103916399583387) (lf 1103466580228128776) (lf 103916399583387) (lf 103916399583387)) (node (lf 52232775720983) (lf 8560117993903508357140) (lf 52232775720983) (lf 52232775720983)) (lf 3162371))))) (node (node (node (node (node (lf 155653) (lf 3285391) (lf 155653) (lf 155653)) (node (lf 11208532131) (lf 918828887084204072) (lf 11208532131) (lf 11208532131)) (node (lf 855787295844221098) (lf 1103478674856214536) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 52232641372183) (lf 8560181044298291658772) (lf 52232641372183) (lf 52232641372183))) (node (node (lf 1155085) (lf 3375405) (lf 1155085) (lf 1155085)) (node (lf 57728185999397) (lf 7896017206044386557996) (lf 57728185999397) (lf 57728185999397)) (node (lf 5033746499) (lf 1103489671851704356) (lf 5033746499) (lf 5033746499)) (node (lf 12913148743045081579550) (lf 6789167515727921758234) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 12013723795) (lf 3342681) (lf 12013723795) (lf 12013723795)) (node (lf 4228243495) (lf 9150539923744552026166) (lf 4228243495) (lf 4228243495)) (node (lf 15638077637) (lf 6051162634893771505672) (lf 15638077637) (lf 15638077637)) (node (lf 16577781959) (lf 7010591501604692099110) (lf 16577781959) (lf 16577781959))) (node (node (lf 85232590957989897410068490) (lf 963869285364187188) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 31339772698647) (lf 9150621000632472748108) (lf 31339772698647) (lf 31339772698647)) (node (lf 6376005711) (lf 6125012663782550487052) (lf 6376005711) (lf 6376005711)) (node (lf 2007251) (lf 8191291226307494019142) (lf 2007251) (lf 2007251)))) (node (node (node (lf 1335431) (lf 3260685) (lf 1335431) (lf 1335431)) (node (lf 88253503491431971867082756) (lf 98963563118632) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1564735) (lf 1103486371706159116) (lf 1564735) (lf 1564735)) (node (lf 8191327264458147414166) (lf 6125057705276382412822) (lf 8191327264458147414166) (lf 8191327264458147414166))) (node (node (lf 918828892453732493) (lf 3408183) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 90068884532267569981440010) (lf 117659287601196) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 11953940565911115702338) (lf 1103509463195516966) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 6913024067) (lf 936838887815544864) (lf 6913024067) (lf 6913024067))) (node (node (lf 117110136283283) (lf 3506533) (lf 117110136283283) (lf 117110136283283)) (node (lf 62126769446957) (lf 105565599039546) (lf 62126769446957) (lf 62126769446957)) (node (lf 50033081294923) (lf 6272631650169745866760) (lf 50033081294923) (lf 50033081294923)) (node (lf 13282196222757368004648) (lf 8560289140584953397286) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 18143888236565) (lf 14362001419) (lf 18143888236565) (lf 18143888236565)) (node (lf 135802102669463) (lf 9150621005030519259220) (lf 135802102669463) (lf 135802102669463)) (node (lf 12396716465226540220432) (lf 6789149493632830849036) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 8121147447))) (node (node (node (lf 4630814725) (lf 3227927) (lf 4630814725) (lf 4630814725)) (node (lf 30239724216359) (lf 12885426216) (lf 30239724216359) (lf 30239724216359)) (node (lf 106115691372703) (lf 1103500665894404116) (lf 106115691372703) (lf 106115691372703)) (node (lf 16711885015) (lf 7674638250666331865110) (lf 16711885015) (lf 16711885015))) (node (node (lf 1695879) (lf 3178821) (lf 1695879) (lf 1695879)) (node (lf 26941055131661) (lf 9150422829054728552500) (lf 26941055131661) (lf 26941055131661)) (node (lf 15369543813) (lf 1103509463866605616) (lf 15369543813) (lf 15369543813)) (node (lf 1603338648727339044) (lf 7305658340891777351716) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 10256777031044682629126) (lf 3482023) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 3557187619) (lf 9150620990736868098106) (lf 3557187619) (lf 3557187619)) (node (lf 1053962173398221003) (lf 8191147077034557440008) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 15772442795) (lf 8560118009296671146032) (lf 15772442795) (lf 15772442795))) (node (node (lf 990895282651873428) (lf 1026906483658653724) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 66524279136309) (lf 126458467762266) (lf 66524279136309) (lf 66524279136309)) (node (lf 14430134419) (lf 8560181039900245147660) (lf 14430134419) (lf 14430134419)) (lf 8121032761))) (node (node (node (lf 1122439) (lf 3277089) (lf 1122439) (lf 1122439)) (node (lf 1035927981531652230) (lf 1117012562409111592) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 35737953509409) (lf 1103509462390210586) (lf 35737953509409) (lf 35737953509409)) (node (lf 122610245001371) (lf 8191291199919214952470) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 9731940489) (lf 3178833) (lf 9731940489) (lf 9731940489)) (node (lf 103915728511117) (lf 12080513076) (lf 103915728511117) (lf 103915728511117)) (node (lf 15503777987) (lf 1103500669115629636) (lf 15503777987) (lf 15503777987)) (node (lf 9003074085041038983332) (lf 7969822192339821985828) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 14563860617) (lf 3383707) (lf 14563860617) (lf 14563860617)) (node (lf 1387137825643986964) (lf 12885819456) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 121509793849485) (lf 7010429357724455305228) (lf 121509793849485) (lf 121509793849485)) (node (lf 1892527) (lf 7674755362948341383224) (lf 1892527) (lf 1892527))) (node (node (lf 12819095707) (lf 119857237147676) (lf 12819095707) (lf 12819095707)) (node (lf 136902151184565) (lf 136355146301546) (lf 136902151184565) (lf 136902151184565)) (node (lf 117112149942421) (lf 747678904554356756) (lf 117112149942421) (lf 117112149942421)) (lf 1810621)))) (node (node (node (node (lf 155659) (lf 3514795) (lf 155659) (lf 155659)) (node (lf 11476983971) (lf 1026915279751708712) (lf 11476983971) (lf 11476983971)) (node (lf 855786745484361882) (lf 1103490769484300296) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 119311441748119) (lf 8560262109091584475156) (lf 119311441748119) (lf 119311441748119))) (node (node (lf 81000834017446539126980612) (lf 3211569) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 57727649128457) (lf 9150395803058917769260) (lf 57727649128457) (lf 57727649128457)) (node (lf 14161584323) (lf 1103500666968145956) (lf 14161584323) (lf 14161584323)) (node (lf 122610245099727) (lf 7674701303260138422298) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 7748434236364146507923) (lf 3490139) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1450159) (lf 9150548930943806783542) (lf 1450159) (lf 1450159)) (node (lf 15637979273) (lf 6124985639985762959368) (lf 15637979273) (lf 15637979273)) (node (lf 1908841) (lf 7674674288259443916838) (lf 1908841) (lf 1908841))) (node (node (lf 102814874558611) (lf 963870384875814966) (lf 102814874558611) (lf 102814874558611)) (node (lf 65425170161703) (lf 9150548947436481200212) (lf 65425170161703) (lf 65425170161703)) (node (lf 14027448523) (lf 7674539165976971395084) (lf 14027448523) (lf 14027448523)) (node (lf 2023603) (lf 8560262138778398425162) (lf 2023603) (lf 2023603)))) (node (node (node (lf 1597603) (lf 3211535) (lf 1597603) (lf 1597603)) (node (lf 125906229436579) (lf 12214255656) (lf 125906229436579) (lf 125906229436579)) (node (lf 34638576148527) (lf 1103496267310956556) (lf 34638576148527) (lf 34638576148527)) (node (lf 9076798001593970114710) (lf 7674584207470803320854) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 253963) (lf 3359035) (lf 253963) (lf 253963)) (node (lf 129204227498147) (lf 128654404042796) (lf 129204227498147) (lf 129204227498147)) (node (lf 11953940565911115702276) (lf 1103490771766001706) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 15369789635) (lf 936839987327189024) (lf 15369789635) (lf 15369789635))) (node (node (lf 12147925125) (lf 3457383) (lf 12147925125) (lf 12147925125)) (node (lf 91882494649641645491159056) (lf 8412670162993851039802) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 99740291179273090748661770) (lf 7969732104954111623176) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16712016103) (lf 8560118005998136262698) (lf 16712016103) (lf 16712016103))) (node (node (lf 1279039888305635348) (lf 15301927012) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 105015642742935) (lf 981902374027870294) (lf 105015642742935) (lf 105015642742935)) (node (lf 14027432081) (lf 8560054939110678544396) (lf 14027432081) (lf 14027432081)) (lf 2040055))) (node (node (node (lf 13221568645) (lf 3162395) (lf 13221568645) (lf 13221568645)) (node (lf 56628540203047) (lf 1116998268757737512) (lf 56628540203047) (lf 56628540203047)) (node (lf 105015911309487) (lf 1103473178237517846) (lf 105015911309487) (lf 105015911309487)) (node (lf 2040025) (lf 8560117995003019984918) (lf 2040025) (lf 2040025))) (node (node (lf 927837191354318982) (lf 3342661) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1351104630041640972) (lf 8412580087702768582708) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 125908377182341) (lf 1103492971728814136) (lf 125908377182341) (lf 125908377182341)) (node (lf 128108474425541) (lf 8560036937906308562980) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 12282159251) (lf 3473779) (lf 12282159251) (lf 12282159251)) (node (lf 12550840499) (lf 918839884616663104) (lf 12550840499) (lf 12550840499)) (node (lf 44535388921925) (lf 8191246156226359771144) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906726093) (lf 7674755358550294872112) (lf 15906726093) (lf 15906726093))) (node (node (lf 1302559) (lf 9150359765465805717532) (lf 1302559) (lf 1302559)) (node (lf 35737953542185) (lf 8486529214475047567450) (lf 35737953542185) (lf 35737953542185)) (node (lf 1744981) (lf 8560226075896518934540) (lf 1744981) (lf 1744981)) (lf 136905775456441))) (node (node (node (lf 1122313) (lf 3162407) (lf 1122313) (lf 1122313)) (node (lf 22542605918217) (lf 917544) (lf 22542605918217) (lf 22542605918217)) (node (lf 106115691389105) (lf 134701985955872) (lf 106115691389105) (lf 106115691389105)) (node (lf 999920078253801626) (lf 8560289131788860375062) (lf 999920078253801626) (lf 999920078253801626))) (node (node (lf 14026940553) (lf 3293521) (lf 14026940553) (lf 14026940553)) (node (lf 6936768500368374268044) (lf 1035926877858742324) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8486466157489704943750) (lf 1103500669249847366) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13208400238713586335782) (lf 8191327236412815376420) (lf 13208400238713586335782) (lf 13208400238713586335782))) (node (node (lf 14564139157) (lf 100064618266664) (lf 14564139157) (lf 14564139157)) (node (lf 99517816152213) (lf 1116998268758130752) (lf 99517816152213) (lf 99517816152213)) (node (lf 130306155323533) (lf 7674512144379207122956) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129454063665) (lf 8191327247407931654200) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14966841503) (lf 10469900316) (lf 14966841503) (lf 14966841503)) (node (lf 1531963) (lf 9150639028225121796196) (lf 1531963) (lf 1531963)) (node (lf 9003002018649834406084) (lf 6272631656766815633428) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16577716415)))) (node (node (node (node (lf 548883) (lf 3211529) (lf 548883) (lf 548883)) (node (lf 15235113123) (lf 1116987273641295912) (lf 15235113123) (lf 15235113123)) (node (lf 12685107357) (lf 1103503963624030216) (lf 12685107357) (lf 12685107357)) (node (lf 122609976631495) (lf 7453178242589612261398) (lf 122609976631495) (lf 122609976631495))) (node (node (lf 112711552868493) (lf 3326257) (lf 112711552868493) (lf 112711552868493)) (node (lf 89464347826477860678582280) (lf 7896071249239915102252) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 15235342531) (lf 1103478676869480486) (lf 15235342531) (lf 15235342531)) (node (lf 14967070879) (lf 7969903251635556663322) (lf 14967070879) (lf 14967070879))) (node (node (lf 46732801122309) (lf 3277151) (lf 46732801122309) (lf 46732801122309)) (node (lf 12819226791) (lf 128655075131446) (lf 12819226791) (lf 12819226791)) (node (lf 15638143113) (lf 6493929528659879837704) (lf 15638143113) (lf 15638143113)) (node (lf 66528037642343) (lf 8560145025396877279270) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 120409073901723) (lf 963875882433953856) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015777091763) (lf 125358553464916) (lf 105015777091763) (lf 105015777091763)) (node (lf 13893198023) (lf 891789696731185164) (lf 13893198023) (lf 13893198023)) (lf 1108019663920054450))) (node (node (node (lf 1409359877) (lf 3326223) (lf 1409359877) (lf 1409359877)) (node (lf 125906229436549) (lf 963872580610506792) (lf 125906229436549) (lf 125906229436549)) (node (lf 11732417495893935505438) (lf 1103472078591655956) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1549304248486510676) (lf 8560036930209727168534) (lf 1549304248486510676) (lf 1549304248486510676))) (node (node (lf 647215) (lf 3506491) (lf 647215) (lf 647215)) (node (lf 129205167022243) (lf 9150611975841031946284) (lf 129205167022243) (lf 129205167022243)) (node (lf 117111747289283) (lf 1103483075587145776) (lf 117111747289283) (lf 117111747289283)) (node (lf 15504007331) (lf 1044939574134423584) (lf 15504007331) (lf 15504007331))) (node (node (lf 117108525670533) (lf 3342697) (lf 117108525670533) (lf 117108525670533)) (node (lf 105564995961004) (lf 981886980865081402) (lf 105564995961004) (lf 105564995961004)) (node (lf 129206509478091) (lf 7305658325498614562824) (lf 129206509478091) (lf 129206509478091)) (node (lf 58830516477995) (lf 7969903260431649685546) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 103914386186389) (lf 1106032) (lf 103914386186389) (lf 103914386186389)) (node (lf 9076653869361651925158) (lf 14362214486) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6107603027) (lf 7231952416195958210572) (lf 6107603027) (lf 6107603027)) (lf 2023655))) (node (node (node (lf 11074183301) (lf 3293467) (lf 11074183301) (lf 11074183301)) (node (lf 88859811120685952419553286) (lf 1026937269984591912) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 12819292335) (lf 1103489670912180246) (lf 12819292335) (lf 12819292335)) (node (lf 1558297154224275530) (lf 8560145016600784257046) (lf 1558297154224275530) (lf 1558297154224275530))) (node (node (lf 3288473613) (lf 3260743) (lf 3288473613) (lf 3288473613)) (node (lf 97318390292621) (lf 7896161325630509187124) (lf 97318390292621) (lf 97318390292621)) (node (lf 56630687948871) (lf 1103509464403476536) (lf 56630687948871) (lf 56630687948871)) (node (lf 130307766132933) (lf 6789194542823244169252) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 14429905047) (lf 3375481) (lf 14429905047) (lf 14429905047)) (node (lf 12282388643) (lf 117660629778496) (lf 12282388643) (lf 12282388643)) (node (lf 1495237412451287052) (lf 5534689831825006821388) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 15906480301) (lf 8560262124484747264048) (lf 15906480301) (lf 15906480301))) (node (node (lf 6375612447) (lf 102265050841116) (lf 6375612447) (lf 6375612447)) (node (lf 11511056563710617616424) (lf 126459138850916) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 48933972254741) (lf 7674521155976508391444) (lf 48933972254741) (lf 48933972254741)) (lf 1121531563521802424))) (node (node (node (lf 1188972292462395396) (lf 3309863) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 57727649128487) (lf 1117018059967332392) (lf 57727649128487) (lf 57727649128487)) (node (lf 106115624304816) (lf 134704133701664) (lf 106115624304816) (lf 106115624304816)) (node (lf 14832853197) (lf 855768595756744730) (lf 14832853197) (lf 14832853197))) (node (node (lf 1543675923) (lf 3424597) (lf 1543675923) (lf 1543675923)) (node (lf 8707709974640019669132) (lf 837769593765707830) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13356277897) (lf 1103500669518282826) (lf 13356277897) (lf 13356277897)) (node (lf 128108608643271) (lf 8560054953404329705510) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 118759605059732) (lf 1105960) (lf 118759605059732) (lf 118759605059732)) (node (lf 9002857885867424759972) (lf 963882477960216652) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8117504253868195217548) (lf 6051207673089068548108) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 974931) (lf 8560181067388035842110) (lf 974931) (lf 974931))) (node (node (lf 1297054836638056464) (lf 9150611967044938924060) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 1414164371814629402) (lf 1103458883646619656) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 9003002018649834291348) (lf 8560036929110215540756) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 991297)))) (node (node (node (node (lf 1204357) (lf 3326217) (lf 1204357) (lf 1204357)) (node (lf 29140078370853) (lf 954862082686615592) (lf 29140078370853) (lf 29140078370853)) (node (lf 12685058221) (lf 1103473177566429196) (lf 12685058221) (lf 12685058221)) (node (lf 122609976533143) (lf 792716001010778134) (lf 122609976533143) (lf 122609976533143))) (node (node (lf 112711552966797) (lf 3473717) (lf 112711552966797) (lf 112711552966797)) (node (lf 32438747488291) (lf 9150503889449974857772) (lf 32438747488291) (lf 32438747488291)) (node (lf 1613893) (lf 1103492970520854566) (lf 1613893) (lf 1613893)) (node (lf 1859683) (lf 747687700647411744) (lf 1859683) (lf 1859683))) (node (node (lf 10537312403) (lf 3375461) (lf 10537312403) (lf 10537312403)) (node (lf 35737416622121) (lf 1035927977370370102) (lf 35737416622121) (lf 35737416622121)) (node (lf 1044953874094915720) (lf 738665108095631368) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 62129454227497) (lf 7969930279830390702118) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 981886983952629915) (lf 1026926277217255488) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 105015777091735) (lf 136353669906516) (lf 105015777091735) (lf 105015777091735)) (node (lf 1695943) (lf 7453223273088327909388) (lf 1695943) (lf 1695943)) (lf 2007221))) (node (node (node (lf 2483134469) (lf 3277077) (lf 2483134469) (lf 2483134469)) (node (lf 1026919682161262724) (lf 918839882200645672) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 106115691405487) (lf 1103483073708097556) (lf 106115691405487) (lf 106115691405487)) (node (lf 136903762043093) (lf 7453250300183650320406) (lf 136903762043093) (lf 136903762043093))) (node (node (lf 1433745) (lf 3277119) (lf 1433745) (lf 1433745)) (node (lf 1053944578930204834) (lf 8412535051706494795828) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 15369609413) (lf 1103492971191943216) (lf 15369609413) (lf 15369609413)) (node (lf 1876069) (lf 1044949469739221024) (lf 1876069) (lf 1876069))) (node (node (lf 1237015) (lf 3457387) (lf 1237015) (lf 1237015)) (node (lf 105564995944592) (lf 12483166266) (lf 105564995944592) (lf 105564995944592)) (node (lf 120410416439491) (lf 6494019600652427411464) (lf 120410416439491) (lf 120410416439491)) (node (lf 1630361895557480490) (lf 7231952435987167510576) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 103914386137229) (lf 125353386180708) (lf 103914386137229) (lf 103914386137229)) (node (lf 9076653868811560468630) (lf 1035945569556414550) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14295916739) (lf 8560117989505461846028) (lf 14295916739) (lf 14295916739)) (lf 16577781943))) (node (node (node (lf 73735) (lf 3490077) (lf 73735) (lf 73735)) (node (lf 127005875364007) (lf 1026938369496236072) (lf 127005875364007) (lf 127005875364007)) (node (lf 35738356228145) (lf 1103503964563554326) (lf 35738356228145) (lf 35738356228145)) (node (lf 122610379350171) (lf 8560181045397803286550) (lf 122610379350171) (lf 122610379350171))) (node (node (lf 5435957257) (lf 3195211) (lf 5435957257) (lf 5435957257)) (node (lf 130303739125901) (lf 9150548929844295155764) (lf 130303739125901) (lf 130303739125901)) (node (lf 12027736550504854511622) (lf 1103500668712976446) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 9003074085041039229124) (lf 7674638258362913259556) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 10134659209) (lf 3539321) (lf 10134659209) (lf 10134659209)) (node (lf 6863008549520194945170) (lf 8486484164185122619456) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 114912724082829) (lf 6124985642184786214924) (lf 114912724082829) (lf 114912724082829)) (node (lf 15772475567) (lf 7969876246530466807864) (lf 15772475567) (lf 15772475567))) (node (node (lf 4228112407) (lf 9150539909450900865052) (lf 4228112407) (lf 4228112407)) (node (lf 12953526455) (lf 128658296356966) (lf 12953526455) (lf 12953526455)) (node (lf 1531272257522401300) (lf 6789095454835348815892) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 2007261))) (node (node (node (lf 106507) (lf 3195179) (lf 106507) (lf 106507)) (node (lf 31339370061861) (lf 136347495825448) (lf 31339370061861) (lf 31339370061861)) (node (lf 4765294659) (lf 1103475378200330276) (lf 4765294659) (lf 4765294659)) (node (lf 14832738461) (lf 7231862351899992031258) (lf 14832738461) (lf 14832738461))) (node (node (lf 10403094675) (lf 3178841) (lf 10403094675) (lf 10403094675)) (node (lf 3288719399) (lf 105565330604086) (lf 3288719399) (lf 3288719399)) (node (lf 15638143175) (lf 1103503968992739416) (lf 15638143175) (lf 15638143175)) (node (lf 135805324288199) (lf 7674638259462424887334) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1269787) (lf 11543830572) (lf 1269787) (lf 1269787)) (node (lf 9002857885867424645268) (lf 13691125836) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8707854109071898083468) (lf 7453160222693544607756) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 679987) (lf 8560226103384309628990) (lf 679987) (lf 679987))) (node (node (lf 1335331) (lf 1116978477548830748) (lf 1335331) (lf 1335331)) (node (lf 105015911276715) (lf 134699301470216) (lf 105015911276715) (lf 105015911276715)) (node (lf 48934106488855) (lf 8560145015501272629268) (lf 48934106488855) (lf 48934106488855)) (lf 3187075))))) (node (node (node (node (node (lf 286725) (lf 3318163) (lf 286725) (lf 286725)) (node (lf 11476967587) (lf 954857684640038952) (lf 11476967587) (lf 11476967587)) (node (lf 855787295844221082) (lf 1103483072902791176) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 65426780905495) (lf 7674755343157132083220) (lf 65426780905495) (lf 65426780905495))) (node (node (lf 42334217805837) (lf 3457325) (lf 42334217805837) (lf 42334217805837)) (node (lf 57727112224777) (lf 98967589650476) (lf 57727112224777) (lf 57727112224777)) (node (lf 6644359235) (lf 1103490771363348516) (lf 6644359235) (lf 6644359235)) (node (lf 1576312102422429726) (lf 8560054946807259938842) (lf 1576312102422429726) (lf 1576312102422429726))) (node (node (lf 14161207443) (lf 3359067) (lf 14161207443) (lf 14161207443)) (node (lf 11879702699) (lf 117659958689846) (lf 11879702699) (lf 11879702699)) (node (lf 14027366537) (lf 6272523563778688778248) (lf 14027366537) (lf 14027366537)) (node (lf 16577781927) (lf 7231952430489609371686) (lf 16577781927) (lf 16577781927))) (node (node (lf 87421711769747) (lf 12080701492) (lf 87421711769747) (lf 87421711769747)) (node (lf 34638307680295) (lf 9150639015030982262860) (lf 34638307680295) (lf 34638307680295)) (node (lf 5302214727) (lf 6272586616372495335436) (lf 5302214727) (lf 5302214727)) (node (lf 2007219) (lf 8560226107782356140102) (lf 2007219) (lf 2007219)))) (node (node (node (lf 1597575) (lf 3293453) (lf 1597575) (lf 1597575)) (node (lf 88255274378863047984037892) (lf 1116991671687872552) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 35738356244535) (lf 1103489670241091596) (lf 35738356244535) (lf 35738356244535)) (node (lf 9076798002144061571222) (lf 6272631657866327261206) (lf 9076798002144061571222) (lf 9076798002144061571222))) (node (node (lf 918828892453707908) (lf 3424567) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 102816082665643) (lf 963864885774172204) (lf 102816082665643) (lf 102816082665643)) (node (lf 11953868503918561476612) (lf 1103478677137915946) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 6913024035) (lf 999889283538255904) (lf 6913024035) (lf 6913024035))) (node (node (lf 10537312389) (lf 3539301) (lf 10537312389) (lf 10537312389)) (node (lf 62126769446953) (lf 9150449853951027707962) (lf 62126769446953) (lf 62126769446953)) (node (lf 58829174317131) (lf 6493992579054663139336) (lf 58829174317131) (lf 58829174317131)) (node (lf 13282196226605860044840) (lf 6789194546121779052586) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 18143888236557) (lf 1026938371845161046) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015642841255) (lf 1117009263874408532) (lf 105015642841255) (lf 105015642841255)) (node (lf 1513271052884099088) (lf 6789167508031340363788) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 7986798679))) (node (node (node (lf 9463472261) (lf 3277079) (lf 9463472261) (lf 9463472261)) (node (lf 56628003282983) (lf 1026926274868150312) (lf 56628003282983) (lf 56628003282983)) (node (lf 12953575607) (lf 1103509461987557396) (lf 12953575607) (lf 12953575607)) (node (lf 16711885013) (lf 8191147084731138834454) (lf 16711885013) (lf 16711885013))) (node (node (lf 1433759) (lf 3195205) (lf 1433759) (lf 1433759)) (node (lf 24741897609229) (lf 7527136372163099492404) (lf 24741897609229) (lf 24741897609229)) (node (lf 125908377247941) (lf 1103486374658949176) (lf 125908377247941) (lf 125908377247941)) (node (lf 13134550210374361710628) (lf 7453232293481722200100) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 10256777044238822162438) (lf 3359091) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 3959873587) (lf 1116994970223247418) (lf 3959873587) (lf 3959873587)) (node (lf 1053962173263995074) (lf 8560081958509419560968) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 15772246187) (lf 7674701315354766327856) (lf 15772246187) (lf 15772246187))) (node (node (lf 990895282651873420) (lf 1035913683047612444) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 35737953558569) (lf 128657491050586) (lf 35737953558569) (lf 35737953558569)) (node (lf 14698569923) (lf 7674755338759085572108) (lf 14698569923) (lf 14698569923)) (lf 8120901689))) (node (node (node (lf 1237127) (lf 3326241) (lf 1237127) (lf 1237127)) (node (lf 8486322024707295297670) (lf 15301640232) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4362477601) (lf 134701180551200) (lf 4362477601) (lf 4362477601)) (node (lf 120410684874907) (lf 8560226081394077073430) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 11879456909) (lf 3211601) (lf 11879456909) (lf 11879456909)) (node (lf 130304007577741) (lf 136351522422836) (lf 130304007577741) (lf 130304007577741)) (node (lf 14430101703) (lf 1103503967650562116) (lf 14430101703) (lf 14430101703)) (node (lf 1892455) (lf 8560118002699601379364) (lf 1892455) (lf 1892455))) (node (node (lf 14564139159) (lf 3342721) (lf 14564139159) (lf 14564139159)) (node (lf 1387139475112755220) (lf 136352327729216) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 130305886871693) (lf 7231790286609372577804) (lf 130305886871693) (lf 130305886871693)) (node (lf 128658297176238) (lf 8560199078488010473528) (lf 128658297176238) (lf 128658297176238))) (node (node (lf 14966579355) (lf 9150566931048665137180) (lf 14966579355) (lf 14966579355)) (node (lf 16711622837) (lf 16643981424) (lf 16711622837) (lf 16711622837)) (node (lf 121510599237829) (lf 828743699054985236) (lf 121510599237829) (lf 121510599237829)) (lf 134156258083004)))) (node (node (node (node (lf 286731) (lf 3547567) (lf 286731) (lf 286731)) (node (lf 12013854883) (lf 1035922479140667432) (lf 12013854883) (lf 12013854883)) (node (lf 12953559227) (lf 1103492968507588616) (lf 12953559227) (lf 12953559227)) (node (lf 122610110881991) (lf 693636808134836246) (lf 122610110881991) (lf 122610110881991))) (node (node (lf 81000834017453136398098442) (lf 3244337) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 57728185999369) (lf 100067101294636) (lf 57728185999369) (lf 57728185999369)) (node (lf 15235326147) (lf 1103503965503078436) (lf 15235326147) (lf 15235326147)) (node (lf 14967070935) (lf 7674737332057157451802) (lf 14967070935) (lf 14967070935))) (node (node (lf 1220629) (lf 3162463) (lf 1220629) (lf 1220629)) (node (lf 11745452199) (lf 119858981978166) (lf 11745452199) (lf 11745452199)) (node (lf 15638143185) (lf 6493920521460625080328) (lf 15638143185) (lf 15638143185)) (node (lf 62129454243941) (lf 7969822193439333613606) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 120407060603027) (lf 12214919222) (lf 120407060603027) (lf 120407060603027)) (node (lf 93696104730989123407855654) (lf 119860995244116) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14027448519) (lf 738667307118886924) (lf 14027448519) (lf 14027448519)) (node (lf 1859795) (lf 8191327260602071187536) (lf 1859795) (lf 1859795)))) (node (node (node (lf 873787397950718084) (lf 3244303) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 99517413499013) (lf 1026920777309929512) (lf 99517413499013) (lf 99517413499013)) (node (lf 96111964126363120197550110) (lf 1103500665357533196) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1777753) (lf 6494001593950499291158) (lf 1777753) (lf 1777753))) (node (node (lf 385035) (lf 3391803) (lf 385035) (lf 385035)) (node (lf 129205167038635) (lf 11543642156) (lf 129205167038635) (lf 129205167038635)) (node (lf 13758931139) (lf 1103500667370799146) (lf 13758931139) (lf 13758931139)) (node (lf 15369789603) (lf 891809487940616224) (lf 15369789603) (lf 15369789603))) (node (node (lf 14295408773) (lf 3539303) (lf 14295408773) (lf 14295408773)) (node (lf 106114751783085) (lf 954865383100809274) (lf 106114751783085) (lf 106114751783085)) (node (lf 99740291233317385788735498) (lf 8560027915313891016712) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16712016101) (lf 7674737340853250474026) (lf 16712016101) (lf 16712016101))) (node (node (lf 1279038238836817932) (lf 15436144742) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 135802505322663) (lf 9150566962934502342742) (lf 135802505322663) (lf 135802505322663)) (node (lf 114912791199888) (lf 6789194529629104635916) (lf 114912791199888) (lf 114912791199888)) (lf 16712130791))) (node (node (node (lf 10000375941) (lf 3195163) (lf 10000375941) (lf 10000375941)) (node (lf 88858040197222780681601030) (lf 1117004865827602472) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12819325111) (lf 1103475377260806166) (lf 12819325111) (lf 12819325111)) (node (lf 1794139) (lf 7305766419586253045782) (lf 1794139) (lf 1794139))) (node (node (lf 1187857) (lf 3162439) (lf 1187857) (lf 1187857)) (node (lf 1351106279510409228) (lf 864790092018352180) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 8412670172895966150788) (lf 1103496270263746616) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 128108474425509) (lf 7453250307880231714852) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 14429642899) (lf 3506547) (lf 14429642899) (lf 14429642899)) (node (lf 12148170915) (lf 9150503900445091135552) (lf 12148170915) (lf 12148170915)) (node (lf 44535388921869) (lf 8191291192222633558024) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906726061) (lf 7969930285327948841008) (lf 15906726061) (lf 15906726061))) (node (node (lf 2214846491) (lf 9150395794262824747036) (lf 2214846491) (lf 2214846491)) (node (lf 66524816023605) (lf 9150612001129799385178) (lf 66524816023605) (lf 66524816023605)) (node (lf 48933972369477) (lf 8560262104693537964044) (lf 48933972369477) (lf 48933972369477)) (lf 136904835801273))) (node (node (node (lf 9740061023700435124228) (lf 3211559) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 57727112241189) (lf 16643981352) (lf 57727112241189) (lf 57727112241189)) (node (lf 106115557171377) (lf 134702522892320) (lf 106115557171377) (lf 106115557171377)) (node (lf 990912328639266970) (lf 738675003700281370) (lf 990912328639266970) (lf 990912328639266970))) (node (node (lf 14027202705) (lf 3342673) (lf 14027202705) (lf 14027202705)) (node (lf 8707709976289488486564) (lf 9150639001836842729524) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14027382981) (lf 1103503967784779846) (lf 14027382981) (lf 14027382981)) (node (lf 108203214755541699262988326) (lf 8560262117887677497380) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 14564139145) (lf 100059182333963) (lf 14564139145) (lf 14564139145)) (node (lf 103916265447589) (lf 116561923440716) (lf 103916265447589) (lf 103916265447589)) (node (lf 121509793800333) (lf 7969660049559096819724) (lf 121509793800333) (lf 121509793800333)) (node (lf 7583965233) (lf 8560262128882793775160) (lf 7583965233) (lf 7583965233))) (node (node (lf 999903581552459926) (lf 136349911810076) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 34638576115755) (lf 1117018059967430756) (lf 34638576115755) (lf 34638576115755)) (node (lf 9003002018649834406036) (lf 6493992585651732906004) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1827007)))) (node (node (node (node (lf 548899) (lf 3227913) (lf 548899) (lf 548899)) (node (lf 8338730055520019054755) (lf 819754091852234792) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12953559221) (lf 1103509461182251016) (lf 12953559221) (lf 12953559221)) (node (lf 122609976631447) (lf 7674539171474529533974) (lf 122609976631447) (lf 122609976631447))) (node (node (lf 95118293049477) (lf 3375413) (lf 95118293049477) (lf 95118293049477)) (node (lf 89464347826477860678565896) (lf 105564659515436) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 14161633475) (lf 1103483074916057126) (lf 14161633475) (lf 14161633475)) (node (lf 14967038159) (lf 7969930273233320935450) (lf 14967038159) (lf 14967038159))) (node (node (lf 10182836931262867980292) (lf 3318163) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1433767) (lf 12214730806) (lf 1433767) (lf 1433767)) (node (lf 1044953874766020804) (lf 7305586267904576503816) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 62129454243881) (lf 7969876236634862157862) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 120409073868947) (lf 12885426183) (lf 120409073868947) (lf 120409073868947)) (node (lf 101717107957927) (lf 126458065109076) (lf 101717107957927) (lf 101717107957927)) (node (lf 14966972619) (lf 6125057699778824273932) (lf 14966972619) (lf 14966972619)) (lf 2040053))) (node (node (node (lf 2483101701) (lf 3178773) (lf 2483101701) (lf 2483101701)) (node (lf 810742502000967812) (lf 12482723880) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 11732417495893667069982) (lf 1103473178103300116) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 189124053770326) (lf 6494019608349008805910) (lf 189124053770326) (lf 189124053770326))) (node (node (lf 81605370723245044590002182) (lf 3522875) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 837765199746654370) (lf 9150620983040286703660) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 125907840311491) (lf 1103486374122078256) (lf 125907840311491) (lf 125907840311491)) (node (lf 15772442819) (lf 936857579513495584) (lf 15772442819) (lf 15772442819))) (node (node (lf 117110136348821) (lf 3359083) (lf 117110136348821) (lf 117110136348821)) (node (lf 97318457409680) (lf 125356808634426) (lf 97318457409680) (lf 97318457409680)) (node (lf 120410282221763) (lf 7674593206973476683784) (lf 120410282221763) (lf 120410282221763)) (node (lf 199018786078794) (lf 7969930282029413957674) (lf 199018786078794) (lf 199018786078794))) (node (node (lf 121506572230805) (lf 917515) (lf 121506572230805) (lf 121506572230805)) (node (lf 9076653869361651925142) (lf 136353804124246) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6107619411) (lf 7453313345080875483148) (lf 6107619411) (lf 6107619411)) (lf 2023639))) (node (node (node (lf 13221666949) (lf 3326235) (lf 13221666949) (lf 13221666949)) (node (lf 88859811120685952352403462) (lf 116555749425192) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12819292319) (lf 1103490770423824406) (lf 12819292319) (lf 12819292319)) (node (lf 1558297154224275482) (lf 7453367393773962166294) (lf 1558297154224275482) (lf 1558297154224275482))) (node (node (lf 5435957261) (lf 3293511) (lf 5435957261) (lf 5435957261)) (node (lf 130304007577771) (lf 116560312827956) (lf 130304007577771) (lf 130304007577771)) (node (lf 12027664488512300269574) (lf 1103489673596534846) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 130307766132901) (lf 7231916400593078714404) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 100615985488019) (lf 3408249) (lf 100615985488019) (lf 100615985488019)) (node (lf 12282388627) (lf 963875880890449984) (lf 12282388627) (lf 12282388627)) (node (lf 114912724082885) (lf 5682263784414951669772) (lf 114912724082885) (lf 114912724082885)) (node (lf 1067481769849749676) (lf 8560145035292481929272) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 2080595991) (lf 9150422815860589019164) (lf 2080595991) (lf 2080595991)) (node (lf 106115288719541) (lf 128658162139236) (lf 106115288719541) (lf 106115288719541)) (node (lf 1531272257522516036) (lf 8559964871516177481748) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 9187586568371679461560))) (node (node (node (lf 1188972292932182022) (lf 3326247) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 31338833174537) (lf 126451354222632) (lf 31338833174537) (lf 31338833174537)) (node (lf 106115624272048) (lf 134704670638112) (lf 106115624272048) (lf 106115624272048)) (node (lf 14832853149) (lf 891797393312579610) (lf 14832853149) (lf 14832853149))) (node (node (lf 1812111379) (lf 3490133) (lf 1812111379) (lf 1812111379)) (node (lf 8707709976289488437388) (lf 9150422830154240180278) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14564335815) (lf 1103509465611436106) (lf 14564335815) (lf 14564335815)) (node (lf 16577798375) (lf 6789194543922755797030) (lf 16577798375) (lf 16577798375))) (node (node (lf 972878684649324680) (lf 125353386082344) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 9002857885867424759956) (lf 9150548943038434689100) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8707800064226900869260) (lf 6272568601973985820684) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 974899) (lf 7674755366246876266558) (lf 974899) (lf 974899))) (node (node (lf 10625612834976808796176) (lf 1035913683719208988) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1414162721943142426) (lf 1103463281693196296) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1761367) (lf 6494019607249497178132) (lf 1761367) (lf 1761367)) (lf 925761)))) (node (node (node (node (lf 1335429) (lf 3178765) (lf 1335429) (lf 1335429)) (node (lf 55528357437477) (lf 12080021544) (lf 55528357437477) (lf 55528357437477)) (node (lf 12685058205) (lf 1103475376589717516) (lf 12685058205) (lf 12685058205)) (node (lf 135804653068439) (lf 855766396733489174) (lf 135804653068439) (lf 135804653068439))) (node (node (lf 774704907479523460) (lf 3506485) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 90067113590792198824411146) (lf 7896161321232462676012) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 55531042086981) (lf 1103496269055787046) (lf 55531042086981) (lf 55531042086981)) (node (lf 6913040483) (lf 792723697592205344) (lf 6913040483) (lf 6913040483))) (node (node (lf 12147925139) (lf 3391845) (lf 12147925139) (lf 12147925139)) (node (lf 62126769446959) (lf 9150620988537844842550) (lf 62126769446959) (lf 62126769446959)) (node (lf 1044953874766020744) (lf 747672307484590088) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 66527500738601) (lf 8191291208715307974694) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 981886983818403986) (lf 14228185172) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 135802505339063) (lf 1026937270790029396) (lf 135802505339063) (lf 135802505339063)) (node (lf 1827023) (lf 7969732107153134878732) (lf 1827023) (lf 1827023)) (lf 2023543))) (node (node (node (lf 4630618117) (lf 3326229) (lf 4630618117) (lf 4630618117)) (node (lf 8412526040113556504708) (lf 954868679756480552) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115691405471) (lf 1103489670777962516) (lf 106115691405471) (lf 106115691405471)) (node (lf 14564384981) (lf 7674611229068567592982) (lf 14564384981) (lf 14564384981))) (node (node (lf 1695889) (lf 3309887) (lf 1695889) (lf 1695889)) (node (lf 1053944579064422562) (lf 8486322028001467220020) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 13758931077) (lf 1103496269726875696) (lf 13758931077) (lf 13758931077)) (node (lf 57731139264581) (lf 1044953867785797664) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 47832446984211) (lf 3506539) (lf 47832446984211) (lf 47832446984211)) (node (lf 1466419) (lf 136351925076026) (lf 1466419) (lf 1466419)) (node (lf 129207314768067) (lf 6789194527430081380360) (lf 129207314768067) (lf 129207314768067)) (node (lf 15906726091) (lf 7305739412282139934768) (lf 15906726091) (lf 15906726091))) (node (node (lf 121506572181645) (lf 136348502524016) (lf 121506572181645) (lf 121506572181645)) (node (lf 1515577) (lf 9150621006130030886998) (lf 1515577) (lf 1515577)) (node (lf 14295916691) (lf 7453340366678639755276) (lf 14295916691) (lf 14295916691)) (lf 16577650871))) (node (node (node (lf 188423) (lf 3178785) (lf 188423) (lf 188423)) (node (lf 819750800901554310) (lf 117655261069352) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 35738356228129) (lf 1103509462121775126) (lf 35738356228129) (lf 35738356228129)) (node (lf 121510733373595) (lf 7674755344256643710998) (lf 121510733373595) (lf 121510733373595))) (node (node (lf 3288604689) (lf 3244363) (lf 3288604689) (lf 3288604689)) (node (lf 103915728511141) (lf 9150566944242804670516) (lf 103915728511141) (lf 103915728511141)) (node (lf 98531217821735768159698950) (lf 1103509464806129726) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9003074085041039229092) (lf 7969786163542802956324) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 12416376981) (lf 3187075) (lf 12416376981) (lf 12416376981)) (node (lf 1482805) (lf 125357211287616) (lf 1482805) (lf 1482805)) (node (lf 121509793849541) (lf 6272559594774731063308) (lf 121509793849541) (lf 121509793849541)) (node (lf 1925327) (lf 8560172056890246201400) (lf 1925327) (lf 1925327))) (node (node (lf 6375596055) (lf 117658213859356) (lf 6375596055) (lf 6375596055)) (node (lf 136902151184567) (lf 15435956326) (lf 136902151184567) (lf 136902151184567)) (node (lf 119311307530437) (lf 7305604288900155785236) (lf 119311307530437) (lf 119311307530437)) (lf 2007229))) (node (node (node (lf 221195) (lf 3244331) (lf 221195) (lf 221195)) (node (lf 26940786647049) (lf 6715425585324827770924) (lf 26940786647049) (lf 26940786647049)) (node (lf 5033730115) (lf 1103478676735262756) (lf 5033730115) (lf 5033730115)) (node (lf 995415378645057692) (lf 6272640667264605274138) (lf 995415378645057692) (lf 995415378645057692))) (node (node (lf 12013707411) (lf 3211609) (lf 12013707411) (lf 12013707411)) (node (lf 4228259887) (lf 9150449851752004452406) (lf 4228259887) (lf 4228259887)) (node (lf 14564253833) (lf 1103509466550960216) (lf 14564253833) (lf 14564253833)) (node (lf 128108608413863) (lf 7969786164642314584102) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 50031738724379) (lf 1026915282100977708) (lf 50031738724379) (lf 50031738724379)) (node (lf 1499191) (lf 136353133035596) (lf 1499191) (lf 1499191)) (node (lf 1695823) (lf 7674521151578461880332) (lf 1695823) (lf 1695823)) (node (lf 1666396739890462770) (lf 8560262132181328658494) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 2617548835) (lf 819749693805658152) (lf 2617548835) (lf 2617548835)) (node (lf 105015911276699) (lf 1103472077786349576) (lf 105015911276699) (lf 105015911276699)) (node (lf 52232641470535) (lf 7453367392674450538516) (lf 52232641470535) (lf 52232641470535)) (lf 3195139))))))
set_option maxRecDepth 524288 in
private def p42412 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x39c0e55103919e204a403c05d0106201c8735101909e234287fc949125543f685681f8a1f7017487d407780ba01da87dc81300ed43e602e827700de001c127507ba0f602da87bc301208943d6077882a91bb258446e482b860e0332039c05d016e20ac4af881300e6001c15d507d80ba43d2469c0b720fa0512417c0b7105620bc4af89531026234c87ac0710012135a879c06906120332878c077213207e2870c05d21c143be22d8436a1db0e2c82a50eb817e0cea871d0e30a9143a6019808c9003036c2c38800a1cf160402e848509b1439602e84d8a1c7009c06650e1801201c241ac835016d437e02e8144a1bb05441db50db884e07ca86cc81711d12006146805d1001258e41580b685770aec128494992c625243bf50d780ba09b401b806ea1ab0fc421750d3902e223a868d03d00ed433e06c827305fa4152866c05d007201c2865c4610659415602e9085122e21d41278013000e4152842c05d10362124842507ba0f6095245ec9411179416e05b905b03f1432683f8850a0cb006405b90650ffd220648b88809193254c46450c7840e0bca46cc8c111b1431645f90c3922e2152812d025213d21b643680b6a183014416d90bf840e08da416c82d016d419e1f880b720ce06027ddc0b70b4e3eec41550bd806a017406c81a500e220e408b50bba13207ca85cc39b08e942de1029072a16b0174068808900e242ce40b8822a16303e40a1429f87e20a7a81bc069206d42be040829e9133258c44c48af92c622ba856d07f10c542ae47788c11051209e4408917104d42a607382e10665423e07382e1211d429e184825ea14b227443cc94510f1203640688f6a06f0c2481b4833906602da479c96311e5428e1a18362a1430d0c1fa509f86860d8241cc83912c2205284ec5930199202e072880aa12b0d0c84a487d816e419443e487b92be21ea84dc95310e14266431881792a6205a84bc05f016e41f40a5509586c2405c1fa48ad92ca22b2446c87d111a0caa44cc89906c120864b08820a07f40fc19550938d8a41263bf904912394246074908f80a2027a844c96110f941ee83d8870a0f30184844486d9056257c40f480b808e027a403c8d9016e202c41a47fd90da21d43fe88071026235c83c508d905e02da400c0b7105620bc3fe88011026234c83cd07900e5422e4a988d2a113080c1285087890a181426f480580be2012422c05f01b60a2405b882b105e1ff44008813108a42160378005028522364b0888ca107017c0a150818b1a0332402c805016d41fe4a98844a0fb211483dc953105d201640288309127201c449507980121362420c95f108141de02f803701b241d6037903d816e40f44095073862a01a41cd825e90a725044294847919e217a402c805108e050a828d05110d941c60eb8142a0df0c541dc506d92be21b2427c961109d41ae10382be919f257c4675069816e419e427906592c220b2831c85f03e94186030827108ca093c0f9886d12be217a82fc1f320bb02dc82dd03d10bd416605d8332a0af211c4a08872a0ab050c0379053908241464af8812a09f07cc08b904d90c2412e4b08838a09325944a35047900e21d249cc96312710aee43a80b7100e20ca120c311057508e611c801f04814116101824ea087040c0d05041865240fe05b888b207b257c415503b809e027a81cc069062a40de102825ea06b00840168236a06703ac19b50318f7e0f740aa8355076d22a63cd84bb0cf217b2407c80f1151405e80b88aca05f1e6c31e87d4a05b083c1088794a00b106c802495b8f2e191c39687d0901b20344ad502b82aa0ee2814c0930af9409e0bf81aca04b255c811c963113140863ce834b06ed407e7e7802ea03b014411d501b882a04a480d48a392ca228a80dc797069a0f9c1bb50198f3616e431f867b025617ba80bc965112d40562da85d892970d04124838e920f252c3bf48f592b223d2408c811120e195245ac90d123622d2809c965120d404632b900f8efe24244ac894aa01b101c20483590571402e8038794a013216c44dc9591135401e014802b0d75401633e8ffea0070854800c31305713ffe04981c69ffb106c3f34ffb86220ada7fcc30f05713fde33c8751098e15ca7fac74d0cea14ec2b94ff38f321b743f085ec9fe316cc2eb4fef8412081c2054fed880e102c1038feb86220ae216cc20705b20ada7f4c441080d18ae248862a9fcf165424885489fcb21b44af888a9fc7104c2054fe18f6e18a27efc59b03d6187434d4fdd92be22e27edc4190fcd3f6600480050002160c2fe84d7028a3f5e46a86fd9282211a37ac6f50dfa1e527eac411069a0dd27e9c1eb0c3e1ee40ad4fd1818a00ba7e7c20904161e527e6c5970a913f2e03587d10f5e1ec42764fc98b3e03327e3c1010b953f163d787d69f871edc5db490f92be243a3ecc7970fb13f065ed8fbf8f2e1eb43ea4fbd919e3eee4af88e48453047c114802e8c5716542a046258c561e2c3124fb98916155c7dbc58d0a813ed611a822d005d3ece3aa87851f6319f421087e69f5f1e1420d8fad8cfa1f9a7d5c31305753ea610682b68e7714a439d491f92c6247a7d3c7930f16078c0f283b69f4b14a432c4fa38e123e5a7d0c10b03893e7e085819a9f3b1e3c3c5870b062e097a7cdcb9b0c622ed27ccc5bd0b7e00ba7cbc20d061e099a7cac5b70ca9) (ReplayFast.packedGroup 6 0x3e7a09bc059047608e40168137099d47861c19082a3bf0c2c19b51dd811245f40fa51db82120d340cc51d988c2074c85d51d783ba0e2c84151d582b618440bd51d38472107c8e8c23904760d3c1bb51cf81ae00fc2a9808ca2ef1d2c8bb51cd833206740858668a397204c03751c9806e01ba896c6b92259471e01580ff0202471627691c38e021c143ca51c18d761e528dfc67b0fcd46f6276851aa37712542498794a0cf020418190669063020418183f1106146e68288250a2b7456c1f951b7922a1a22172c2e5037a202a47dc8fb10a125660198958a36b07fc86b9051049d46ce1a58374a36303bc19d51af8b3613b28d6c1a703e546ae2c288daa353019c0f480cca34f11bc3f351a58066154c8d1c071234342cc045519f800a01c28cec74d0e91418e4209062a3371aac36e5199917e10da8cbc30d066d46560689193806601c28c8c64f0309463e01b8070a283423c1759140a31b0fc40ec8180a31710fc0665189861607b4886518783da3f228c2c63b0b7222a28c1c47d09ad46063a782f4a2ff03ec0ad513183d2019c898517d904221828bdc385226945e6128801709b13f2618c8fc8a2ef1aac3a451759076208a8b9d0d90b4545c603b916fa13207d2413c03301a2209a8b6c34307e545ae2a9808aa2d31be42765167828a415c12b48038dfa200a8b2c1bd0fcd15ae07481bf0ad602828b1cfcf047545863cb87e6a2bf18140a5515d91b6418a8adc8b70efd45662ea8118a2af3fbc11b5155828a43240c15153907a200a8a8c48909d9439684d90e4a29f080c836887b049e0a941bf83ed08b1453633c87e6a297202444b51498dd6451e23e84d8a28b163c27642f18b3a0332176c2f10fc60bb2446c2fb111a0a828a1c8e50b4545060de81bf0fcd44fe0f9913d90c623ee40b80708c13182447d894c9023204444b513b902601c289cc3ed08b61162899c81700ed4496407877ea21f03a42b480a2a1f31d3c17948278112209c15050f18dfa123e40c8070891b123c246879485d701441758571014543a61759132a1cb076c2c2908ca1bf076c46d50cf80de414c89a50cb8632116285ec8a3112d21fe06d82fb006e0b0c10082a110fe42d640b806ea10f411c40d8076877743dc43986fd22690ece1d9878d0775418606f9060a0f70174878486d80fa21b215dc061057541de030907a9fa7036487c480181062002403c587100d1ff603187fc9f97074483b4229825a08a214fc081053d259e06e85a292cb16142d3496385fe432a4b0c589210d257e07b90bc92b301f485a49538f2e3f2a0a1c1d102852546035910e929f074486f494583a2433a4a0c58321c924f603e90e8926f019c7e9406f80ba01ba03ac05d00e901c602e8070830301fc0c0424f80c2093a046c07d01190a8604082a0830701fc0c1418580fe061226dc06309b5136603184d8811301f4044452d810614b226bc06309ad137e03184de89bb018c26e425380c2094a12bc06104ad0946030825084ab018412a414b80be052a0a2c05f0289051e02f81468293017c0a4452b810614aa045c07d0115023e03e808e854b0204152452f810614ba151c081054524c63cb9124920f256448348a792b2229a490c9591241246e4a989309203254c480483b92a620ea46dc95f12c51fee4af87fa9187257c46d48b7918622da450c8c3114122264618888921b246c48648fb923623ea47bc91b11ed217648d885c926b251449e492d928a24b2491c945124520264b288089253259449b48c192ca24a23fcc8c10ff124ce46089349233230448c490591822412477c8c111dd233646088cc922f245c49948ab922e22aa435c91710d524564a08914920725044814865928221923ffc9610ffd231e4b088c690d3258443447f992ce1fe23bfc9510efd25364a7877e928f25343bf4809928e1dfa00cc8090031200e40180188fff1ffc00c47fb8ff6006285dc0d900ba42ea89bc3f103b20c0c21750f780c243da89ac0f920e3017c838512f839e44ba853c069214d256e3d7895aa05f1ec48174fc58f2e3f1236fc7990dbd0de63ce837886f71e741bd4fa380d23e8a12fc06904bd099e034826684c701a4131426180d20982132c06904c91f463cb87d08bdf1e6c2f7415b80ce056a36ec7990db91b963cc86e48dc31e6437046e38f321b8a2fac79b0be917c63cd85f08bdb1e6c2f645f38f3617ca1bbc79d06ed0df63ce837c86eb1e741ba47d38f2e1f4a3ebc7970fad1f563cb87d49fab1e747ea4f9780d23e5a899c2e90fcd44c618c909ca17742ec03750c38582430a897c07f01ee06940c0512d8d6e00ba895c74d0fcd44a644e8887928a221a45cc95f117210d20e1c7510fcd07060e187e50381449e3aa82eea24b19043d887d0a2470bfc06f8461065142b685681f2a1ab1d542b950b183b201841c590b0a1870d7c11b44ed80d613b2822d085117f245c45f4871860a01840ec90d510e2411243ad0c310e944861c2905490e321c44a988ba91c32304470484d92be213288fc07d01aa0b2401e8088828703d40a1511d8056133a88dc1e7221944662d391178fee07e288ac02d099d444e2cf90f2a223081411d487d89d618a2418c87d054902de41880b6a21f03bc2c780cca21b03bc885c591019921b6436808c907b250441e510988c207ca883c317019a03a40e55105819a)) (q (ReplayFast.packedGroup 6 0x30c05c833aa7330b441995397888225fe207847492f725ec10e822112fd4e5633b87e6a7274bec851539180d2019c227835307794e3e139826d1da94e363a98231271749641ba538980d2019c1a583b8a70f1d4c372538580d601a49c1c6a90e1541f640c88d520f91ff63fe8250a7031e3c3c98216a6ff0afc15c937d86a64dee2098406a6f319dc0e553778cf617b29bac4d9016a09429b9c5a3216b42d447453718042009c0168f990be1237e46488dea6df1bfc96d536d8ac64dae2458540a0bf074c22f905ea52b110494a5369a05a097a196c45d05160cb29b3c4151f594d963288184a6c7170c9b0c4990f294d7e05c848b00ae00ba9aec6650c554d6e18082568bd3015c26785e90a3d4d66083861902b547ae33a853323d545560eb80f9034a45529abc4cd00aa1b8a9aac0fd03414d4e2cc87430932150a942c73b127f24d4485490d9252225a3bac7a10f461e943ba87730fe61fd4942893f121a26d45ef8b17176a2d949a084470d021a3c34c869717921d943ac86570caa03345f1817d0a522df480289ed02fe2cf41a9840f080d4a164da8bdf162e2ed45b293410d1e1a6434b8bc90eca1d640668be30e6e1ce4294829916fa4a14557829b167a49e620792788d7f225c450880912ba1afc3e54989a6a625dc10e8988a6a7088c10f896aa6a301a4066534f868e05fc808534d881e1f9a9a5c5b926931efc3ca51458a3a451429053478c8e22a29a2c6a10d854d0e3ba877725fd4d063dc84470fe14cfe29d857aa6471aa4991533d8f7e188a092c351024a0dea99dc9290e6d4ce63518736a66f10843aa809d05e54cd625984c5005d447600e911ca667014c053533187960924789532f8d424cb6362925ba4b6249a995c64d0fb14ca63d7872d0fa54c9e32587d4a37346e403753259e5a36f41628f44a6471cac36e5321882e0dd272cc24921fd35ee72c8d7f0a9a35ea72cc54f0aa2396298fc7af0fa54c763d6931b8c9a1f524a6c94d263323dc2eb531791ee25326f3c6430c4d37766f38ddd034e358a977d2ef113d4c56362931392462272988c34106c54c3e3dd887ca61b378c0d38d5aa6171a8436253098a521cda983c71d0d894c16350829b0e714c0e2948654a60318f42dc87b1248e18a427987d0a5ff176497ec36325f7228447c52f9853639fa97bc65725eb1a043f846f38de61e52459c93511654bce10f9274a413161c90452f1915e2292921c79d24854bbe47b85d8927b00cc03890b312794bb620d84729b1b06ac0d28d8ca5d71ec432287d4a5d30c3c1068260a5cf4334972d05321054b8e18492daa5c3014c05152df842608543ca52dd81020bec41952db840a098296cc0ef0b5d4b5e07c88d2a5ab150c2a4867524d54b4e041858911b54b4614692bf1e254b3e18281e12119089613681ff04494b3630c849309d94b2e06d80dd1db936fe2a685531b7d4b260f2840103314b1e0778e9ea58b0c1c16892c3840e0ada95fd2bf1a8e09dc78152c19b7a00ec6fd52bf851609c41448d3aa57b138c01752338b8248ca364c6a10d914aee2a7854d1acd47ce8f984d6a57318dc482881ca56f160c90284dca56b00cc959c54f01154ac6328852aa55f1c2413352ad90a6209404552ab83ae03e40c052a986161162953c0d1006606a49518070a54b166c06652a3a1660222950c0dd0b02234a8acc04322b14a7e18880cca53b3ee46b5529b81b601c294cc5d50c6520e62ea883900e14a5e08483ff252b1a3c0d0529381ea03e46ab483990720462948c56d0b5d4a3e08481a0a51b1ffc40a528b806a01c2469c05f11a543260eb818121920512944c059005d4a1e3de8794a50b0cc420c8755012a0bca941c2fb04020b0c150528183c6040c0ad527f83ca10041888458a4fb10047fd527b86120cda19ec0e701450cd619e80bd066949e621d8353080949de33e809d03952ba65749277144e1c7457552778e421c6c5104ae995e2289438f8ae8a4eb1a7c362527391822472849c69f212549c60948376a4df04c4936c3e306ed49ae2e0866aa4d303f40cc5267897617d2932c5bb1151498e2dd85eca4c303a42d7525f87d21f5292ec0e90145496e4508360a4b31e4437152578ce616ec2f7525591e6247c36187790bad494e2dd85f2a4a30f8c1be524f83220722926c7bf0c59492e3df83b6a4931304923c5b90be149162dc85eea487105c3f35241882e0dda91fc4c70dc548f680b90a2a4771efc0aa83b6a4730abc7f152378cea14ec33452358cee48ce0c8866a9fe713047f952318952231c4734135826a17ca917c6af0d5a00ba916c5bb0cd148ae20987e6a45304ac2f75227822606ba912c16d0389488e1578404a4430d0c1fb521f840e0ae23f6c7ed080d48762da8658a437018446b908b208e42340078250a4330d7490bc01d046d485680280cca42719d433750ffa1fe1bb28bec1f322fa0222908c0530141483e1f88438a41b0dc402a823ca4170a34904c485240f1364902d10300dd480e02f860512c23f5c0a552018076017c06991ff0286210440f51ff835602228fec79d0f3208f28fdc03901b60a3403751f985fe118441988bf085d47de06a8551007e02328fac03909b247ce8818070a3e30c2c23691b0a3df011c05051ed861a164c3b351eb8d1a47a62e08668a3cf078c0818198a3cb1d542bd51e38cc6) (q (ReplayFast.packedGroup 6 0x9dc1c280751026233c83684d9016a09529f0c47d09b54f7e8bf817aa7bb03a405251238586448a9edc59906261d1c3b347fd932a1ff29adc20326b54f663db85c10d1e188a935c68f24d54f5e02a813a8d93127c36453d581d60cea9e9c40b05a23fb27e4c06501ca3f2282bd057029142b607c81a701a642b29e8c1ff060a093a8f7c0e523dd4f3e16886d9279b081c11d53cb8b7619aa9e4c1e724d14f1e35a802ea78b11fc2a6852aa7871d1c96a4ff9841a3fe21b7c1e508020c441ce810302b611640b381a10b824a543db86228497092c139836ea7831bec13253bf808a478636084a8a15b074422f90ad23c14e3620e938ca77b036c03753bb80ce0ec41d5902d0f2a126401753b996a218c45b353b7855e0bba9dac30904c14ece33e81caa72306ac9c853b18cf217ca9d7c7850f0218b29d6c5b50bad4eae8238250a753193c34d53a78cca066a16cc3f905b14b76857888125b94e961bf927ea74706ac8bec0d322f93db63028f6d273d4e860338176a73f077c9cec60502894e46164808880370b7c00d538983ba350a1b7c26d1db1006e00d802506de08da92dc1ab24b54b5e04082030ffd496e069808aa40f1efc1de51f5823220ec42851b58aa2022a4cec03b01a626728bac06702e545be36e90798f1e17ca832c38b12893eb6164808c9f1f46dc46a4f8983fe093a7c2c41503353e0647c88a106cd3db642589190d113d4e3ba87ca9e43080c15d4f1fa6261b2a78cc30120f13bf613691b488df11bc8d84efb8f5a1f4277cc1d103f13bb63dc93909dd345bc86b4e778f321d447d64e698fe626d2732c7cb10122552406c80d0f95365646a908b0dfa423400681449b171aa436f4d518f1e1e243144d479a8e34ea6a1c30521d934de81183669a3319e492249bd8eaa3f6a4cec1ab133926ae4d58e77035236524d5c1ab034a362a4d4c8412105269e3aa809d0af9268e242852a9343075c96b499f84461b2a4cec08b22ea04624cac017000e481a4c5c89b06c126062a584ce92db0e144b64977807201c44b9c4a9118e20524b8c69f0d85016e326805a92d719d492141418ea61f9a02dc14100b61ec47df83e907ce1f444c5897480b7050402d85a113023efc3d683e907ce0f843e8898b12e625ac4b683410e5e25dc3d687d10e1a3efc1df806b00ca1464396849d12f21a7c3618d19124a25c447b8ff09317030c05c806900ca006c012872f047a262c69c8d2d04d20cec6a1498b818602e4034801b004a08f44c58ecb04fe0cec77f498b818602e4136827306763b7a4c0c14100d2019400d80251aa23c844ba827704da09ec7b68eed13523e4a0a0c9750282019c03283e702f10f6e3d983db271105060a0897b87d23efa0a0c14109ab1ecc1f087d48283016c2d0806b00ca13540a0851e89ab016c4c0897b0f5a1f4406180b900360094397823d067613524bdc5a10f8201ac032851f0e5e261c00d8025047a262c05c80c3067601a4033897b1c5e3b042fe89a692f701a4033827f12f6264e2fe8e249317160c06e85f720fa26164818636930711f48fa49818f5a1f44397806500d202e4061833b1a62006c012823d1a462604193898b044226f24c0c981044226724bdc995064e26aa26ac06b00d2019469a824b9d8a09fc77d405b818602e400d80250c9a4c7402d87ad1a9e1f441f083e709aa25d40a0872f047a25ec4c2824b067634da125c01b004a08f44ba87ad018a030c06080692362092c34d85bb1306268a125c24b133d26163d687d10e5e006c012823d018a030c05c80690676261469b85af268e260e4c9898313420c9c1108ec09a6f01a40328d371d9209fc77e4985818a02e403489a3131626f445482210b5e3b224bdc9750f5a26d43e881410e5e030c05c833b12f60c9c4cc497b8036009411e806b00d2019c77d8e2f1d8217f44bd8629130a269e11089a69313452c1b0497b8036009411e85cd018a02e403480231dfa3b0428285af13123be42ea8df102763ecc4bd4d19818a0304125869b0b7619cc92b85ed021e12741b193130d850506396814089ab4c741f387ad0c9a1f446a780c30172019400d80250e5e0cec11e8d1912ea1354719c26904da350a6a2d25b24e9346600d8025047a02e4061833b00d2019469c8ecb1dfe09fc4ba44d580ca34b4774827309a92636869832a89ab030c00d802523621cbc11e8ede89a70d04110869f24ea1ea4824424b80d6019c2dc86288283263c12489ae80b74c741f4864d00d635147c480691e42019c7348f8f131a346498e80c300b60f84719896912da050409f87ad0fa24e6c39685051ea625e47c082fd01b6092c26a84d300724192719c27323623d4a6a2c64d131a019c6a28e651a9e346403380691c66030c8d88e4704e625d2780c8c7094d353e1f4931c9a9b263c4d7824912e9351698e83e900d626342fe8f850c9a34644ba806900d63c64061827323623d2a68cc06b00ce01946a88d190bfa35324c6c0670c9a01ac312931d00d21eb43f8898d1e3e47c44d58f0112e60fa41938994931b1934033806b0c4a25cc98e898d07d2030c05c827304da0cec3d6864d0fa24c7400d80251dc226a639783e7047926363d6864d0fa21fc4033806b0c4a4c740328d4f23e21cb44d58d4512e626a41938249132a0f7c4c64d4784d2351a93bc42124ed3eb620f8faca737) (ReplayFast.packedGroup 6 0x54363f98ae4a91f05f4a4754ef8d461ce29c2c40508ea4c7e1838aed81ce0cda36ac7210e322bb22efd31f099a12e420a867b0f3254443d687e70daa1b442ef879529de0d6c7e893852a19544ea848406a91f1a04a47538581864e143b355118cf64c7c263812b28de105422081cb08ea039c970550f8b7251eaa86c4152a1200bc0c68feaaa1702fc34d550986b20d6c01752a181064a82a83c0cb017e0cdaa47d48f29e554162208472a9a728cc1e68afea8ef51dc2bd531f8cf64c7c2dd94d2a63f19ec98f94d2aa070c1c15c54e383ce538aa19c5b7160d4c7ea8184152866110498f55038cf6540ca69473b888253cca1394050f3e1ed47e18bcb17ca2c645bf82990e762f82a81c78b29e64c7e98f946ea9f72c5c3fb8afca86716e4a7d473b86821cec2db86a328654036220900d2a030c4c20454ff8f461e9458354fd86a6113c3dc94d5077953ee3c9840703ce53e62cf869aa9ef032c34d4fa9880a3ea43ca54f5823241340fa54f388821fc2a78c48b0a8553be3cc83590d5e1e52a6dc3e90fb14c7e33d94da8e531ca498f54ed8cf604ac32485f4a9d704ac0e545df8f16177c3e854e988760f749fe54e7843a0d82a72c5b90c7a17b2a71c0c703da4032a2dc75128b553863cc875126cd537e7e78236a9b31ecc1a98415080a3fe4a6c54db8c96536a7ffcfff019953761a9844f080d52d61a9844f0809518e2dc9462a853103ca1494b4a9b704ac2fa54d987c24ff2a50c2232941518e31e9462a9af1ef435a8794a9ab3fe42024feb88163fac2034a2f878a0f4451754d3825617caa68c791080951d62dd9474a99f4c541b354cd8c9217baa65cb9515424bcc5294a9f8b6e2a7aa64c35308194c669a2931912492ebe2d98baea98f0efc386932aa05319f481454c58fea18c45aa54c387860d8292ac49f24a9530614c82f4866702fc0658332a97f00a415c54bd879e291aa5dc7b10f2952e63028d70a96f1b2498988e2a96b1104a0252fda5fa1772a49d493124952ce0ca84530cd61e2c3f852ef8b664bbaa58c62f1df552be1a087a9101152b61a08360a9574c4c1b354a98cce1e52a53c7bb09d6188a99dc3e10fa5238e1a083c106c115562aa933b11c5529602880a6a9470d041e28360a6c3125c9b054a18442282aa4fc631176152763c287e6a937103c1a9843b080d526602880a0a92f0e3c85e9310a92b03a4050549391ee1772a48c3c3149928f61e88a3c94370f4c50d548f8f1a3fa2a46c58d0a85522e22787b90fe1522624f8ff0a90f12442ca8542a90b145c026851ea80b50143f84bab8b6a16cc5d554838c62277aa40c631176551fe7f1840503ca066aa3ec6790aae16342f685bd0b761522a3dc7b70f2951e605f8548a8ef15242c6857c826b19e42648134924324ec4909344a8eb192445448b5916a0fdaa39cb9b0fe62e72a37d46f28e31fdc3fa8be6a8df2d9c3f98b64a8db0c1c15f546b804208f2a34c5ad0199519e2e1802ea8cb05549fc54638f62188aa30c49909161b72a2fc215040e1b7aa2ec5c5005d516e25e9322a8b30edca2bc1e30206066aa2ac2190dc51df64ab902311e60d8c3be85d8a8531104a14545391ee176aa28c7a92865513e3509306a89b00bc1ad944b8b8a1e52a24c7810fcd4f7e9ef8178a88f0cc417b544586260afaa21d017213d1cf6483893b0e795106565943f8fee2b92a1ecb630fee2f8a8adc7a70d3e456aa1dc3c1262150e6265943784661b8aa1ac9fd02262e9aa19c907127550c625e86e2a85f1fcc5f1542d82ea142c0b84f819f021772a15c20d061e0afaa14c7f10f6a4f6aa13c7ad0fe1509607e813aa8470fac0ba54218a12507e2868172a83b1e043f8541b8e1e35129b9c0dd26e54b4603692d0a417161c90551dd81a647728eac1eb23a9419e0ec9066a2e303748b8483183b220c283dc0dd20f5046e021811aa83303742d353c38b324f0a9c8c0df272141f606e907ca24309dc890432d85fe0cb294ac1e725294cc638c9330a59f0184967541781b207d2a0ac5850d114ade06e92b6a52f07b494b520383be480a907c303241d471e2ce91c6900f037440353f18f224fc29dbc74f276d3eb601e8faca71f09dc9c752d780c24b5a9b2c1db26c94cfe33a933ea6971e6c9a5529181d24a42112c037044945ae06b916aa19303e4864541381de0cda8ffc03b23fd469606b91a4853f0c0c14f496581c225924b1c0df12c525860318960a7df083c9f753cf80b24f3a9e2c58127894f0618493c0a823079c9d35271883e49c292dc03b24b5269e33e89a6a81703ac93d526f882e49ba93ac70f24e94abe18b92aea46719dc919414380be050a7f4c40f1fd14fde1a693f685b30c4416c51e387d24baa801c1e723c515ae027856a9f531d148014741861e3ea216ec7410ace0b74a0580a3003e008415c80cb0a85503e2208474a81b19ac3c9840aa81702f405f82b9005a150aa04c59f280f0c4c06653ff8c9a4ffaa02c78d0809500e11182cca803081412f53ff8e5e3bea9fec35307694c1e1109306a7f718ec2f653f98c8618929fbc41108094bce38992f2a7eb0c24132411b8baa046a9f9c029003a08f2417c82f000600448f953f1880e10342099002a7df0e5c13153ed840a098a9f5c54122ed26564ca8252a7d31e4438553e78d561d2c36f53e581b61ff29f1c47d0072)))) (q (q (ReplayFast.packedGroup 6 0x1e643a7867d1fb506ee3cc86772699009e15786ab0e9e1d242cc87990a82009c15784210e9e54b421e84090312033419782f303761f9a21ec43d231554f63f98f9aaa5b1084048833105e553fe38f8a12a9fb156c3f354e389c6147a78fcf1f06c153660c8866ea9ab088c1108a14a98f166487154b792ae1f2a5d6c5b50b662eb2a58c3412acd50f61108a06a78f2ae41118af0a77323744735385a09249d2996c41508a606242034a9f8b6a2a7a80ec5b50b6e2e3280dc45106261012808c67b0bdd24fe49f8fa48cdb081c80e4135826a406433649898eda40fa336c9890cda40443c68415201a54f4a795011882a06448064bb38f761e54359c6b3278d285e47885d893174ee45aa49898cda04d433d8415088204ac9c281ca8d7f113c3dc94d48bbf18ec922421589d6145a09ac5df042a04d4158c7f317b104d610a81350bbe2f6a10ac4150d7e1edc50b8989176619b480694f302fa1a0410a901b285e1a843f98bc90eea2b9458b85b50682404210ac7b729e61a5c20a900d0882177c3ce834d2a824fdc7d48025040e08541588ff90c2a0dec3b381b70e16490c3868757131650ba8f1d0ab0b45262e20a8441201a06243db8a170f3a0d34aa093f72ab6081c158829906f624840d9849d28d215d24c4c6bf142e1edc09a841517ca2ac45e594d323c619b480694f3131205f43408ae72036195c1118b1912120d0444d898aa5bb1104a3751e3888219b280dc41529f92486490956a978f0bec96e4bb3826a51ca4c4c34d0f3a403422094f302fa4fdc3408fa9053216c4ab5893f0cad1afe20a866d201a06445e391e3265a53fc80d86bf17662a9456d8b0717521a841118341078a16d44c446bfa65a1fcc5f1866d23c64cb43f9901b15ca16cc3188bc729fe1a8458b8341078a20244a686bf12aa0d8436087caa65b1054336900d03222f1c220813517ca2ac45db94d316321a843d5955115ce088c1a08809112e262a8f1c4150cda40340c88bc7026a2e645ce8aa117162e3c58186a129fe16dc80d8ad70446452e1a083c51311406eaa8866c978f110420a87b907ba53525b1c91f11e64c2cab885d88cdb51bc09ac13523c619b25a5d2fb0bb52a5ea9688968d9316cc350894c8cdb04d420a900d0322538a09ac1350bbe19065af87f717b104d63208a17203604d4a6c90190d922ab45b1866d17311b2680c86c90fee2abc80c954b0d92510411187f7173652dca7d46c98d422a5c5a58acb16a22bf45ac8223093e0d043648947124a18bc47b93ac8c8304d42ef8797082a190433d9578933f192c77d4641a03604d4a6c8641155a2d8c5cc957d0cdb2dec5718b15178e127c11188e3113a227c49188f7133e52c49d646418cda406ca6c86a10c821fdc8a58aae8cdb1e5c09a957a8c832a5c5658b5516a22bf4111866c826b50f4a6c86a129f6406ca208341265a1fdc5578223128e190480d9441265a1fdc557822329b253eca1e86a12a9a553c8a5866d026a2e6a996d4d929f6406ca208341287a1a8454b8223128e191480d9441152e088ca6c94fb287a2d543368fff16a1251e3d68efb0faa1c341df932c8cdb0d0435085b30f561dfc4a388a112460d84a63930a826b19ec0c885bb0cda19bc09a9568aafb1e5cabdc5df0cee1054abcc7570fcd53561a994d527f9452e58b8bc915ca2ed411183410b6e1eac8a588e2813302649d954b18e1a52c2abbc3410f56241aabac63d248955ce3968930aae3043c10c837aaadf19043eb556d8256192c2f7556b8d421ce2ab4c5372a11559e111932eaacb1a8cab1c7a904921bb2ab0c59f284d557e0af81c49fff12eca76466d8cfa19b420a8feb0816101c012831108a63ffa336c6930a6619b2aaec5970d35556e2cc93610a9151a62d59468aab324fc39b42f180d60bc2aabc02d0b9555562738766aaa746ec2765551869a49c22efd3ff0bbe0d3493893ff28dd4bfe1a085b525fd553e5aa87f7176955364da87f71331552e5be87f71695552639794daaa8f0c5c9b455458dba016411b55438b662532aa0c44120024fdaa9fc5c31f6954f60c494f8aa771cbc49855398b8651eaa9bc5c309c6126a938c3e324e154d62cb8544aa67170c3ca55318b1a1512a97d04b11a154b68098656aa57034c41091fea9b71934a6d54c386820874a6141c980a60722a94d3350db9549e26286e0a9b3113ca6c5525aa4a2a5c1938a0aaa4b0c941918a44a467081438545df882a177c0c8900d28dd454e2cb85428bbf177c57385df2a191cee8a981168bbf177c5e587f31791177ea7095252466177c55894d30e7651baa92c7f317c648cca7095250b6a51bc5be8529291e242444d8b17155e0d041e28361043a29b2a92c5df28e5548e275851ea9fb0554a7e5503840e540aa90c7fb118a12a2a8fc6a90dc148ee1ee923aa9d31edca79548f8caa523c32c498b86c20efc976473b97962dfc5f2852916320d0420a84410e764bb434083bf0caa29bc484821d131548ce919946ea50f0f74943520782aa481a943c43b082a11ca919d2791ff21ee4a744abb8f321aa49434a178d1e48ca1e4ca1707920f2c50c4a17942e0f4c55d551d86460b2aa69cbcb0b6a2e72a48d4d307825242a8dc3cf07a20f1451555198a6615ca51fc3cf07a228faa8bc3cf079a29baa8ad5090809538e3d694f30b3e538c34d551195ce) (q (ReplayFast.packedGroup 6 0x200ab2dc31704c959660899310aca305540bc4a05aca22a7450287211535595e2c085a4acab016411f56538c7a1f42b28c70d07b5593e12d8236aadf1ec4ab7564dab3600bc08f8376ac970f6420b9649888e11cab23c1310c9217c224cc78f0cd619bc24c9152ac8b0e3c1c981dd0289590e2cb854092231a140c1884f12215906222847687af105c1eb563f8b8a18a2b1ec7090a3958ee1ee847687af0f5c8d9563980b25702b1bc55d24c158d63479594ac67194474053e585fa4f92b18c2b3054e04d200cc8d9003158be02e9074ac5b40b4131562b846e10447fd48fb806a03dc0d280d911f6060ab14c54d277d589e0ef85fb2b7158962c59182ac47160c2fe9182a21703b403281ed221558862c3848509ad587e07b81cf0305468e2a891a2ac3b0754a0b561b8206504241cc035107158660eb8144a2bf077c8af561788fa584e2ea84a6a79719cc9e554cd8c963efa946c1d3135948d621292f4a4530884a0d522389821d4c991513f81b2050c01a90f0880f06443c984068fdb1e343c58191246a10543f64eed884e4282734c67b245135363a385429373088c93a49b58cf604aca6649af8e661d9a4d6c0d9227d266633d8ffc93231924b09498f8f221e241dc4987868620224bad28d00dd016e02d897492fb18148f9492f868e109c1c748e384320a6417743e58826488a02dc05b1cd226e41edc64d1df5016e4da805b0e5a1fcc4dc405b9cd226e402d80c5877e4c7202dce691372016c9ff89ac80b726bc73489b9136a031406188e307b6263c3d48d4d00b61a04a1384250e2e1d9c05c869f0dda24ac497891f101e49d4979838f043225f419f8347083a0dd44c883e506763eb2471c05b0d02509c4c393ff135a1a7c1109307124e228484f89911dda11044c788e31331585683c86e2ac2713048fc561189824c8aaeac31325be4dfaae2c7092b2d563611e823b083a0d2c1ec8376a72300ec9c8507d8b0641f2907c1d9241d55c604e9570aadb107cac654d98cee5362a1cc67b2ad94ede3aa9438a47f1d4491f4fc983da3f227d6c413276d035606a8faca67f1d3499f51ff81a647fa0c7c677031d498e3a995d488231044ae251f98ce6498a8a7c1d323f14186180914e9dd30bf48304d9581b23ba22bbc05f1b2915d62bb87e10ae90cb617f883311260cb2b07c1d12b71583643988192c1701bc0038250a3e741f437e894f002a00148f956098096407ab03c4eb2c0b190c28f560386620cbc0665601888211d4198900cabff0c64a1355fd8226428aafdc41d0fcd57e6189901b081204240cd55f788e657d62258449019954162079504abe705543218176abe30bdc17a832f057d511e0489446abdf05641dc55ed8b1219444d155ebab325692af4c14d0771579e3c5878d0219579607280a2abc71ab425c86dc9b6302ec6d855e183824a040b855df8f221e241db55dd909e2052aedc7070f2957663de870aabaf16ec2df81a0abab1abc11586deaba700bc0c69512aba3170c24d55338f7e54ca563cad3079a293a51eca3d158d573e14d82caab9b3b9c6de82c71e5924364868738ab9722844ae87caa923131c2be544b83ce0702794c4b90b7a17ca768c7bb289536c60d081c69b5707b42034d9f9b3e3ca46d882c71dbd367e6cf82c3059236aa6cfcd9f058a3b429a4d5992691063e0c79490a69317049a455a18d561b7cad095c980b21b7282cc0c720b145ae01f916aab8f081c15e55458f220824aa255c5869a0ddaae1c1e50341485e0149216ab83122c01755bf891656f62cc8540ab77051400688daab7303d40a255b781b207caa19d433161d56d618882be95df2bbc546553f892e1502a33c06703d2041ca33815aa03b1e6480e87992b4a54faad9c3b502ce0ef2ad8c31504c156260d9817aa18b03dc8c690c5241d268630289a0a03b0d2c9a44fd18cee17240c78fd122a619ba7e8c6772a9e19ac2a1818f1fa12ebe80e8baf1725062e0c5866aa71f1ef4acc8794959324a439c4a3fab1234a49c78ec2943b28fc56483d3143956be10e8290ab5b087484f55ab877256a60838794ab4f56641da4aef958a0a6c57755a58f7e512aad1c6df0f220dd2091c123005d56863558749217e1b7aacfd3ad155156760dc87e6ab370d3c1a8802eab330d54acc510f80a6443a309c1eb02f11836309860d0f2956562e0954eab135654ac4559986ae00baacbc31704c1546e092837b069e00baa8bd5172a352ea62eb93ad0b662ea2acac27f04d234caac9cd4b1e8a09cc7894187830e564608e81c0ab071efc2e283570f292d4eac18b52a0571efc815558f82aa0ecaac6c12906f9562e3c983b4ab133bdc9c78d3eab0f0bf477e558586ba1e52417c063105d560e52c83cd15b14afe95f828f051609e4698558181fe04043ca557f8c9a1f42abec74f0fcd55ee0858794aaf32b4477b827b1a7d55c633e91e4a6771ecc99d55699aa625646e7554f8cee19a2aa6c34306822bcaaa5c1050c51545ea8b8b672a830f44522551b95ce287c1e98aca9063080c41854e194de09245f054918b9219aaa06c30d06752b4613a828d1a6506ee0dd8ad0804f10841578027032219dca0687ef0811009e355874f055e1d242cc94e10a82122c36e80270e5e51ba568d49115862b441e38a26a31721ec42f43c98f8251ba0ddd51b0791009e3a781bb004e) (ReplayFast.packedGroup 6 0x5bdc2868c2718c6027c8f7945703c6545c2b9853318a95bde317807b00f2043c00c83bf02ea01942e887df0f2e1e746188c65013e47bca2b81e32a2e5bdc8f58c55ac0611e200cc5d10c5e1e043c280190baa2e2c62a8cd519d2058c2838c5f19f6583c0e8907f10c6599c0d196f709ea18a262ac5d1003217545c5862f0f021e743c285010a1a144c6648ce302c63154314960f03a22b6c83f81132e43218cb334b8b98f214346384019ae3a174400c85d1171633540b18c5f2c1e212c48286329717144c280850d1716058c6648ccf19965c7e2c186332306312646788fc971718bc3c0879b0f0a18a45c540198f321e746378c7918ce058c289804b189231d411e805f01ea07f41038c6b01021404639850d18e2010cb11847d00315c763cc879b0f3a2e54529822115ad5c6e0c8949aae33580c23a5717a2065882b8ac2af24f15c4e34f93aba0921b0a46bc8d703fe0bf49d5571183fe5c3e17e8250ae1b440c03a570b919e2312b84c563099d2fae28e851f17d65c1e2b49210ae0b1874b2f570389de13e467457018f321e5c3ce8aeb022627d2b7fd62108f6122c26b858319e52ee660b84f318152c6e3cb946e95bb33542798cc894af037486649e38f2e1e7456e87970f362e3408989e2938b27bc0898b9c937f1e644f445d18f321e5c2e889bf14c2297438d8a5e937f1e643cb89bf17761c745e049bf8f321c8438f8bb88ba318bc2e88b1b137e295c3cc87970f3a27140898ae8938b1e644e2871b1391449650f8113138526fe38687990f2e26fc5394b1b8ba21e643cb8a730f2e18bc52b879d144e044c4e5870d137f043c3ee87830f021f7c3c284eb0c52188c38581532249174631785d10e3e1c7458d89beadf7139c883c59f0c4544163ee87df220926fe38687990f061e043cb8785137e29cc27596070c52188c385807b02a6167c5cfc31701992c6e3868a570e3e1c7408787dd0f321e0c3c087df0f2e1e743c289bf14e62ba427581130c52188c38589fd02a6164488345d18c5e295c2e8870d021e1f743cc87830f021f7c3cb879d0f0a2e7c575811313ea5bfc3148623027a07ac0aa8b1b0e1644962cf83172df6072c5f5c0e901ca147a58dc7970f321e745758b1b06820f0c5f5965b04921ea464d83930dd244925cfc721173d5bfe27596fd8f321e5c53956fb80ce03325cfc79917b1295e3cc87970f36295cb7d8ba10e422e7ab7dc7970f361c7cb7cc71d174d295e3cc87970f36295452c871b14ad585e0219616a33321241c59198adef1e6c3ce89df15b6044c5c556f58bfa17ec67756f38f7a0ef2b78c34305360fdaa30d4610a855bbe7898e4d07163d5aad7d0a52b5d5bb620190031f511bb61a087a904920f0ca7386ed1183230444b51bf8f3610848df56eb84420f0c1a0932eadd319c48f3862c9fab0c5481c825f1faa083c9908458adcf125c3308548adcb4b7c15c56e385563f8ab70c04f014d5b7e1a78374adbb1d4c1188d8aadb71d4c36f56d98cf2131c2f655ebabd600bab6bc7b70d321fc26d5c1e71b553c0e1248347071d351e7818d471a5d3c0e781827304da3b8a781cecd04fe3c0a736c1d703b639b268bc05d00be018c68b56d580ba036c17d80b6ada71f843f181c6ada300b4012801f082a5452b67c2052419434eb42827f21a55b362dc96cb8f7e055431456c98f3619cc3f354f581ea0744a7a56c78fc21f9417948df88fe14b446f84a8abcb011caf256c580a24972b61c15f24895b0602b85eca60716dc98156b7a952102a739c74f055e10242028791021250443a44d89ad6e36240d48e72ad7f1d4437256bd81fa040433553fb8b724feab5dc3812d695ae63ef87dd03895ade0d58d889b0b06ac0d28d84ad6b0c1412a558b8f16562a743c08100fe3a1ab59c205075a5ac618a825ead5f17f4b074973807211fc2a889732d5b034403756ab83a6038441a56a98ece5a962cf87f0925f1ea4124892e9bd35a94b548de91e8a09a478956a9ad520a041378ef6ad533b5413a8ec2ad4b5a94145828504f23b02b52cde904d609f47814de99dc63b341388ee69bcb57d43f84ddf8cf217d26edcddb1ad1364e6c98d5c9bb737a40d38dde9b27376c0d38de49b13364c0d28d8894e729ccb528a7514fa1c3c53c4be994ea289c1118a1494ef087410f8aea94e72fa453b8a730e2a29c253bc7110e3629da5f4c7190e3e1c845f456a78096537ab52d6a517de1c5c5f556a58e261c745f85685806e5a12b51c28d00ed5a864328890ad3f00cc044569d81f20512b4dcfcf24195a6607c8182ad2f0c3488656958836071ab49d2df056d5a462cb866526d547360f2840123995a3e2cb936aad1b07444d6568b841a1bec13056898c9e066a869d0d306515a1e17f905a9c23074c708568584fe01bab41c86503f15a0618288daacff17f4319567d890a161c26c567ba27a07e2b3cc10702b559de2c694f087eb0d1c1fa4a939516428c549567583ce0662b2ac059005e12e4b2a4d87810201fc6c35673805a00ac1ae848ca1fb074487e9082ace3020417d82c3208159be0ff8250acdb2334414566b809608f411b96698ea61b72b33c0e103e959964e889c3049227aab31c20d061e097ab30c0eb06120ceab2fc595092213b2b2ed21b09b2591600880170575126624c866f0cd61b848a9c48b22a5200e1c9964500be))) (q (ReplayFast.packedGroup 6 0x5e266b396778aae59da885c583221635b2bc3c6651fcd5e166ac80f12f07074cbc0d1871ac946e6001800f23715dfe03b8d02a6b3056c9ac8105238543b68768d54aefb07340e881cf1aaa355c08186652c360684bbdc41527655de6b318d5eaeef4ba46af577588c23592bb9c85f01c207e422d93d4aee33564bb7c1d503a65db66b8976b8fde359291ec1631ac51bde91e90a08de71bdc3795769884202440e5574d8bde39a49344dddae9a115c384965a9b1336246ee57678c2a186c816488d81c622327f1cc8b190a154c60d4d7988263f8a6bacd75058e0b0c6bc4d759aea0b147145765980a118460457638c421e52bb0c4230fcd492eacc924aaebf1efc313418b8cee062a700d2bb1c01381ebaf8e070aa235b2bafc5530a9a35aabaec3f1054942d606e90b52cad5d36b6b9754989732346258c872e9a30d2badcc0b2e12303abacc60514b95d562ce9754aeaf1e643ce820504795d56ae28709005a13b2ba9c1d10bfa0522ba8c5830b4d5d3e07a8804ae570204b95574d8bfa0062ba5d0e112815d2602c84ce927b034449e5747809e04eab84c0530f321e6cb84574580ae04eab84c48b2e115d0e3f78c8eacaf1534b2b51158f321e6c00f9114ae770064b8ed7430f2e1e74b9d971cae871e643cb971d0c622f6c1108a6eae8318c452e4c5d8bfa17e462e573f8bf60062b7acc5719da3104b7a8018ae7b1e5c3ce83eb0376301ab9dc63115cd5ce685585a4ae6f1e5c3ce83eb03763352ac9c8d30aee34a600a84d684df09bc7738f1304da352a137d59304f609bc69455939d860a1c6994d3b9a763b341478d229a770a0c1428d3a9fc73f8c0f28404a57f4afcabc9592ae6b551411c55ad821206626a3cd472e6e56b4b9a8d472e6e56b469357379a8e0a04143826f1a615cd613a8d22a1b703e4411881f104a41fc4268865226a436c0c050ad9d323df47b58e671d7a42b46e657338abe196cb4753098d464c22b98c4ef0db9452e3d2914aa01b103c806572f8b6618c42ec572d89824feaaacc5292ab21952b95c30310091ebe32687af0fa14c3616382c51bdd3ec63aa8fb09593573c14d8ac91109378e35185b7295d37669868dd89b1f363c73781a91bc556b613d828d050e3b02894d5ad2252573a6edc1a91b213426852909e935726ac6ed4d079a0e5cac68282c31a115cae16282c71a4d4fa63c693e8ae53356c3608d66a203069c0fa4d3da1161362692c40f081125864b0910126c9341e6838d25059234f2b93c5c10ce1499e3239266ae4b00b4015835cae471d4436e55778b6e14a4abb893b0e6d59d6090814f0c7e05da83cc679098e41e491f52138056171c90996750cd15c662109718adff4d1c25d85bd28ed5bee0959276adef104cb7b82ab2a295bde01781972a25531601582af06b645dc7f18599032e1502a1bc753099a50daa50c2af08263eb494ac2f501ce0282946c6af045648fa892c7f3162d338e3cc879d19c5443e65c84f31975441e16a880a99cf07540fc4a87950e2b62613c5990cd12e2e10295c495c325646174a87893e2b4a4f0c2c1047126fe27386288d1b037406d8cbe8ba303d40a3425383fe09b4129436f9742088452c41fb943e2b8410f8a8680331e5c3ce951115aa1754317810f003205cc0bd85d10fba1e643ef87970f361e740898115251a0fac22d89bf03965ae4940868d03f649dc048809706de18744f08489099d27863cc879d190a339c6388c0b05c208f40ea8cb9040a42ec1398c9886df019c31787810fbe1e14311836f190a0b848c3847486df116c3cc87df0f361f6c3ce84cf005a08f4613846d06de0bba0fdc7990f3a08e45ff8c671922321406c910f191613cc64381fb10ca41f2346c62f02e65ae494081e302061f7c3ee81cb0f2e05ec3ce83eb00ce278423a91070fba1e043c387df0f0a580c16a840503421a3433485950c45278610c928103c61e5c3ce83eb00ce18bc3c0878508da278431191070b3a2e2a883c79913c52e2e3ef87db288e4a7c17749e3a9422aac10e8a6693c34a040819294937f4a345c5801915aa27844f181130f3a26fc110912493c7044c88389e31385441e3cb89ee93c718bc087817302a60d043cb817b0f3a0fac22d81150226019c09e83bf0f321e043ef87850f4a22641c88393084a092423a8c2713d608e427591072c05278656a811313c61fcc4f0528d821e18bc00c817b07ba05cc0aa8ad50f2e53145db4b8b95aa00643cb810f0c5e05ec3ce83eb08b6045408987dd0f321f7c5c5847513a228b458881cb0442309c671c2e10471309e5ff8c67251a320a5c5c62f021e1e5c0bd879d07d6044c1df8b8a8ef71dec1b04b8d80e242640fd4b8b884a1e6422089d12d7205f45168b1115e6088484a4ad58f2e1e6ca39489991322292528c47507d5260606c8070803318bc08787df0f2e1e7400c83bf02ea260403d8a5102aa06ec23c847306162e2a528c7970f361e745288b8d07a22b525c5c7810f0a5bec8d449818baa17444c085070a2633a24c0c5d1171601e400c87990f2e1e6c3ce8c2719c633a467d84f501c233c4a8b858308b607ec4318867211623bcb7f89810b45338e3cc87970f3a14042868ce119c6160c070951708b607ec431908b09ba318e3738730984f068c31787dd00f601e40878019077e05d403287df0f2e1f6c3ce81ab034a) (q (ReplayFast.packedGroup 6 0x744b4157e1870607fc1358305049e21cc84d86fd211a5f7e0069082afbb1db4b2b57db871643dc43b88d90bfa4f82becc4fb1ad95f5e23f9628afab11840fc516787e2061212bc1dd00be0e2c8b3908d212e426c0098256a2cf00340079166acdf09b4b3757d383a2074cbe8cd551f970eb46b2432b8e1235a437d8d73019e02fc05d80bd1f96340c07697bd1ada35843b682fb05860a04195889511de5d427e5c20104321c246b486fb1ae61b9c06780bf006e0a1c03792091026205440d8d6b10f63f2c43488931ac20bec1619283044e0cac39997290eda122c6b685570a853f2e0778d6d1f96160cbd3c7091ad13f2e6ac80ef1ada033c05d80370dce020460c97a71ad24adc2fb8fcb0606359438187072b523554be7c6052f4956a61d6815b020a56a27e5c05d1f96236c6aa81cf03a6355c6b283ad25015e9e0778d6d006e5e64373881320da5e9c3848d5caf4f0804180826d04a14d660758d03006e03bc6b680cf0176306405a85810b0616146b58d691ae21874b2f93590e120dfcbd38d5d049e4146828806eaedb03ac6818d5901de35b406780bd2eda3574be797cb04c15f3e06780eb1a0603bc6b68d592eda357405e97d11ad25f3c13057d19ab203ac68181d100ba03bc6b680cf23e618148c78d71102e3ba4bb557cf819e03ac68180ef1ada3564bb68d5d005a074405f8c1909da17dcbb3918f1ae2204cbe6c90f0d115f2e60c85810b0616146b58d691ae25d9cb2f576d81020744180826d1f96350c2c2976ca2730bec16190d3227242babcec5f70c0a5e72be4c1d51ab15f1e46788412f8e0dfc1d681491aa95f1e7d18f971ad21b9c26e57c58636168403d80f0af8718746b84fbb8b0a3eeabe0c0cf1ada03b427c8d032d4635caaddc8e911ca41fcadd57bf8a025dbc6b457bd80ca03ac06657b786fe0fb42278d6508be10ca217cd712f6e17e46b78d5903aa059c6b1906d173e0dfc02e80cf085e35941d68d5d04ee01dc40c881d10ca23bcbde88db001e093abdec1d5019e02fc05d80b921ea35b4bcbd11712c910be0ea8fdd173e05341bf805d019e02ec22f842f2952236c6b083051aba3f4c6b581f92f62218cbcb9132885f01fc05780031aae10bc4d697bb87da5ee60d18198af6f35c45cf8d59121e5ed60ea8688af2f0a3c1418d731ab60164bcb57b380da0efc0b88b9f02f603bc6b680cf2f6213c46b4848521ce417c46c8d73103a01dc8c7807104ee356c0188d5d2f2f1b64bcb57b181de35b40678d67257645cc86654a983a60bfc46d505f851e136488180769fa70eb46b283a11ac60c5c1d583b1173e05340a8806706fe30642cc80cd019e35647e98d5f041a1d1c9ed955b26fe1c0ca544fd388be074c0408303016e417c45e81a3226e10bc6ab83ed03313ba6040830321192e7e0a8806706fe15fc4388d031fa65ecc7748b9f1ab93f4e4388d03015602d40aa837f02ce358c7e98d6d0b0616046b48d6b09e2597c6b386e70e1243346ae881304ee41b412a4fd390e2340c2bf815502a2306427b8d692b4e162c2c38d711ad63f4c34d8d5d0f7219841d583170f2a1d0c38196a890e305944384fd380da02cc05a837f2b4e35946ac97b102ce358c22f84371176205c84d8fd2af5b414412a50f585fa0c046b090f51abd569e2c597a490e3569c6b688711aca13ec6b483192215569e0b1815500ce160c2c08d691ad61244b2f97ad0f7a1c2403c95a6af6701ecbd8c1550afe3064681817b07420e941cc839d1aba3594bd8887104f635b46b985831ad21be4aa957b19a0605541bf80ab0afe30640bd83a507320e746b288711ada160c6b480772aa6204c37397b090e3356443880ef01da3584681817b08c20e841ee8d5d04e62912438c15100ce0dfc4388d0302f60e847748d5caf6341b4b5a4ee9815602d42bf80cd06260c346af8d61040609cc843824e90e335640a6815100ce0dfc059857f02c6358c22f84fb1ad2161c2c58d6b1ae2033418b8313061a35746af8d61040609c47748871034650446ab57af89f635a2bd6c5851ae201ec8c357a7850609b46b183a11ab94a262469288af4701a460c968500de356c0188205007200bc2468d66af07038c0318581010623a484696572d161db46b9576f81c2018c2c080832f063584b4597a32ede4232bd2c7ef1ae15e0e03280eb2f4a35c4bc197a6af571fbc23957a78a1a4aec07597a6af5314546b757a781c2018c2c080830b46239447588db10ca0be40fc845b06755e9628692bb01c216042d197a511d15e8e84596212f4e5e8c6b857a7af4e074cbb557a7ad16018c041858101c2236c47280e10b02168c28692baad170be417d82fd1abe5a2c6ae57a5a1165884bd1c6050bf235540b28d6eaf430b0c6af579f806e5e62b30c287006e4822a6dc20d040a0bb407590f31ae6498cb3094db0ec629cabcec15b1aa9598610682052cc20bb26eec2051ab65e7c10685011ae6084427a86e12e525e746ee90f2af3b357c6ad8d6105da0b0cbce579f842208346af821901d6358417682c30a0213d46b986e12e525e761408a0ca973461ca5c510b8b16442c6b8579b91b2460abccc0dd00dd5e5e102958caf2b038c3b685a6af2750046ad5791aaa635a2bc7c5972dcd5e3689a8d569e43020479051cb86fe357c93f8d56a0ef095483b906d0006472abc5c5131ad9) (ReplayFast.packedGroup 6 0x355c6b885891ad612443a382bf0a920fb48c847c9908221ec05581511aba07343e48d65050a35c40f58d431aa91f260f481e503da35646aa92931ae2253c2c485f72cbe35aa142c0ab016a05446ae81cd01921a042c48d6b0922597c87681e31aae4b549e187331abe080cbae421181be3562107c1cd03d207940f68d5525264e746b8415783d20794bc68d5482a308440ab8d0302a2083a0abc1570422356406c81e31aae07a46b282850176031c0378813103621ec44987c904be598c0fe82051abe356c891829f1ac20b0419b47c982a208420abc211018e030460c80370072356c6b3820504c2097c3de83ab02ae4a221eac6fd103201da108c285301e35541428211040a28d4107837f0f9205bcc0986430a160f546b986e12e52297251acd591aaa340c14280d9301e08141068d5b1abe00dc0378813103621044498a351aca2e2c8919180946b07340f294b9252605121eacd63050a13fc6b486051ae207b46b283d51ab60814c0747c9850a03243e48ddd301d1f260ba8d6f1aaa0a146b485fd0f92189452d47c9841e0e5c1cd82850f920834c0747c983ce355c6b28a351abd083e14280c704be598c1078d5f0f9207b40f38d651aae28d620683f1146d1f261429663018e097c10780c91bba35a43e48d5504ca500451a816f1ade17f49fc8a5a946b35546ad8d63285a05d41ea86430a2a35946b9951f03da5ca4bac8d708f93357c0f481e303d6054c0b28d651aae10346b88d6f07e217e451a4285850a35540f48d65302205943e44285850a5fa4c0858199096236426e4285818e099438480c704be60446ac96631abe02041028d5b04ca1b9c0e68d690df635cc14282811ac635840b78d6f0bfa60646b680e10b061374ac988d506061bf46b2814503ca4a4ac0cc0c704be05bc6b785fd04ca1c1cb318d5f010208146ad81fd0dce017c2838d67236211f402293e108da23443ff92932fd7079c3f857e9afd61bec12d837f027a35646b997ed1ac20a2c1408d631ab6012cac6816f07b21aa46b7966b09ea141c6b48d6d0eda5fa2bf5c0c725b609946ad837f302635cc14282811ac65fac6b058139ab2145428685010a2635bc6b38d691ada5d4c7eb9622b023031c681981325b66042c09d813302f1bec6b95815866e3582c09cd03018e0a1c1478d5b1ac650041d0839b1aaa2e2c6ac580f818e098437d95c51ad2604c6b980c704be0dfc0a88d55302a18146b881ed03ce35946ab8d59226a2e2c42497ed1126603c6b05815818e097c0a88d5506fe098437381cd0292212c37e88d91032605468180750012136ac0ac0c704be0544bf6816f1ab23584b208d6308ca190c5205813818e0984ae28d6904be0dfc37381cd1ade05446aa85fd0292212c37e88d91032136c9f084dd0012359c2c180751ada141c68158119ab60a1c13f91819ae646046b047c9884a35bc06381e31aae05440b1940104ca097cb318d631ab61bec1078d5f081a35cc7e283f1050a1f2451d580f8ed6258ac06c5f930133e3cb1258018c0a1372973d20f1abd460606480bb018e1bec8cb833b0ece4ba420c9180a53b01fc4024b8b9a0603646b281cd018e030460c9809301a0a1c1478d5b1ac60814a0092e317160e8c1cb837f0dce1c0c6b48795300235c40f38d57252644d4973884b0dfa359c46c8819251201c42e48009128213646b6858725396036c048d0301b235940e680c9018e017460c980d06fe40dc6ad80372cb6097cb31806f0dce1c1c38481fd1abe204c40b902d1ad20c0c774887b2412162c6b58d712dce079c399975d1aad603668180d9039a60346ad8037219e01bc6ab8813102a079c42088c71ae2052484185f70c0a17ec00a8d691ade1c24278965f09ee359c6b596291ad9603668180d91aca2e2c6b4980100ee35c440981e730172104bc658099a0635940e680c71ac20bfcc03837f2089601e681828d1aca118417f80d92802356c01b90d305820b0c6af820d1f463e5c15c8d690dce1d1c9048d6ab00b5a146ad5803acc602046af504581b211841469045086d600606c81cd0176031c302858b105e0bfc1818d611abe5ffe1688336affb13bc6b357fb86fe097abfccd55297308346af82051ab60094bfc8709065652e46b457f98bee00b4bfa97cf1ad15fde1068d5f040a356c2fb802d004a5fcc8c38d710c0a35a438497f58b3a13b2bf9c2fb1ac20cacbb65661acc21b9cb2d57f183d2056ab30c0a92fe2358481b96611ab55fc617d9778a0bf0e6c82f8d62afdf0bfc6b080ef0b2643ca4cac27b0dd62652bf6cd551ab25f4c184837f04c21b9cbf58175285a144427f8d671ada35a423e858309b2235437e91350292355c3028d7103ce167cbde57eb81d60c241ee833aafd30384ba9975111de212abf3c583006e5e6440e88ef01ba1da42d34ce781ba339abf2c06907561e5424681071f32172abf1c58108fe14b2bf0c3170b3a1d9a1ddc599063203340f28d57077622ae9ed8d5e87ab14446b683d5050a10ce28a8d7287ab018c6ac81d10b060384bf08d5d0706117c21297e311aa5f94424907f117e22ac4318ee907aa07cc6af820d061e10cc0be807f016e0bfc6b090a72b2e4dfc37387471ad6216624284d8886706bc42c88ad244210cabf2cd5903a2018c0a490830c0a00349498d71016e079c17f8d6101d6444abf1cd5901c2))))) (q (q (q (ReplayFast.packedGroup 6 0x16842308963111e224444a891b10ca23bc3918ef90b521b9c6aa97051c0d41762d0831b1a0603c413f91872eea41ea82bc59d015e095a81fc30d21393e3e13a85131ae537767748d5e94bb116c1078d5903aa417467347c9815e1f248898d5c8f93160c1078063015e167c18687ef1aca03342bbc30500ce35540ee838b2736116c21b88bb117a41fcbef80b684af0c34bde419581020b0c81f41578aee135a0a8c38b20ae5ad2060d0cd1acd02be0a88d5d032a35b405785851ae207b46b281eb1aaa0e2c6ac81e72526083c12b90fc815f06546b681cd1ab202bc6b281e903ca07b46aa92931ae203046b785fb028a212c477890512ca1fcc31b40c18f92340c06084ff1ad102be0ca8d6d041e055c3e48d03015e35640a88d5d00c2073418280b710ca07e412bc0bb018e116c230833b1ac102be0ca8d6d041e03046b481511aba01fc0578d5703c607940f38d551aca35c412b85fb09fe35ba3e4c1951ada083c0a88d5d0f9201fc001800d1aae078c0f28d551aca43c48eb47c99ab206546b6820f02a235740e687c91ae609ec52e8d7100ee206440e886511de5e5a51ac7f712c91f260ca8d6d041e03046b481511aba1be42798d670f920c046af93db219a381c8b947c9818235a42798d67032a35b410781511aba01840e68433a11a205c86643bba19a0a162798d66841f03846ac41578dce03046b481571a06140427a8d731ace083c0608d69032a35b40a88d5d00c20734142965f0bee0eec05b88db122a23942d1854b0c56193c34886851ae10eee0608d69092205446ae8305060235946af81e503da4f0a142c1951ada05446ae8061039a031c6b58e0708fe168c47488e711ca232446e88db2c5214b418082fd1ab61ccc6af8d61040e0b4415c4157850a05446ae8305049a091c6b283d502ad0a1637380c11ad205446ae82851ade0eec6b384f31ae609ec6ee800314690eee0a88d5d00c2073401c90cd146a204c124884111b601fc0068d572106078c6aa4285818235a40a88d5d039a13f42788d731ace09ec01c962f041f020c03f8d6b1aae597c0f296d6818306546b681511aba01840e68583018235540f481e303d635946ab8d711ab20c1403f80e1211a02dc46d908b117a23941078d030b460a142fc8d6f07761b9c3758d730a12359c01c8e072c5e4f6c12492e687771ff426c827b08fa35cc2848d66850b05446ae80c11aaa07a46b28305039a078c6ab807f032a35b46ac80e103d635c40308583236e02da107c1951ada160c0608d5503c6355c03f81cd02a235740308d5901c207a46b28305016e2454846908b03d635c41078d6f0bf25052060c1951ada160c0a88d5d039a356407080c10c0a35c40f681e71aca355c949830507164a72107c5150a1635cc8a48d66818303040ca8d6d041e35940f68d710b0607347c784dc8183083c6b281e51aae01fc0f68d71032a35b46ac858301c247cc68181511aba02ec06086e70dd635ccbb78d6b1342093412383ba841f06546b68d590b0603848f98d03041e35bc0a88d5d060a095c3758432841f35640ca8d6d039a0384107884b20fe23bc43191172ea106560a88d5d032a340c6ac90ef1ae61f2413c8d6302de058c6b784fb050a35546b488d50dfa083a3e4c1951a063564a5c8d6f273a212c8c88d552f5e083e0a88d5d2ea6083c3e45191832a340c0b193d121de35cc0ca8d0302a235746b1960d1aaa07a46b291912d755836a5c813d02e952e60ca85111a054f4643b939d91b20a168778d73032a340c0a88d5d0a2213ec2838d6f1ad2359c37593e10bf217f41428d70a3231bacbd750ef832a144c681428583d635520cac1951ae60a146b281e903ca07b46ac8d55252635c406c850509f2359c6b4803921e24e7a142c1951ae605446ae81cd018e0c148778d5503c607ac6ab8d711ab201fc06c82851ac246449ce885f03f14e760a88d5d00c2073446d92cf8b1613e46b4519188b646c2142cd5901b205446ae81cd04e6118414281f8a303143c6b74285a1de35546ac80d903c6355c03f81eb1ae205446ae830500c20734430885f10ca422446d960d0b161b9c1428d68a1df05446ae838b039a43bc85881491aae079c6b885fb0c0a35bc27b8d68a1df05446ae838b060a07340638849117e411c8c082731ac243bc8d8518182a235741c581cd018e350c9e890f701b6356c6af8d6121f70b44a094195832a095606c8d58832b09540a88d5d04f607340ca8d690dd659741828d6507aa083a6eec1511aba09ec52e8ddd1ae106560ca8d6b010605446ae827b14ba35c412a84f71ade377603b8813102e21049678d6503d207946aa8d570bf64a4cb0c419582a2357413d8a5d04aa13bc6b380770072204c40a881b109a231c48b8a3506020bf46af8d610e8e06548f64a3582a2357403081cd20ea01fc6ab81e303ca28d20cac4eb0dce13bc6b384f71ade521c7f3854b0ab2516c0ca82072e521c94a4f84ac832b193c0e680c7057e0ae41f681951aae19ac0c2879301f24dec0f48d5497174b7c15f425582a2357413d80ab14ba35c42c58d6904aa43ea52ec1511aba07340f581ed1aaa350c6b24a35a1da35923e4c38b1ac90956836884d108202d40a88d5d0f921b9c78c825104aa357c0fe8013146a35541c58d6503da35646b8894f0bf613dc6b74a35839a032406381e303d6) (q (ReplayFast.packedGroup 6 0x1ccc152438d815e09d413d8d612f7a340a1c3c759269106c643988532786040c6ab81d9084a45246ae8107020a03cc01580292992576c0d88d6b2b4a4d247e68d5f0c9e459a0d8c02b2bb64f0c0818d5707f207648a48d5d00c2041408394c910e622f4429842501e600a460c88312692357c3f483f120ce483c3ca8185086a0e341c3869d0ca6241c42d8463036120c60308c190e661fa43ca87451061576e9e181031aae01fc1fc81d922923574030802b020a041ca64883511c221cc429842501e600a460c8d712bb635ac328936507e2357c9a487450e661e5429784851ad21884bfa55db9aae5694aeac5490a8619d433555a580c21ccc3a388319062357aa64cc19299235c42c585891ad235ac96ad7f525aa5d8aa64cc1927a235a4a6485871ad54f4630e97f490e74f0c0818d5703b245246ae806100fe041c08283f9004602bc60c8819016e15fc06693d11ae221cc2c185811ad235ac30e91c32cbd21ce08281071032040c6ab81d900fe0fe48a48d5d00c24f0c05b8023015e15fc06693d11ae221cc2128029183235b488680ed1ac2340c13997c11ad2161c6b594c90dce3c646af8747269153263b394b98e8650563f48794a7a316142c58d6d1ad203bcbe08d60a787008c05780cf041e03342c98d6ca73b1ccc6af9349857e4dec15c5149829a45224b0cd6d01de03b46b096a31a050fe64b0875907f20be40148260a2bf00ac01492af0e121d0c1ab95a52fe94526014825e82974e740a5496187f20be4079802912c216742cf85991ad235c46b5934904ce0dfc8a48d550c0a457c9cecfd72c41452601483f905f24d241338c190206041c1d883ad1aca57548a453498ec6258287ad2031aa925861fc80b501520be4015801d004600a40578c19019a258415f8d5f05f60c0c6b08d652f7a340c13086e70df61c0c384832b1ae635a46ad90b7206e358c1bf938f075a417c147810b1aaa00248678d5692c30be401183f9005600740148c192a122584130897d8e06576a4b0c02b00460074a8483ed07f20be40798029020e17240858d550a92355c6b5897d0dce1c246b490f512c25e9287ad37b1ff210324bec267089e4dfca6443f981520be4079802b003a008c0578d5d060a0bf41808d651ac2357c87a8d6d26925ef4681897d07da542420083f91aae4e749e98d5b0fde1d9c01b826d1ae21fac9e185c90a9235ac86b95dd26c94f0e37380b5015230643ca91c31ad248249b98d6b0a964d4a9cecd5d060a3594bd28d5d0602357c3a38d6b0e660c146b2897d0802355c1f682fd1ac202bc17c93492f7a340c6ac80b501e619449b2885110ae205c470852f1ff700244c0497d9aba0bf46b080af05f24d24bde8d03060a35940118d59019a43d46b683011abe02d4054802b0052306415f8ffb0e8a0cc422c83572b4a1fbc97387591ae2041cbfa8d5512fa35a29a4cd5d0b3235ac2cf8d710602357c1828d65016a02c417c80f300521d7c15f83ed0802355c328936510ae246434350f5815e164c87a52e78fd61d143ca52d58b321d0c96a52d78b0a23bcbca92e6a53b340c96b8d61253a4b9e6b984f322d2359a94ec20f253a463c03b8d5b04f64b8c6ae529d8b0a083c409881d121e23bc94e85a2a5af340c2c2820f25ae359c2798d732d464364bca52d7a5ae340a8b4c20f219a20744778895092216548b485f725af161410790cd1026207448788ef12ce4a762a5862b0c9e1a0a219c05d0b0a083c21952939ace083c6b480630bf2460c6ac908b03aa42328dbc1d51f7546463988a731ae5421618680cd067641162cf9340886f35640e8837f019e358418b80af00da03c48428d6307363594bf78461208a10dc6b988bb0df6205c96d9804a10b07441bf80af0512119484288bf2f6e46441ea9082a3230744079800525265ee485d51498606357a87dc1dd102e017c1078ee91abe204c467813d001a005446d830505fe35746b091491a0643ec9745149841a5fb4b31511783ba017c10790fd2226204c40b88cf1082052484185f7002a5d546b4858312823ba43739776a227083c03850fd83ba002400280372106356c42592e311b243ee37389412f4d43c613b8076a1df35940e98d58a15f20548f884f90a0a35946b48d67060a11f48778d5f04064b5c079830d21de357c8f88d6510322194409887b015e46c4a09845b05823564857829f03a60fb46ab97b903e543be18390faa0bb09cc9de491b8506356a446cd691ace35640578597061a5ef46818583041e22343738982911b160c031820f27b61fbc6af8d650102074c18184328e7f246446c8d67041e1a146b480630b0611f48c184d90bf21b9c6b893db0fde357c6b2808103a61c8e23096868d0b083c3918d710b0a0754bca85a31ae6152c31586f90c9e597c2fb86848e47246c248806b0c5e083c2d08c191ae614843b685a90a96521c9a9862b0e461ccc3a3873f233619846ad8d5f00962234bfa870523863f3cacd966a911b012c3b6806b1832186c9a496091f9e1e549578351047e357416082750406223248dc20f0b4201ac18d850109e6340c0788d67219a20644329785230e5dd40fc4895841e16846b58e07112316042d1472380d61c8c28085a106362242391c5a100d60c6c3918891af0a4172391cd730502086403584f51ace5ca43918d652f8a461a391c76d041e) (ReplayFast.packedGroup 6 0x6c46aa81d700e635a41fc80f30056032c18c83131aca357c1c583f1054a10d40c285870c9e35ac3b085488867439c6b540c1805203042198211276a3582219c0c1087200a421984348ca7164434d443980e635a40d88d55004600a4057857f0b16160c6b88d6d062e443413380cd01da10dc68140c180e635a401480c1062a10e412f837f2b4e10d2297c37f100910e637380731ad206c46aa80f3004600a405780cf041e08440668d6d1ac216442c690a71ae235ac1bf920281830304c0b44358362355403f81d7077703cc1fc8804818335940398d690362355401180af062e4f0c060857f0b0603346b6896101de03b46ac88131ac2210489a837f300d03060d88073062e4f0c3738d5503ae01fc6b4805f07f220cc41a88bf11b210d426c84851ad6483c21c8d5f07da1d1ca1540738362355439f88751aba215468180c10ca606c46aa83bb071635941fc80c10dce14bc42a8d03112a0dfc05783851ac622e46b0846d12a235b41078f211abe49fc6ab807f00e522e642a8d030a5e030437383f9042209cc8dc8072912b0c2c1888d611abe08441398f2090eb1c24060485587760dfc0d88d550052215443a8d6490ab030401180af09d22152297c8950a5e359244ac3bb06fe06c46aa802910eb0e2c6ae8873862e097a297c52f1a0615fc01180af10ab01ec18c80cc8ca709ec37c8d728a5f15fc1dd81b11aaa14bc6b685810b0a35ac6b886531aba1a161c5976a8a5f06c4036848f89ee05ca060c1b11aaa03cc015852f09da17dc3428d6d09f6340c24780b30156051482980c0891f00ac29786851ada13ec68184ef1ace00e40d884f91ae613b42fb8d5501e6008c05788551ae2077c0a2848f0dfa033c06d8819019a358403a830904f6357242ac6851ada14bc1dd81b11aaa008c05788551ac246240778d6521e60e2c6ae48558d0a35b427d8d0303623554108848f0e7f07446ac46858362355439f8d710d0a20c60ee976a8d0b00ac29784ed03621a14681820f0bee35541fc80f3028a123c95086fd1ad6206432990cd00ee35746b3827b10911a16015852f09da1cfc6b8860f1ade17dc0d88d5501e613d46ac8d6703a20514425905711de24646b0868511291cfe107802b0a5e13b42e285f70362355402f83f901e61a040ef8585091e340c28084ff1ab235cc31388d32b7625943d889b10e2a26ea247c02b0a5e13b42fb81b11aaa0fe40798145091e234a297c1b11aaa0fe4079857f0b3616542c78d711ad635b40ef8083041e234c2c78d6d041e06c46aa805f0afe166c6b881df07f216546b5808311b6204c2fd8d6f09e213fc6b390cd1a050eee1dd859b1ae206c46aa857f03be163c6b6820f01e60fe42ca8d6b010620121ddc8310dfa206439f8d03077635742978d61050b084486696a3050921262798d72818313bc0604653836200a460c85851ae24abc8af83572f0e5b9c086452f80520c2429743bb8e7e340c41886fd1032212482383f910aa0eec6b080ab0ca51cfe418884b11de13ec27a84ff1ab235b46b38d6f112a1cfc82b8d6087770fe4428827b077635ca428c85100dd2156139905d10a3001c1274831836235540158c191062075c6ab8109021647140d88d5501e617dc0a348318362355407990828d1709ec83b4653861a06c46aa83f901e6008c05780cd2f7a033c6818d5903a2420c402848f8dfa000c247452f8e12098221ac0292ff510ce1bf8262854b215445f888110a2426c101838b053e093c190913683630fe4079802b1832040c08281071aae01fc0d88433061a0c6418983171ac235946af8d5d04220fc40308435054a35a49e88d7125aa35ac9b2858920d10a960d8830d1ac20c5c6ae852f0206355c18c8d650626357c1f8821108660fe415290f70702358c0b18d0300ee35644098461117114be1398271247a340a152c1b1062e357403081031aae0c646b283131abe0fc4101830d1ac2084421980cb00fe0fe4079802b10de426c844884f211a0a940c285870e6614ba21ac1b1062e35741898d5f04060c346b082110632359406581031aae041c08283f918321b9c8e186f31ad235cc13a843510ea0942297c64f0a9235aa142c2851ae510ce0d880bd0206355c01181db03b25e046b841b18866008c0578653019a033c0d88d652292357403081031aae01fc083810507f203cc015802918321fac3f787951ae2076c4398d6b0b12194405b883510a6245447093650d160fb42fb852f057e357c79086e70ecd14be39986b10a5e5fd42428d688867194c0d88d65229235740818d5700fe0fe41c68d73106235a427984f90a02359c6b68d031ab2073c21997a4906300ac0818105020e194c01180af019a30648a48d5d071a35cc37994c9019e06c46b280611aae01fc1fc87eb0f2a1fbc6b881db106a23844188d6b10e71d0caea4831890a19444d7852e8ca745246ae93c30afe01840818d5700fe0fe42cf85991ae235ac0ed8651016e2454343438784f601da0d8d1491aba01840818d5700fe04141fc80f3005210940ec93c310e6214c0d8857f0b3a167c2cc88351ad235c46b588e10ca24d9424283f1273a14ba0d8c87310a64f0c0818d57084a45246ae8107020a00a460c81b10dce470c3798d691ae60e3421a83871abd10d60ec83f901e600ac10183f11e423c640c2858710de193c6b590890a92))) (q (ReplayFast.packedGroup 6 0xbf42c186eb2f2a23a4845909b22f1180e39a88511ac25a2c3018d550a2635b46ac820f2f52055e2c181d10bfa055c008959290a3144c6b68d59015e415c12b8d692ede35aa301c6032f1520cebe6885e8c0720cc6ac8023015e306430181d503a6073c6b88d651aae187430f8d692ede35ac2cb977d0cca15040d083ff26c5180e41986031ac2143444088511ae2187444648819ab25efc6b548518a0216142868d67106617dcc048d6884af166412b48339ab2008c057815b10e205946b785010a2635a46b6976f1ad620cc3018d610a1a359c23e88511ae217e44d284d7119e4a4c17c977290a3144c6b685011ad23564bb78d6b1066180c6b0850d111920ce6ac80af03aa073c6b88d570b2e199434d46038c061cd62808d688c07180c2868d668c0705946ac976f1ad6160c031968b041e058c6b184650c0607e46ae885f04e2236cb2e80810dce22aa301d68b1ab235bcbb78d6b08fa160c031820f08ca055c6aa86031ab609f437d965b25d25f4cb388d5e82af07442fe81568c07008c032804b040a00bc24b8c1927761bec9f645ff8b06451a1f7cd590b0616646b5976f2f2a35ca121cd691aba0bf4031820f0afe008c05785990b3e35ac6b88083090a5f24b2e883311b6423437590471026422c6b984d72f3a17e41bf8d6f10a2145468141958b3235ac2cf8d71090a020c0fe8063041e15fc01180af048608141068d5b1abe0bec16197c9032a20cc8468bc70eda2204845928309ae136439a979d0c0617fc30290ff1aaa0fbc7e548bf83be0784be848bd8b3a22540579350850b02bc2cd88bd0b3630646b088bf09da17dc30e97671aaa0a14409884104c609841bf8315029207746b248bf805a565a45ec89521e522e614782831ae6356c37d92e2912b4fd49718d5b006e35640778d6d00ba033c05e97d310ea358c141806f102e098497497cb1abe3ba4bb697d090eb0dfc1d0839b1aaa445c6b24855817a4b6c6ad881b1126204c43d88551aca22546aa83a110e92256409887b10aa359405e92db1ab6206c4498841017e30640ee887506fe0e8c1cb81490bee17f4bc848759f2e357c8918d5890ab02f496d8d5b019e02bc1cd82671f2e07f489c8d5e909300dc4c08d58906309cc10891328d0b5e5442444df903a09cc17e82112cbe4b5c6b8861d2ed611be6aa81dd21d910de35586e287f311bc0768d0307f235846b984df086e35741398d590422143c6b780771032219427c85051ad2359c2978d650fde35c496781d5301910de05e86fb04ca0e8421b8d5488df35cc8c08d7307f2358423785131a0635641088593015e18bc03b881910ca1a148ba80cc8d0b084418c8d650a5f074cbea446f8b2602bc2378d5d04e63e3c68144df9ae6143c289817a88df0c5c9a843f99ae60fe437c8d690df635742898d030dce14146b3803908de358c8f88d591aca03644c08305102642bc836966f1ab511be05793e31aaa019c03943f9861a03bc6b98593015e47b49a88d5d07f2358c23791f11ab2359419b81d3060a1d3c28985051a06359c06c803900e242bc6ad82f504da20ac03390ec87f335cc28783bf07f210d603293a087f302bc03943bb8612097cae28d6904c211f43738069015e1bec6b983bb00e635b21ddc20f0b06417a152c1d525a506c6057806b00e635842c48d6b015613bc6b3803900de20644328813016651a46ac94870e661d1c0fc8d5f08b611848308d648183006c6b8858b1ad213dc09e817280e703bc81f401b9ab2340c03980c11ac25dac0358d690b0e35ac05580b5016601a46ae91211ac6030c05c857f18320e2c77e8d5b066e006c17187e70ab216ba039c0af2d2e01ca060c06901823572039cd591a063584039857f015e03340608d5d0fde10dc6b284611a0601cc05580b5300e50046b98d5b0df6434c7cb97a081834194bb54073862e0c646ae90651ac9008e60c802b00e635a40608d570212042c011857f0b16161c6b88d6b0cca52e42a44023854a35c40d8821100460c346b041b1836235541528d7110620eec6b282a52f490eee0d88d5509be35741fc80f307160eec21a880487770eec04083131abd0eee0d883bb1aa9137e18b82a51ae2008c0608d57021604240d88d5507f203cc0148c191ab207444be84350a5e099a011c023015e033c10780cd0b2235b2152c2a51ac206c46aa81df00e635a430283f901e60c349e188d3086b03046ab802b005202040418d5f086a35aa21cc74728890a9610880c11aae00ac01482a50102020c6af8d6b062610d62cc8747057e065c2a442a5836235541fc81df00e635a430280f311a5061690d964509bd03060c280c11aba06c46aa81d700fe01cc6b483f901e6008c057830d27860a9406680ef1ada160c4d088050d0a35c2152c1b11aaa075c03f80731ad2017c1fc857f0b32167c41a8d6b1ae22364242860509ad06166b08211036235540eb83f900fe017c1528835123203046ae8185071635943f78d7100e635a40d88d550c0a075c34442a5836235540608d5d030a0e2c6b280732b4e35a20c2cd61030a03046ae80731ad206c46aa82a51aca10d48858d03128a356221acd61054a359410881b11aaa075c03f80731ad20fe407997cf212d0a960c282110182357421a80731ad206c46aa8023015e15fc2c180cd1ada03b468190651ab1061610880c11aba) (q (ReplayFast.packedGroup 6 0x41b446c881309b6002482e4267848635b401281951aba0bf40088d0304e608446aa82670dce1ff42c5801b803635c2133c2431ada00940ca8d5d05fa0044681827304220fe437588011ad64f6c4388d5e8487134401281951aba0bf40088d0304e6084405782430b06099c6af8313019a019c6aa873f12d20aea1f7c1df2f490cb632e819a857701748684267832a357404085830022340c01282fd04e6084402e977121a1065618b8194841f152c2964195832a35b403480af21390656034802504220044681805d015e083c6b9828d0eda03342bf82bb0b3a35a40ca859f0b32099c6b88d6b06fe22fc04183ef1aaa0e841d68d63065a35921f7c605029658840028850857735cc15d84e91ad10aee37380111a06009410885991ad6439c46c881d2d45083e37d820f1ad200940088d03015e4b6c6ad827f04c206549a8420f815e16749a840259ac2009403580af041e0c34066420f9ac2167401240c3807242d2012c0c307f20fbc6b482bb015e35b40128d6b1156357c41590f31aba15dc0338d550022340c87388d9103a083c39f8807060a359423690f11ac522ae6b482bb0022340c6b680251ad622ac6ae83012ee2201a455c3ef015e43ca012cd6d004a50322bbc307067500961f780af21e635746b48583041e0aec0088d0300ba0c34066802500ce35544558d5f0e8e0afc22085771ac922ae2c180111a06083c02e83010ffa09dc6b1846d1aca43bc1c5886b9dd2426c9ad47c9860e5ffa219c30727310fbe6b4940d0576030c0088d0308b635641fc8d6d0b3e0fbc6b888d510ca339a1f7c0111a060fe42cc84331ad90e1eb31903705e90aeea069197018635cc057832f07f235b415d8d6900d60e1c9528d70870f13cc6b3801122d2340a15dc0c3057635741fc8d6d041e1b9c0088d030b061f246b883ef23220e1c6af93db05a235ac6ad826d006e01bc40988cf2c4217e43268d6e870f35c40088d0300ba0e1a1f7cd6d0b060b040088d0300ba1af41788d5b05a2357c1c3c08106022972178c26d03fe00dcbcc822710d6206a15dc6e7015e4fd403490848187004468180af01861b9c1c382bb1aba01a49718d5b05e235a403983ee85e30c2400888bd1a050aee06180af0dd635a412ac30d05e1030e0088d03057601a46ae827b12f20aec035806900ce1c349f4825501861ef41dc846d273522361298881806e4142061c2bb00d200446818d5d04f6019c6aa80c312da358a061c2bb04aa030c236833a84ab004468180691aba09ec03382551aca0c142374871a10e3c62428c8d9103a5e62301d02d04c10fbebf38d6c86670044bbf42bb8022340c0578073061a35b4066820f0b3a16646b48d6b21ce236440e8333070e482401b8d5b25c60aec6ae43878022340c13d82871aba4b8c6ad4333815e01cc6b680111a0616646b5859d1ad2439c46c881d0b3e35c410782bb1aba1c1c03880111a06008c60c8005007200dc6b38d5b206e0814944837f075643d215dc011070e340a008c3330dce004415d888d1ac10aee00883330dce22046b486031ae635640328023015e08441f78d6d0b26141c0668d6705f20c5c189831908fa35746af8d650a2209d404082031e32074c6b782bb10ee5f6c46c8d5509b617dc42843ef80220ccc37388811ad2180c6b98065015e160c3b688ab062e03342cc83ef1ad623a439ac4851a79004619986e7110235a43018d731ab201940118c19017a03ac0768d611ada160c39a8d5d0e0e0044140828b1ab6358c0259401040a0e5cbe9802f12fa4a2423d84971ace13646b5908b2f05004619987351aba1c1c38186031ae603ac6b080ed1ada1db44408d690b061b9c6ac80af183200446aa979511d223b4845889309ba258c2fb95a91ac9004639a8d5d0c0635cc0758d6101da35b43b688811ad2160c06783330dce018c6ac806500460744bca88e911da2394845889309b217fc26e8963002212146b38d6511b635ac02697f72b811cd64408d690c061cd46b94333910235a43018d73066635744388735817a02fc07580ed071a358439a8d6c90e322046b486031ae60ccc6ae86eb1ab20194057887111563584039830d04ae35b40668d6b0b06167c2428d7109b23ef44b248ab9aba22043018d7300ca02bc13a88ab019a164c1218d6c9157180c6b98275110235a43758d5906260c646af8d651e323f944b14871910235a43018d73066635743758d5900ca02bc4468d610eda09d46b685930a0e03346b383130632357c6b2851108c235bc52497db10e211da446c8811ad2356403280af00e60c3412b833b1ada03346b5845b041e160c2cf84851ae213640ea968311a90cce3018d731ab2019405783172cb64ba4acb92db2fa6357c6ad888d019a164c6b694db06661db4c0a43339ab2164c6b6859f1ae2083c2bf8081110235a403185a71f7623ac17d88651ac207e422d8332911b02044408d6900c6180c6b980cf01d603b46b08d6d05f60b0c14085831311222ebe18d54910301ec82b8d610b3a180c6b98d5900ca02bc06682f9062e0c4c18c8d5d1abe359413a820311021b9c128909b111e258c3b697d89103356418c8d6503a60c4c6af808120ae35843018d73062e357413a806105f2084427d8d6d0eda258c447888b2136236c87b85810b0a0e2c6b58d712e0a3552438c1631aa92146438815a8e6b) (ReplayFast.packedGroup 6 0x47ec13f8d731ab64dbc96d8d690dce17fa123c0171aaa077401280cf0022340c02e8023015e35b40778d591ac244d4230914f1aae5eecadb4243802e35540ee80111a060094067837f0172008c60c81b11ac221146b18397074608446ad803704fe58ba108c205251106c60088d03002e35541bf9116832b0dfc00b8d551aca077401280cf0022340c02e8d431dfa09ec1398d5b1ae63584035c06711b62014409919e80cf009400b8d55019e00446818081001a357c84193cf0dfa359c40c90cc802f019c0aa801700ce00940088d0300d6357444a87bb036101ae01280171ab2019c0358d690c3a35c40ea80ef1ada16140088d03032a033c02e821109d629a458989b1048a236a108c025002e35640778d6d00ce01ac6b4861d1ae206542fb80cf0022340c02e86e7253a35ac1528247049a28b2035c195119e009400b80ef1ada019c2fb80cf0022340c2c1962109ba35ac37393db1abe0c0403541b1832a233c012801700ce17dc05e80111a06306444a90370dce356c9b490a70c3207f46b4935909b9065603380250022340c00b81951aba22543dd8813019e02e40118c19109243346ad8d67206e08141d59288832b204c012801701de35b403385f7019e0044681818504f609b46b98d5b219a359c9e78d5f09e60c046b4858300d75dc441740178022340c6b0806b1aba09cc00b8813030b00940678332802f019c00b8d690c3a35c40088d031ac201ac6ae8273004a033c41888e9030a35b42c285a30d0a5e5495d8d671ae635ac13386f909bd06164878067002e35a430e8d711ac201ac6ae80111a0609cc2fb8025017a35640ea81b10d11005e6b0806b1aba0bf40088d0304e6019c2fb81851026233c83681950e7e094400b84da832b00440788024830b00446818d61042201ae0338025017a30640aa806b1ad21864310936880d7019c0aa8d61004a033c05e80111a0601ac40996852f2501ae03381551ac217dc01280cf017a004468188cf00d6059ca0080f12c4235bc6ad8d6b04fe5a1442a86e727c2359cb3b832b0e8e357a035c06702aa17dc0358d71004a02f40c286e704c906162c588cf09b901ae008802323a9019e01280cf017a02e40088d03004602bc60c815b173e019c6b4806b1ac206146ae83ad07420ec41d58d651ac60bfc22e82892f46204c40d8fdd11260ca40ca8d5b040a4a246b389830dce4b6a0cac2c108ba0bfc1bf8025017a0b0c6af820d056e0fb4218418580d6019c6b480250022061439f80f0830b01ac6b082fd0022340c13980671ad2008c057815b173e009406787fc80d7019c6b48023015e056c01280cf0022340c0358d65075a0e746ae8d6304ee01dc40987ef085d01ae0128d5900ce35a401180af02b62e7c1bf80cf0022340c02e81d300d635741828efd1ab6061437386eb1ae606546b397b1219a35ac40b93db1bb9065636c91910a1213520c2c025019e004468183051dfa356c6ac81d300ba260c3458d671ae64f3c4358d5e80d700940088d03004602bc0ad805d074222546b186e72f663f4c6b54067804602bc0ad8b9f06fe009406780111a06017403384f102ce359c6b1806b01e24334bd888131ad641b4b2f86e709fa35cc14781851aca5ad47e98d5c830b008c057806702ce358c0088d0302b62e7c01284f100d603c4bd88d6b09fa35cc147965f0dce359c06790cd102641b41bf83ad0752357487b82531abe356c96282d90e8e10049e9406b89ee019e01180af02b62e7c1bf8025019e02fc0088d031832019c6b680ef1ab205ec6b083a1073a0e941cc8d5d1aca554c13982fd03a61b9c83b4067804602bc0ad8b9f06fe009406780bf0022340c60c80671ac235640bd8875073a0e941cc8d5d1aca554c18281d30dce1be43458d7280cf00442d08025063603c2012c0671ad216740338d6908de00946aa81dd1aca01ac1214025830a019c6b4806b004a06546ae80111a0609cc01180af02b60dfc2bb881320da43dca038d5e8aef00446818025032a08466ae8273042201da0c2c0671ad213ac2bb8d6508de019c6b4806b030a3554121c1df230e35c20c2c5f7048635b40c280671ad206546ae802504220044681861d1ae24a744188d6b11d2168c34292ba8aef11bc0338d6903ba0784445446f8aee357c0c280671ad201ac01281951aba0bf40088d0304220174057846f211a020c6b58595280d15de0c28025032a357417e80111a06084402e8081211a11be0088d03004a06544188d5c84cf00e4bcc4243830a019c6b4806b004a06546ae82fd0022340c108805d015e163c1fc80cd0626357c0408243211a205c8fd97fc8487019c6b4806b0b1e02bc066831921dd06161218d71004a06546ae82fd042200446818273030a11bc6b280671ad201ac8c34243804a06546ae82fd042200446818273030a11bc6b280671ad201ac05785850b1235b46b583192101061605980671ad200446818025032a35741088023015e2e7c0ad861d1ae216146b691311062359443197d51ab1019e01180af030a02cc13380670bee2e7c0ad4185832a35741218d6d0e7e009417e80111a0609cc10887fc80cf099c03381850b0e15dc6b54185848635b401281951aba0bf40088d0304e608440c2873f8dd60fe22bbc2431ada02bc84082431ada00940ca8d5d0022340c13983f906261bac6af8f1910ee)))) (q (q (ReplayFast.packedGroup 6 0x9a468f47fd9d3e34741398e9c8e7f00fc06981a7255a060a37fc029003a08ea363d22f0dc11b0e3a782af08260bd2345c7ab0e3e18c4b9783cb10191a1620e959b06f5177637086e50f221f8c1bd4577893e1b0a26fc4c92761135620b925089331aa43959526891b1fd45ac446f88420712217d3130d8d0fe6017811f2b190fbe36f87e323650eee110932e874b13ac9c1439f891615221cccff92de50e5e7c28404872b16342ae8544804b00946d98da1058636b21c6c7e308e10ce6207847286671f94239432b83ce5572169c78b0f260eda0a0c79902810aee20d840f03310a3e0348210850b0d0c11196f10536500c0d4836484a7044c9c985dc849f12e426685eb2a35093633a82478f3a57ea121c4bb1bbd08be3a986e2844f4f9c24c41b18e960ad499a919a832b18c4a4441858e9e0abc3a441398a764672060c22f02720dea05cc09f017a03a47fa82b8815f03a404f40ad8f221e241da40a38d462b22035c0e700a2028c847867d1ffa42a2033c41b08e900960128f2b058e3b8a012c2c9058a3b4a011c30d0671006e07091aa802f014cae040118f0e1f9a007c02306fe01ac6ae80171aaa003c0128011206e356cbf997788023008c1bf806b1aba019c0088d03001e02d401280cf1ac203c417d801b1abe35a41fc8f972cc21b9c6b589830e8e5e22011c06b1aba005c6aa80111a06003c01280cf004602bc05c8d6101e20bec17f8d5f1aca0fe410696a3015a602c40940b980d6357400780171aaa009405c80111a06008c60c8895018235940ca8d5f2fe6356c81b82050e0e0e9c0c24195818235940358d5d00ce005c6aa80111a0600940678023015e08340568d57219e00c401b8d5b216e0b44b1540c1804a03bc6b6806b1aba019c00b8d550022340c00780b50162033c87e806f102643ec4d440ad88024b2493e81a10cee5da2035c0111a06356400780b100460bf418283011ac235946af806b1aae100496492c5034636546ad406b802e35540358d63004a019c0088d03019e0f548bd406b802e35540088d03004a033c0358d5b21ae20544348037001e0c146b282fd1ac211b41808d5f00ce008c057833505820b4c112835f015a03041bf90cf1aae10049649379034103061f587cf02e502b60088d03004a033c0358d5b21ae2054434800f05fa35841828d6508da0cd4160822506be07fc0338037044e35ccb9480ad07d61facabf40ad802e35540088d03004a033c0358d5b21ae204c8368841001e0c146b280b5016202fc60c837f073e0e540a48253132a12342fb86e709da35a2035c00f060a359417e8d6108da0c040358d5e80cf003c0088d0300ce357417e8305060209b413b8d611aca357c6ad8d6308da01ae168833480cf003c05a80111a0602bc0338d6505fe5fbc6b08d6d048621d445c8d6280cf003c05a80111a0602b41cd80671236358a00dc00f05fe359417d8d5f05fa357405a80b1004a033c05f80111a06008c60c87091f460e9c1d795530bee5e8cbe38812801f003c008801b004a03c400b80c11aa9006e007801b1ad202cc00b8d55004a033c05f80bd0022340c0778d6d0b0a01ac6b88d5d0fde35946a1838d1ae613f40b9406b803635a40088d030b0a35c438482848037005c6aa80110b06162c00d8d6c80cf009405e820504c21ef405c80111a06008c60c839b074e358c94482891ace0eec6b0400f804a02e40088d030046306400780671aba01ac056839b074e0ebc6b18289050635846ad8205030b08441dd8d66815b005c6aa8025019e02f40088d0304be099481c8d5b04fe0a1c6b08d7301de1bfc6b68d591ad25fe48f9406b832a003c0338d5d00d6005c6aa8025019e0044681805d20ea001401b88051ab60dfc0d8406b804a008c0578081010601fc6af8d6b1aae083420092c924fa068432f976880cf005c6aa8025019e01ac22d80671032219477c8d5880cf019c0c2406b80ce003c00b8d55015a0fbc0354195802e35540ef8d710fde003a035c06700d60092056c0171aaa009406780111a06020403f80ad1abe355c9d2905480d7033c00882bb1a05019e00780171aaa009406780bf017a0044681805d04e60e3413682771ac235cc6ad8d6301de11b46b68d5903a2019c46d908d1026422c866806b1ace00240028805049225042798d6880cf005c6aa8d5903a2020403f91cb00cd01ae01280cf002201c4681400f802e355401280cf0022340c02e8d6503ba003c6b081951aba0e2c6a1827b1dfa35cc0358d5a832b003c6b081951aca090e0088d03206e356c01b8025002e35540778d6d03ba033c02e96631abe3ba440b9112801f06540088d03001e09fc13982471ab608146ae400f804a033c0088d03002e35546b281dd001e350c6ae400f832a0044681800f006e356c0d8c205004a02f412f400f802e35546b281dd0022340c02e8025019e41d40ca8d65002e355401280bd0102000c0078d5f0362356c10382470486204c836824d28023572126c38b049d091e01280bd0022340c139825f1ab9090e01280cf002201bc68141b1832a005c6aa8d650022340c13f81b11aba0e2c4b741b1b00606566b281951aba06c4006800306fe005c6aa81dd004a033c0088d0325ca01c20d8c37f002e35540ee8025019e02f40088d0300ba236c846881310be422c83f82470362090c6b08d6704ce) (q (ReplayFast.packedGroup 6 0xa5e85282968aef127ca4985768e0316dc0bf893e8d135b643c7923e848719241214463855a1ae410b41f1884245ec0f889ef22f61c040f88803159610742098419167e545c23146578c5e05d2231c7e50cae118c087919a88c72f2c0bf90a3112e227c456885d2142118c8134657979605fc2e681132bfa405c44b8b19202622b43df919e83e31c0421087e5082646ac322880315960b040f88bc51666298c4f28b8f079a57f444b88a3078e20c458741f18fca19140f889d516562ce40899121146e195ca9d8b368caf1a7c6ae8b3c83e346240bf81f1172e20c45818eed1162294c45383c683e305fc2fb85b5022644840d695fd03e2225c44f901310ba23dc90e8657244e176c2c48551007e448c344890f103d200e56591ab22f6108420984190fca2c944ec8b6716c219145a88113100654ec5af48038d3e291411087131ae51a9635386a510052b2e20e841915961074a1f46459f0a19142dc94e509e635d28dcd11325e20f1a8d9c1e7033946ae20c957328dd405ea1d90172225467e85084251796534c97b519b8bbe2e728c8c7f7167946263fb89eca303572c851517b88320f228bcc7f5164945d63958d8aa2d31aa4117486d81ae21b28b3c4bd086d263617e80e314ae09cc4c6515f8056008409d5009891242d20d6c17f2bfa40240d6514fa4c654a28a4c4f92e61451e315953f0c5141beacc906ea273037c19496a103f13bce10081ff1de541be3df906f249521b62a7858110d944de069886c8e03106420984210e0144ce0aa8844a247034c0465113884e0fd20a8c1dd02a11c063f2868f24d61edc3f88701222544861df92ea87770d0c1dd4a1b8f220d5ca9443cf879e286a380c7bf0b821f943ef868f24d61fc487e84550cd216648f38743249a1c043b351178b821a3c93587b723ce189a889c1e512d935d63d88d75205d0c0e18283031de1442e90882eca2034bec1b250fd8b821a3c93587b70fe251ec0f295aca1f71e343c38793171543de3f98bb4a1eb0414bf84ac9959219ba81fc121025e00ba7c0c1cf207d35566aa8f80908b1eec42248fb839e23ea879c03912c143c62c5980082af03840ab4e7381c25d4229bc537242524be2098e72878f0f1c49750ef81025b52876c0db2d453f460148fd0a1af106ca23505384e6414a4d1c5871345434e2a697e29b6719246d950d18b06460a126c7550499433e16a931e8cdb0b6c33650cb8e125f82060c41d0181008e0778022a18b19e493350bb80665ab285ac63f2d9942be2c69636a15317e4b12509d834a587a84cc3dd2c81425e31d9248a11319cc91650858e96466a6c3c07d1b0d410e0f19042a0ef03a4b83507588a257e2834c0652c11418620a95d2a0bf0d5cad55057883257c27e8c01d1fa141560ec90c4a0a70c6c9684ad181b6482a145c28b15a1414634a94b2a09b0d54a6b5047847208f410396c686571994195501f80aa407a81fc0d3220140760eb969c900b098c130837f05f22012035c2e100d53ff6162969e9fcb05541d897e49fbb00dc14397989fa7079494f432d83ce03f40db832c88d711ac3f34fcd8cca3f327e5c3130e8e487a7dec687121e217a7ddc5130a1a269a7d1c31504c93e3e347867327b2521c9164f858f62594a7c0c1351e571d549b34f218f261e2ca7986631fd13c7e20796009e071edc3f894a70c461124aaa4efd8f523c0a771c20728893b4e33d93fa9d530c5ca004e57910e0b3a71bc52122a2147a713c64724c9377620d89949b6704bc26185f09b5b096c10b4949867e25226d1c4b10bd9365627587bb0b72188a6bbc69f2ac535d6b618628835b044c0d64d738d8a4c4c6af4d718f7618a26b7c75f019935b63af80cd0d2a3792358c6b10d6a0afa6b5c10506b935a633c85ec936326c46ba8d769acf485c9eb4d65ae4a46ea6b1c7172ac9358615a82169abf0d0c1b24d5d844252ac9834d5b876e0ee418a86029ab30dd43c687d4927f14a449f87369aaf0d2c80e4d558e9a4d9a21bc74b086d35161a389489a871a3c2e092368b4b160c2d24d3d807e129cb36808a9a77088c48f90230ef61b12418c3e125d509be13788309a5f127c6734d218b0647ca68fc1d103e9340e0e890ba99cf0d0c78f40b98d5604e43a88437267e081c02882db0171312637d965a983312f4b5f47118e2235125cfd75f267a056495e439f8b2e0e7a564c199033e079c3344a5d9af6395a4d8c0851aea389c1648e369353154c2a88f76934b044c7c049a18afa19d42a48574932b0f74239443387c64c82208c0eb05a2012c96290bf08660f8c20849898c6623f448088cf10c6135c05980ab03e925e62c585f909ae3124319496f8f6a1fc24b6d0cb0fe125a613f91d892c3587484c89809237599c826915891db03dc41c48e18b124ac2469c0c9017616ba45fc1c7009e071245ed2052c4122e614d94ee9167104c15794c5004e51fa39cc73911660fca455c4e30f7e16e43cd84c309ea5664b3a902b205a00ba44ad22f046208ba445c0fd033521f6027949490eb013c050486b810e0a6c1248da290ab088438f94ce849f1f843f2824f24b20dea428c5c90b8e3ed2424c79d2b361e52422c64310f909e63a482f50b324db2137c26f04f234ea418c26f1a7609dc1358d2e901b00b4403c313056d2006110842f06cd1ff63fe88011a4209b4754480184fe) (ReplayFast.packedGroup 6 0x480439a8dc31bfa371a1d3c507075e363427a804b00ca117c70b8e5b1afe394c81b841101ee018c06983a71c7e419c2c38e5e8747012c283850b075e01ec0ec8065040a13d41d8830f2bca47bc16d82e9034607148bd83a30cf6385c7228e531c7e1f44033846107e2383c3f98b26876312f4257823d07f200bcacd8f9d02190e8e28384f50dce012c28583af00f6076418780ab03ae050c0f984650296583c7468f731096455446c864f2c4213747bb857f26d9050e0eb8863028641fc1d195b8815702ac06f8f490bfa6064b57414b81ea012c283850b075e01ec0ec81d709ea11842328e891e9243241d8842702963d320a1c0f510c6218483f884f02865abc1bf8e8f2cc6463479741d983ae3dec7318e9701ea06940ec8dcb061e3d3c23080df03e6218c430907f109e050c8c6837f2cc63cda0ecc1a5040a034c01d81d921b6022423082c124f63d3a232c3a30bfa11847a4445f840a385c7228d7f1c42073c0ec846108ca394c85b8e4a875f0eac0259757040a0194439958d0da611721d5c2052b2d0e8e72985fd1ee5084653e8a15064a29320a3d757040a56340ba86d30db6286c99a83a32af501a62838205009601940a383af00d2399c0b182111d32040c99a9111047a107481088728423141c0258ebd2d663df40e981631ed6117c7059757040a06940ec8dcd01ca0844426885f03e6037c7a8830f85c249ea108c1a501ee074c8c68183225e3ce432783ed061e4ba4b3186b11fc907660d280f701a600ec82790c322f901a60a3804b040a0c5ca00958d062e500410295970e061b9c38383ab0ba213d40a383af0422160c025975700ca12cc36d84bd03b2286c99a958300d21174bf28dd71cc2392470c885901c62344410897d1b020b6caf2497d807606a495941d989660c5ca0082052b2e1c0c1d585d109ea0ebc108804b2eae019499a81d9020e4e3a0ecd5970e061b9c2c180631cc23924720845d0106216407182fb1c32422c8468e6d03b21fbc72a45d1828e0ec6245804b00ca0814ae09757062e5004acc9123097a467a1d5c14705bf40dc075927b05be0c249ea83dd285a5acc239421180965d5c0328e5d1d520ec41d582052b2e25f40838210875f081443981470a1613d4283804b2eae0814032837f075e382c7c88f870bfa1744ac6884b0db612f446c96211f16570450d9122875f0814acb83af0a161b9c57c85831b8a212c46c84dd0bfa3afa6e2c70306fe051c285804b2eae081403291352b1a37142e885fd08ba3a6a6e2c45d1bc12be61d784f51d751cd62cc8541143601a222ec4b3266a042c9c743af828e142c27a804b2eae01940e883af1d520dfc39a92e90dce1c0c57c8143109641fc46c886308ba599c0d181ab1b8a0b6c405445d8dce160c22e90f109ba122c3a385fd271e5e3c7c94af99c1a38142c19753100b17f4c0c47358a163aa409e8147062e1cd40ba83dd27a91cd628384f50a160ebc754831725b61b9c1bf80e103a204f40a3804b00ca05d485b8df901ea050c42588d9074e11747988f751f061604b95445d8b0611721d7c20510e6141c27a8f870a163e442fe81471c165abc42588d92c423e2c0258065074f0814ae083572eae563425e9122828f141c102804b1d520e9c09e83af06ae03f40a38169023e0474080823d2b6212f48f790ac828f0ebc07e80f30056051c1d381d11d520dfc27a820500960194841907f10c61cd474896671f02068c6e2880b01ca21d411484bd04791cd607981d101c203f41ab804b040a160c08092e91d0e20121d7c065040a012cbab83af2355117626e88590bfa3e321d7cea9040a1ef4acb43a79d52051c27a845d02ba0e9c0e984250a0e012cbab820500ca399c72e8e490b06038497181690dce1ef4aef8e4d2b02117cb1c81f91cc21cd443143a780965d5c102806502ba3954ad883af074e4a24080c101023e2aec11e445d9d52012cbab820500ca11740ae8e552b620ebc1d39289020225f222ec15d09ea39740b485071cce051c23082ff03a6037c754804b2eae081403280630b06117457c87bd25b52be621295df2b0246aa22ec30f02ba3904040905a828f142c27a820500ca3aec75f815d02d2388c75985fd028e40dc81c93ed1f3a3ac423b8eb5108a11741c18af8828f142c75f84f51d76057471185fd0a0e3af42c1804b2eae0814032959706fe1b9c3de84dd11aa1bf40a380f323574a2499a836d0479467e102804b2b1937f62fe814a9bf337f47068e0b1c0a37e417f8156a33740843f186dca2f70814025806508264fdca8a823d00561ab43a9914ea29b1a8caac50f9a7ae5d143714e7587c21ecc9934e1f8ade4842708c5990309383e7cd8be687ab0f540a241d79c1e075c0e881dd1ce9383e70781cf03b2387a707ce111c1d103603790bb006a003a1cbc413055e43e212fc397081901a6034802f04c2097c2e48abaa2471664acb936b0b9225f26a6c5991a99448607197dca1bf01fc86f50a58bf6407282cc58101c20a948a1502783ca0ffcad650258d6e1ae481f5017a04a1f2a776c79b229935d62208d5d881e10125cbc05f00c238d21c2c3851ca9013602684ce971f4c340074b3983d211cc82c49e593ca0702599c1c1039619dcae14acb9fae40724f2d379208527563ca837702024a2249fc08105f64232453d18300725c32401c44100cd))) (q (ReplayFast.packedGroup 6 0x16c342485180b6214244ac05b11291ace02d86b29767016c5d94b9f80b62e7a127c05b049d212602d88489e73016c840401780b6005a039c05b00e53cde02d97189e6b016cb7b4f3380b64e3a798c05b245d3cbe02d944c9e2b016c8824de580b6379275ec05b2d2d3aee02d96549d73016ca8a4eb780b6580a75ac05b2be93ac602d964c9d5f016c8304e9980b657026abc05b1aad10f602d843c9d2f016cacd4e9580b6546a749c05b2b313a4602d94689d1f016ca844e8d80b6544a744c05b266920ae02d882a9d0f016c94f4e6d80b64852733c05b230d398e02d911a9cc3016c886422980b608a272fc05b1f69033602d80cc805f016c0174e5d80b63e6272dc05b1f3924e649c892a9cab1adca9c4e5391e20d1c4044e51888e3772727c69f0f4e4e1239cc3470d420a6c39c4e4ba4aa52da724c4252141391635193169c83031c05d833721311ac6358930a9c7f1d5404e82f48d631ac44934c5580b611cc2258c54942f043c50b4e3d8b664c6271dc0292aad38be3af953e9ae7088c0898d728023104c0084e23855e53440c245f3899a4d5c2f94e21814e4ccc02785f29c3b029c9998051086d101e20a840729b1386e20a93949c33088ca0d4e17882a493a70ac7951c27016c8964e0ba85219a2704c68f0c4d38161cd96629c0712d46b4462188020672099c6210f7a13b2091c05b0266048a681c0371a0537f623e84a69bf308c43a995a29be30d0c3884de18b6635126e1c58313050dee6e1837a885b09a46004245868e0914216838e9a1f37c4687826d1bdd376604382ce89a71c4c2694dd78cfe1f9a6eac7990e961f9a6e9c67324a537461368e2e9b9b41b4409905c9b97160c26b4dc78c9e15026e2c64f0305370e3c985f29b1f1d4c8df4d8d923e4d123bdc91f20461dec9834d83893a47e26c0c341128d35fe09581729afb1cb477d4d7b884202743aa82f69a7307540fa438384e2349a1c0c383070238d21c2c3851e29222613f8d388393015c0e440118e9e004491c4285923a249c456888911420a125ebc5bb1f3d2d3e3ca84032d252d363f08af8958f1fcc53644358f221e343c995470e150c3e324813107c610d4937879307c6105c563830e964f01648e84af98e920c4cb49430f9b665934258830e958f0d3c9374aa59daa1f3c76f4a5d8ea2131c33c916e93c712f4b9149d58e5e191c3e849c18f121e2c3238ff292fb42f41c948598d5e081436f4805954a18c4550473597ae0a6c59b41fb93c607ea383cdd91b1e06ac0d28d828e071f7c23c46b19112573a2e8c1c1026a068226ec6610b2e54fa12fc25f034112ae209840488cb1efc3148d510f2602aa22fca4f17121c745c0445d86420c9c55c44118b02153c2d190ab01190ec63f98e0e828f3e642f940abaa6657aa034c5fd0bf63d2a032c069040a012c1ec83b102ba058c03280ab028d01960b1815d040a012c03293ed029a5634917841087630ec41d54411a33659aa1d8c411040a01a41ec814700f6019418b94010e0e0ec438483170a2e164c22b80cc8823081403483d9028e012c0b5816f015702ac1a5887287f317544bc43f1a07e17c21ecc2050df6565a1d8c34b07b20eda1d7c5d5008612aa1d1c1a328210c3e7cc964683b31e540a5c5c90295075e42285c328b9052e2e3802e828f012c11e86a92cd5050e3fa87f3169904066bd8a5d1afa154c72f40ab83b20ddc3f1932280d30814acb814b0a1a01a428584f5040a012c0328ea904ba4cec18784b30db612f426093352b321cd41d1823702020b8416d91ef023a02ac0a3811d034603cc1bf86e7021a17140a181d707620ebc1f8908320fe5c821f8ce4f1c76384c82a8dd08763075c031858307e20ec4845967d1c2a374c72890551c790ec6431966707610fc684183f910962364b3e8f351ef23a5482a8e088763387470d80e3127d0ebe7578eb90eda383a055c20500ca0c3c99a84bd020247bc08e850b029602ac0a1d0b702e902ae10280650a1a0c3c99a8ea9009612ccacc84bd020247bc08e814b075e04342e281430346141c28587bd09ea0e8c11b82db01e6097436d873506fe1b9c0eb90831086212c42788d9076259f475b80ab1c050ec67498f77231a3cca16fcac7169d0406025820500ca3aa418787032eae1174032804b040a3aa418784b32b324cd40a5850b05be04040ba42df840a0194187933507623aa4285814b00960e8c11b825d0db605a485b83f105be0bca1fcc80521050fc63ac937e87631434754933b061e0194102850b0296012c99a83a3046e1064a3743a78c62296a0a1c14b0a0e050c6ea43a387b2047c0ba430f80ca012c75487030f7a5d5c1029111047a563420e836d07b227520a5c205009601940ae814b10e507661029111047a10741bb414bab1a053499a4143840a143408783af0286052c27a8507009601941d88e171c8a394c0eb8e2108be03dc0d2846101be579416d81f31c7e2184427918c82975acc85b942c8287143408784f50a0e0814025806501d64b8c81b830924f60b8c18786e72b1a0b0425984bd266a1cd40a68e5f1cb635fc2c3885911a220848ff8e2081570194025820509ea0ebc1d8807b0dce142c28381d703b20e8c0e08d8d074e050c1f880ab03e611940a5960f138237047a38843064254aa1f8c0f5040a40dc184927b05c60dfcac682c10966) (q (ReplayFast.packedGroup 6 0x10d499ac4e51d2d2726aa58794938f272438a8721138d472e45094c2a1fb11044b74b07960e2c0a705c7f315ca4c5c70590fd0ea2472a87ed319262e382c26086d10f821c3491196112a3e1f8c10c87c528de4c7c58b8be316fa2abca568087113a221c16682cf05360c6ca078b3c9c172b943e1924d262e1e6436887c10d521f14a379473263e2c5c08996590682227c97e88f7093a5cbc80a932321ee2f243f0868f1c1643f2993c6811bc94c7e3f989ec95b7044cb9749f78c622b6a4e4c9c90e3227da98ccbdf0e3229b298bcbd90e3e29b2585cbad0bad1e8e3d187a516154c4e931930d90e60e92983c17b01f605e297dc34115e94bde31d9246a5d739746d1c6490bde19246d18f4ca5cb07ac0f487f0a5c717143164b078c622c1a738c51f0a42139426749f18d4627c26fcc41d1bf1064e209802b003a3ae474682a7032603326edc7870869364ea25869a9b0b1edc06691a90d32189a4d5c9ab0dd6364c6c28ddb1ce12afe294873c94472afc1e283cb14452afe3688abf14612e56a4f8b9496131e8458452d78c86538a96ad4872cee1472969c5b722952afe368871907a22afa968d02703ca49a41bb52cf82a62112091c41f02463a5c1bb52c983da07a431252c580aa00ba919d2331cb54af63fa8afca57719248fc43a58f760e9239ec3470e792c263d187a5161147c68f882eea567044c97e52b1a2de495a957c7551dd93dde0f38f76a55b03a4a4c45df9e9a177a6d4c5290536021c6d452a58ea225aa950c5c51cbd4a7e09a8b17155e2f8c59e94ad0536227444b8887115a573c8b6831b253b1094033529386861762944c16d08e549ee06394f6a4df10840a044b7896e5c8a86ec45721b949ae8bb922d8ebe1502184d2e906111b4636887c124a146ae8d593828da31b4422383c89497485c81a82370b963f3a368d22d0da2496452546d1a45a1b449359035046e3a4c1028a4b249f1ee4927526b80b242b4525870d210a1ee44ca83dd2d520c5c3f180ad0db9499e08383b6a49f0f741da522d8da248b402c90ad0f321aa42598f3307920f7492c964f2b1548b685686a90e1a499c36e51d180a201540e546d1a4d61b442238a4a8da349ac38690ad27ce1ee43cc922d098a12cc74991d10da25aa45b5879506260c5c08393811d114746856926b245a131438686df23a2292a916c70d27ce1ee4370879116d65aa49278317245949ae856870d1b16499e3f187c1132a51ba92cc41913294946b25946e8dab1b549284b6b8f725aa418b83bc94971fd452587210e322daa85cd0b928dd494e2639722a3d31a3c8f4525194461c54512524f8e1a01e40a686c6a49b49349274db1826a36c2927ca6d0e2a29a2926c721245f1c645ef4a4ba45e292a925c7531e91492606380bb066d48f606584eca45f1c54524522d8dc21e443c486ad240e56cc8a2521b8056008481a875324090c26130830905dd48561849412a42702f406585aea41f3e6c39083a7874e294a888d1110dc111a623487e6a1734b6485c920ba5b211e25b9c63116e548163868e891e621b72901c4c129d947461ee91d0a3b3130432491d8937f190c4df51d18e1a47440a68f30a40313d40329382a3e756040bb49dba906276a8f8d49905e5476638695e30dba1e3c35783f0a3a31e448e851d58f2247528e8c78923a14756aa286dea3a30ee41db88592b61472e38695e3098e297436e91c58d5e3d328d5c0650a39420e3249257210647e28cfd4bd1441466e01680210475463697492db05dd461e20d94eaa2f74f2c2cb916f8b7619cc56480fd0cdd4556aca91e72e4d453e20d937887330d4c21d8135073144b62e1804ca247014c0e54399a93649e4a2b8398a2371e6c3ca511180ca146a886c6690fba1e52882c455019911361da83b9089a46a2880c679096b13242f785ed096a3d32264c6790b7a39747a684c90be943c61778fb505e5436eb6085eea19307b406650c381fa067a85ec59f061a0332856c2b121571c7c38d8a6ca1430d4c21d9459293511960ac8464952f2a5c851509982d2148219cc43b0671420e2588f4ca1030d5caf4506f84b65762830c59f1e6d41563b28763019926562238994a09f086484f503f829a00ba222c445019917662d9811322021762812c21929814086a21916ca03f16d45a590a29fe7108404e867d038d1d763ad875d01993f961a38fd3853622d27dac0510479051e32581469f3f16dc2694f9d8882103c3dc93412dda49e239ec29b0e793e661a0871093331e6c4cc48b58a5216dc0bf88b50cb13e4e3db868f0fe12a5e0bf8a9692532474494956a9b7310944b74803900636e4b4a8f6583123ada7acc697019936e617388029b6f03c475a4db59b7236dc2a7854d1b6936de7ac85531b6d3d6e7e7823c9b7336e47b285511eb53e2e06380c90ecd3e1eae196d7034138fe2108e3e9f07039c19d4b2786d22c9a7bec1e50389393e2d98e4e9ef753e4a794e0b9e42382a7bcc3e32a093dde801819b06b63ea20a3c3e71f7d016e02d81469eeb016ca04446580b611927b9c05b2bed076602d81d88297016c0a540ab80b602aa1f8c05b07e1075e02d81d69ea3016c8124f4f80b6407a7a6c05b207d3d2e02d906e9e93016c8a74a1b80b6286a6b7c05b1add3d1e02d8fd29adb016c6b648ab80b622aa0d8c05b03611b1e02d86c68d0b) (ReplayFast.packedGroup 6 0x105ca21810f141e466c398929f218615dc317914500f651765088478a1872b1c87b9473224a1a2c1584a0fa89651bc20b8bd528864c845078055043211c48618ab728ba571c537886b96fe2f940518ab9168e2fc4590886b13f92ade33f92430e962adc5f250c3a896510c5ea946f2642015408790c328ba51b6584946d28ff519c563546d87621f143e5895711e651a687b972f28e55176990822d082e1e74355945903b1430ea25946f082e2f54a219321141e116c861867f24861b5c36d874b0f8a2b1ca2e946787964492a2ecdbd1ebe3a2c01f945d07623dbaa2ec16102d639347598d4b034e5a32a2cc7eb08e551362608436a89704c4a2154478a72397c8b35269aa0e5ef25ead44306e210cca374ad797aa2b5ca654bdd8f8a1f2c4ab891f043e4bcc9858bdc9f173e2c9344ab7956e1a8c5bf89ef176e2cfc3808bcaa887510c920946e94c3298450a51b9874e29ba7f2cb1917c246e459f4a6194ca29ec4e58a61146628ec7f28a4ea8870f8ca3740a381462ac26dbcdb708e93bd6124829b1de950fe38690850f8950ee7c5819c814729bc5f08b3f0646028a9ccc313258548165ce849f16fd1b265d39205068e1eac36450dd8b8251ea727cbe11c9e2eda5e8c7b921b92e1600f809e968b57fc3b34ab7968a27e45df8bd1163e2e147f28ab6a40b48145c453638e921d84961522d8b8a4d8a5b8caa316e2021c4ee4ded833a0794bf54bbd8d2a062a5d1d33f009e1b0a5c1c74f1d321d24010922c96632e3c6f6419597062ef40ca8ba2815f02bc2b94b2ba73215ca58ecb2b0c622cc23d0c7a10f4a1fcc58e540f880a079420546138c264f7a406c1910cee171c29f866e8d6f170ca5d45398d6e203429c52958b665c4a74cd29505dd201e403919c969b2d345644af9886e1d2c74c8af8a80f0d3474b880d280d4b467b985930a6215d229ec41708e63dcc968853c9baf1d5c6eb453d8d2614f2a04c4ed0a311d0e3ce868f02965c9c29f87431d2e51eaa03c7911d2e14e629c919c8aef15dc5f352a18c7612c4271851c8aef2e745bf8bdb0aee2f827dbcfb70c56145a902c49f174d3bfe31384fd0c593b2e34b862c97170bb417b874f1715381e8dd86289c0318b40b086229bff41e453d4d0d8f3a51eca9c92a09a17381c7008dfe86f7342c1348d0c849f093c1bd4e338bda1f843714d2d966611d2508c337089211ca507d08f08f1281e33c857a8de7069c68d4497892e1bca500d0a72d6211d2444c8891c6634b41398ede91133bfc4448eca93ff27fc50886a3141d27fe50a8a09140227fc5038b092409500e1f1841727a611ca29ec53d0ce1416e069905aa7c73b0c6d282c71de111c681b903908e10a26705828908ed223e06d82fd0652223c40b909b2c153b0616895029673382c239428982f22ce49ef427785120a0c13b8ec0a7a70ddc1d48170a7a300d4019800ea79f03640fc528d80ae01641be52338f1e1e2c9194eed8ea23bb283cca4f0a522992722c3471c893fde073921a9e530c343b345778e1e1a7c2bb405ba0f2131c33c87511e5251dc028805b251a027c05f80e90a923fda6e4c54d0aa637229c2d079270a48fa88bc16d02be38262e087b71c112d8e33a911692931f2c4ab86a112922d8a9e1c63f0b7235a2986c72b26194eeea338624957f1a8c2da8abea76b1d4c9d053a5806645f29d0c79927294e76b1a948727b1392e1e58e4a95af5cbc5d844cd8fca1f8cb0a437b9e520dec2668e9493ef27dc56b539b846210749c683750966131474b44c9a51a1324b6c5399acbe14626bcc4131af14e4e35093aaa71f131c6e95385825e04847984d7986b20aac2058d791115091e3a98246a68b3a2411740c18462130406045cf8b9e4d129c0c05527994dfe11094ac8eef0d843bb87caa6f33a5c1ba4ed19da22eca553c321154d2a561918a94a6271cac989536f85ea51b417b5363a00e51ea441c8d911053d6634c8f58912b0244066412581c253d2060c41d024a2254117879101814c667139362a34703448d14ffd81a23ff298bc5852f6943d607093189c47038498b4d2181b234821d2c72b074918860f286209c2f19dc70b49c18826388a397c72f138114de33a85369fa300ac7e844b78d5a12da1d4c3a921e94d9620096ec92eb01744ba485587a221529b1c6792dfd4d66103962aa0eb031c83a51a3807e468a488c1db122125a601b8968a6a3037ca54401b83aa006a446c26d11194d26aeb974ca67f1d3ca5053198b06168a98bc1d503ed45ee3a595a0a2df45bc2a180c924d245ea94fc057099d486e3b18f72a40b16cc1a38e649f43024c9d94f498b6e351272dc45308a203326fcc4531b5625ba6d3c4412d512c2e3f087952b023e82576c12b0cf611ba3e2c7f30da22c5c98b87c128de369c901931928b61aa457686d10e1a1f043e287c328e629b457283411bf2498c3a98f492db6486c9918fd1043212741b0889f11ee4c4c5854df9955e087494f4aed9b4e1f04a37870d083e04a41f1927109aa37e41a78351046a48143f0847308f2072c1858aec9b4f369c98c433d85c20cf2249c02d0926396a6cac63b1b29382e0bc93072fe1369e3f98da6886b1e7438684349b4f42b4a2d8e0b0e1a5b7499e80a71c161f043e2946f263e2f8c5be8aaf1ef2105c1f18087167a11cc14d82411b4d4cf611a8498886b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a2ea3786ff01461ed43588735158e1a2c15847358f3a1aa438f879510a210ca38fd33d0e564cd46ed46b18dfe156c3588ac728de0f8c05187b51bda3eac39a868b882e0f8c239921b00f64f4c087912528e61a2c87b46b181461ed4a37855b1f56105c354872b267a0f8c239844b1faa4e0c2728eb11d2e08b410b46859fce13c42ba457789e24e0a2adc7590145065638e821f06461ac459f41778e965842060c6a10d4629c2051c1951632028c37f946f032a05dc59f80c117ca29cc2ad86ef068e15dc3aa896b175e2f6c3508e5917c115de539855b0d0a2f6a29ed3391272358a0cac6ff2a7a449437f86ef01821f140bb80a328de0f1c38f94730e622c241e581950f961d544b589570a7a50ec5d58d4507c61a8c2bb8e8b02fe2f3238fc0c1285d05dea37817701451bbe5638a6e8ac3092435190fe84e309c4590437d84c64fb4b6f4369861e0f22118c7f317bd0306051837d018208c453983690ab615845ed8b19049a1a161a3947316fe2f845db849f2529158659f8369818254f4892855f078e2c2405180c106fa08c45399473049a06563e5895711e61fcc1589255032a2dd434f8de084631d3c20e823106d210dc26284b31d321a14156811f1d110df606080a3083a0af45398561167e2f6c1be91b913de2c642ad8baf0e3e24ac5e58be1176e1a7c124934f0bf21bba1becb3f173a2ebc39d83bf1632156c1a38be717c2393c34f82191012285c1be473b93de1c7c452892b1632156c5398bcb068e29bc5f08bb704921a7c37783930c0a4d3a38fc55b17c21a7c6a28b188ac30304a9e80a301820af453983c7056251fc29e455f87962b1a29ed47316121f2c4ab87f3175a12346a28b16891b1a7c5ef42bd86d20af21e3c7f316790da61189166857b107411886ab086e2e0c1568e89098a12cc08f868484e31fdc57f417787c64e6a060c0a30e9e1074b6480c1061e2cfc5b38bcb14de27bc0bf8fe48183030418792bd02ee0f2c584827122f20d1c24687f516c227645aa869f049216dc3bf934f101e17ec1c9427187961c7c3e5895712aa22bc451917904e20af45b08b550d3e3d2215ed113078e05fc4f5427196b20f1c5e241778fea2912060c0a301820ac2051c0a30f260cfc1a7835106d251bc20b853d0abe0c3c138817714de2f6c2ad82bd1561156e2ad8b0d0f4e2c7a2adc7a90f562efa15ecbaf17ca1a84404891d25e62f82138c6750a6e25ac564802f0e621584b2f855b0e7505de58480a328de14f41b484170abe0c3c1a782bd0f3a1e4c3c6962d06a20cfc0cf83e308e610941d488070e6a21ac3178805043e09c408784d513e205da435c807161221ac3e28aa115522a3c5568a9f07962522435cb0917ba0f2c58994330d3e4124979473595562c444f48bc3166e1cd41e5817f1d09201e5338a0b14c629ac51b8a5b14d216dc14d915a8abf0d3c3c8879d100e44aca0387312cbe15642af873b80f2146a29ed46f082e0da43ce80a30f261e34b16834f0e7614f44f982bd07c611cc224873114de21ac6f4903304dd21ae10c94a510d5283e2d993928a7b0da4a37853d0dfe1e7420b8dd68a7b1ceca37841706d21e7405187930f1a58b4398875f14de0f8c29e473ba8de105c1b4879d01461e4c3c683510e7627cc18783e308e6283c1b6919b20d24f4a4f9d46f082e0da40518351069e1e443c687930f3a1d7c5a687312cbe14fc01783e300f2482c946851a93e3466c834473ba8de105c1b4873b0dfe1e746eb473ba8de105c1b4879d01461e4c3c6962d0e621d7c1f18ac70a7b482c7b9853d06da09bc0758de88aef27c44f9453d86a21e343c9879d06fa2c9c8cd906923790da60518351069e51bc20b8e890aee0da411a8e5f08e6112429e94070ece02fc04f92d08a7b1cec55b8577294a08d4051836906da51bc20b878d08e64d641a88e5f04321e743c9962d0a7a21ac530473ba8de028c1a8857706d20db420b847307522adc11a9359204e397c3c9873b0a7b14f403d94028e770d441b4836d294a0c3c56387c51cbe11ec3ce87930f1a58b41af867f1c8a490c36b8b9728ce361c7458f2d1e2636f496080f7040606a439d4ab78aee028ca3783511cbe1e443a59363248614fc187867e8aef028c1a8946f069e3a2420b87930f2215dc37187e10ea21bfc50784d506d63e2c55b84730fde19aa507c4d5021e51b237fc30f28dd016e9c7805a8aef0d441a787910f1a1e4c3ce8437098a2be21f9c92511ee2e7480a8bca84e31f1413891b9172a2c1c4028b1d07960d1c238930b0536247471c8ef1115a0e2c1f942718f8a1bfc2bb83cb161e2c545478af3162227440bf829b0d6209c473f46ff94c629ac5298a67145a28dc2da90150d42394a2bbc7c50f96255c48f88f315ae2f749858aac88e352045cc40a3a8862f54a379321082e11c4a258577141e467402a823b041629cc39893cd23361bfc10c90c3027229bc5f280a315722d1c5f88ef51641430e1058219082e1e742e591452185467602a823b04161cc49e6919b0dfe043c8ce813928d946761058417021e1e742e58e45228b3f3c895919d0abe597c2ac87eb2512145a507c5772896510c5ea946f2642086408792a5141e3914861cbe501462f9a722cb090fe650bca39912528d22cf45ef8bad1c89283e20b879d0d56511ca2c95808aef512c5ea946f2642) (ReplayFast.packedGroup 6 0x298431787f3273a3e6a08ac2cd026a044649487c127ce312408883eb123904460e487c1059a10dc24e874b14d20d043d28925101a11ac49c821d11321fcc7cd94730bee45d45e48bdf136e2cf480f86ed0492045408886a492731fcc557480d88361d2c9d041c98f8224a41668437093a1aac9f38c490e9629a449287991272203423581c9142d20363cc87f31f36131425987b71e5d11ae3d287cb14c2255c479959f1541072620a8677101a06440e48e8d08d211ac2868a3e953f13045334a699252543250bc3eb27ce312448e42cda8fe0b323bec11326861df43e542cd8fe62c5c53487c1059a51ca345c6a322950b363f98a1714d20f24494931f15ca1f04b2c8113113a227c5368b7d17c6221c42e88f728d21a2c5578087043a489c166817d0536403459e468b8f321d4c7ed93130cfe1a2c54cc68f29d1285e4948a15142d29e6286850902f64c1cba24a17a24a10dc9f384f30a1212745348929124a1f043f99473263e2b9450b8a711f3616d49ec8bc894e3044c5a5965894d3449456384c114ce10dc49489250fe650bc5728bdf0d461bb4557822f0f1e1ab43578a6494cf1caca8f4a658c920fc2531ce57113929863d295cb2985050620c814094733ad423a4a378ea60bda50bd125078a3d4c4ab931f20460f143e0965928e528563f99125078a2b92507c413055e09e2501c2ff08c244e24fcc74b2d9127262e289c893e71f9417b49f1a67e014c36149e785824f9c21b86bd0a12141428683eb037631247728f0f1ed20bc46a449c98f6e272249cc35912710fde91083f7068e2b024b5c2ab1d31252674c8875017a0afa49cd3e718923582494c7c110d5249638693e70f8924769f384370a1a0cd451f445d855a09e2108c45d042122de06d958690d7494405148518df658f2407ce910a3d201e38e89fc88af1ee406384572d5120163a894308f4738bc8bb477f8176542a3a1d21323611cf63fb8a028c5b059c31640a381463de4a37473ba776188a38fc5530a9a367237fc9cb149e021c50a46b38fe62df2358c24b1a6a09a46a044938cea070a22ec45d16da1174249455f97022f3c2948bec8a63047c096802e897f24a498544af8eca1ed43b184af1f423792257c6950cc639b220fcfcf2381105e3b08d6e87eb2e745ed8be5176e481471e439196421c5c58f423b97c21c5c5f340a38146107ca3792710252135419e834f013249dc73b823a86fb3d646f2435194b25be45d0433d883e49c409483e309aa0d4423c847316660af6028833c848f4b7ca2240a3814651bc15e84eb048e461432183e328b61d8c20b87b70f3a11cc7b984250b5a01eca91851902f205ec983870d093a12fc257813d021e1acc74b8795086616c410c837d17b61b2c492945328e50df63ac87f3167a44942af8390857b028ca378247230a105c38f83e306fa0af453987310f6e37b429886b10dfe2c844fe8a7d17a60fd45f846ff962e29b49988bde8d632d1c5a18a3926622bd2298c7310f6e37b429887f30d622c641a386ff13ce272c4fc89f50b6a09243d4869f21fd1bfe5f0873114de0924741817f17951ac637f8ba48a631fcc59f42bd848e51bc20b80a307c611cc224844b1d22190c38f8751097a1ac415e938b046a3ac43569537092214c4871807b0a311c7e6a1868a8dff27745828a5907ea2e4a2adc46d2d510af6a378247097a4a9405186ab057a10dc29c82351d2e3432123d46f0146091c2ad86ff0e3d1cd638e8a6e8e3f13ac32193d90ec6105c1f1879d1ee611e419887591bad0e463d28347072250bc4528d8d17b10fd612483f48ab7091c051946f0e620c3c20b83e30c86156c3af86970b3a164c7818517225a147a2adc64324163dcc03d852125ae4a7c0bd4247a8de028c3db86b1261a098c187855b0d16511433f8ded048e1c7c39a873b17e22fcc5e98ab916422d1c4fe824902fe4be239dcb190e6a2f945f08b7f17961ce6294853c8e6b29e45198a3b14f629645328dff142a1ea435185b50e791c7ea3780a30d624c34187855b0d1619fc12387f30d932c5c3d2942f28e62abc5ef8b3d17922afc5be46b1869e08b4219468b8f6e170434787f106321d9c2ce85992dd1156e3db879d0e961aac921867f0b821a3ca3d87f1069e0d4481387431d1208d421b449386462a621fac17f1d050fce1fb921d06d30a64126c52322ed028e1b486ff07ea0fcc0518493049a1d645378b3f17ca156c7078bef16421b245e0455b97ca2f6c38e947316322edc90283470f56283a1fac0a307e60da437f8b3f09262f6c5d7875917ca1a845e589ef16322edc0bf83470f561dfc9a788b70d0236e41fa441d94762d1c38e8b4086d30da4a9e80a307e6124c2ad841d049a0da43e287f30f461a16563912528e62f647258b7c883b028c1f9849306d210742ad953d0fe62f643d191250f8a2b1ca17947307962eb44a444938e565b721f9d46f01461ed42ad868b07e61cd4537841707c611cc2128bdb09262ae45908b470e722fca249c68517c90fce37f868b0ab6124c5ed8a6f07e62f947078685832a2ac21f9c68b0ab61bfc2498a6f0f3a51bc20b8dd717b6028c3da83e308e6112c2248fd51d22486c03d93d3051211e4087812d023e3fdc1f986b30d0a1c2c3868be52616087c5584493a8de028c3da84170dfe1e74354872b0e3e1e542498fc724d9)) (q (ReplayFast.packedGroup 6 0x2adc50a80a2894719e432484b48147028c1e4424581fe0d720d6c2b51d71028e85587c101462a04122879b0cf226f40d6950d0fe64494a588aae848b06b4a86824509465bac52983410f4a1a84b2c877d113a225c49185cf1011128eb7589c2848b54340d689d116061a840898855145906b654087c70eaa06b43cd86791fb506b63e3950d285e106449c8a810582152c3e087f3224a4c7ca39877513662cf43be81132bfa3e6c44b889f1a86404c451885d179229b42da81ad02fe407c54b824503aa196491384a30b1244da49cc44115091f1e57c950d285e2a0433c879b0e9a4d3449c82230f8e2a0a57cd50d0f8250bc98f94730efa1f1e3ac87c695eb230c8a14a818d7a1f044358a8095e700ac0cd4aed850a4c2a540d0ad142a0f5c10c950d0fe644945408ac695af0d0c97d4a1b86b2286a567c4c30be925264a4936e95831f044358110957f1e6c2dd904d210529fe327862a87af0f240268a7f07ae2af656383d12a192ade3e080a2955b563c81882608f8f1f1c3f99125155e2afc5ef4a838fe62cf43ba8a15202d28be8f792110a3128865178a2094ff1f040518a150099288651083cb15791a460a98690867b554419e4a618e2635da514d42f17c91ade3cb86b694371ae46b049e787864dfa1e7c273079d1b2635a86c893ab1e6ca8748ab8b7a380a397c72f13a920ce20c8c54900722ac85a43fb87f64d923abc72b23551cfe3f088028e2303848db46c38a1a4802342c447249d18b67ce949a879f160c9f242df879e0b7a2e3c35514350b9e0e7873e80d7338c035404d815a42b43618e510e221d5c026833105ce1d8c75a42e7815a42b4361841b0e221d5c220804d0f82171c173846d0fde112c0d1845b0e623dc47598eb700e607542bf8f6b1452388c2fb88328b8f11b419887ef0896106c0d1845b0c9e3ad4039921b0afe1cc47b88eb31ed607547de8e22809b1d5c3f787eb08821c4405690ad0d86106c02687590ec63ad462a8a7f155a18b4342404d815a1f04398965b15821d5c3f780ad215a1b0c3f587110f8211040268aad1bca164c225859d0e622adc342960502c605bc312404d8e621fbc224867714c21d9c2cc85930b3a553c84485c7083611e4026851b13ce133a026c16f009a145a173c67b237e0b9c54181c6958337a45634ab78cf62bb43249348955b106c86b80910fc25b4c541c1cb01fa570a53fc0910ef1298633b874f21ae3f6c3c08d6c8eaf1c4405690ad0d86019c198832f0eae25bc53090ad1eb21a123abc757015a42b4361871100ce0cbcb548a610f6e1a12535c7672d5216642cf878b2a9d29868df82e70ef128a685686848eaf1c4405690ad0d86019c198874f1332105cb6b86848e2302b485686c314521d5c4cc90ad0f8221ac09a871094531d64b2d80ad215a2b1c3e080ad0e6221aca8682b104421fcc8928ecd04922f7a388d50d0e220ac2342c7c10fe61dd47cd86848c5b19dc8f485c1273a521c31647118e220884aa68a2929ce4cbc44e8b7b1732248c55b4a0b84425534514932f162a2cec5308ce70c5e360c53f4711887a282cab38a6a8d871b0c92c8a828d872b1c3618aad14d208843f991252dd655343884aad95061b0c20c87c110d6110454291252a1a5baca174a8f839a1a6a544ceb708e92a16157892f28092a0e3e0886b0d862a0ca868ac704421fcc5578b3d0686559c3884a83886a1b0c5348ac704421fcc8928a81add60d04388d42f0e221d645ef4a7f88e25bac5834a29951e5bac556443d86820d0c514434794fe2a045448a8515060d1c34f843c957f088c7cc46c3815a0ac221ec6310b6639920c6c74f1f5a1b0c86b8097086610f470887911c26063491c44d59826330413f8c8c886b0f7419c4433855e270469285991ec904b626a8433025a10d2559c79b0b721efc0aa90b51b66356c2718e92941b283438d94fe941b28343908ab2951708845454ab7893e07ec3654aab82d217d2348c69127f12aa66488ca504da305a550d72526c1075e0aa84c5074a096c0eb4a799d2640aa51ec77f1ee9285e0ac8d5a8823035c20849e7824e448a1e7c3cf1479261e3cc8795238a17ba4a4c04f12910fc62dc863f07e124762d9898682231fcc3fa9541159d02b61e48111088e02b2376d27929364ba437642cd8fe64c7ca39877d15c902b61668111015a45d43f18994815b41143dc83dd2d523ca418b838d015a0ed484086e306aa3a22406d2b124ae47e4245916e8ef319ec8c34737ab0243e2376d45707651b261aa8dac8ac31a3c9a042cda89a0b32235c41b025634b2166c1111ca210dc9f38929059a29e222ec41b27290b361ee811192522854088912484f313142598eae82232b1c1669203022107263db96a882231fcc13c81c902221d4c5348341124a1f048ba94730f4a2f8c5e48bdf0b6a15821bec76306f90fde3bc873684f3072408882cd04f21d4c21086ab086e11749f3850d0fe618bc7cd8e89029e04740b942798f8224a408889e7124a072449482cd02221d4c21086ab086e09e40138a690fe61e943e5895711e622bc14c849d08d60fdc8b6817d084a460408786a58842070416a847488d72cd49d68b2e83930444166811588424ed2088c7f30392044408a8a690f822abc364821d285e2df45e48b3d0ec614a4533829b1f564dac76741c9822229a416689251272) (q (ReplayFast.packedGroup 6 0x3140ca83bf2a0a2ab43e38bdb15ce2ac45f38a6f167e27bc4c88323043a0d0c5ce811306ca227444382cb059e573c14c8087145227445bf43d38cea14ec56443d1a33e0f4c1e88acc896f12dc3579252896f12dc7a68a5c955b106cb2449d18d5604e24c3c5bb23f2436c25c8e93130d070e33e81c2832b0a0c43581949067104ca6e4195832a1cd61419516832b065414188330d7a0efc72883832a0a29cc2b687c7157e0d4439a89d08adb15b45394807900e272a551cdd3173928964058b2a93ff3e9caeb419585060654a3746ed82fa39220caca2503290ce637687bd21410656141883315ce0a0ca378e5110660a0ca6a8a6f077e5414141883315620ce45148195097d0ce61418339077e541422387590ec22ab44ff4a9382262962545caa30226273219cc28328de0efc19c8e5115160efc32482d30f8e51d44064195832a0a6c5a34a8b877e1d643cd8ab30f8e16ec3069082944b0efc1c14a13812a03c21c1c4192c910a0e1df87b3263509f63fb8b50843f087c5458a12843f087c1118a2484ef003c5c782c91bed09ae13582770706348a135c27d04d60a0c6984a2d86ae57ba50fd3610a8d282e3f1847890bb411442e4a0784462bb24ffc83328e62f8434f89d10e1e2b9c55889ef1ae62cfa4e8caf11782383c9e389fd25262d1a235c7b908d526ce96f8e98889f0d4c22783e4815f19e40578a06927317c4966851890bb1a6c9a048339582592c55e480996e62dba169c155088e40c4ac782d32b8a5b2a3e3c447208a4d041a3869a8f4b41149a08bd10d3518361aa87b9205a1a122bcc0bf0b5a50222b8d70b1bf90ede3de8e932b660edc12d903e8adb0554275884528ca1fbc16944d585565b42257c7871f6111ae22793fc87c702641e4433da16642ea0d0c74d0cfa1054a4e87c6813312d4020833d0d7a12d4020841b02520f8cab6809924ee474a020d0ab142a12d423580412df606821a3d24908ed068625a80410f3611ac6aa841b068e11d492481a113310d1e25a80410f3611ac6aa89990896068633e841b02561de40e285712bae4ec2020c4b508d619f420d80410eaa26f4a2487870512068433e8755083651244de878705123ecc04e92772d2a03f41a38a2d08e90d1eae187ef246d0a26220932d20c253ca0d0c41b0cfa1d544de809d05120cc493b9695034203f42578eb514590a2699b8ee31af5068633e89bd0f821af493b953d1366068466a8a93106506862368ae0808312d4235867d08360d1c3f3828908f21af411c89d10882112c22484d5008212bc75a80932766047488b81a0895f1a5c8f5859d20864eba020c4b508d62744224844b0d7a08e4144841b08f219f41a387e709aa116c0d1953d25023d4c4ab891f095e4ecc0498eb5082e164c02044af88f205b425740418d7a1e940b7856d093a14243658c7918be311c60b80412d1915b605f8939298e15ca26ac41b08f219f40d181c5200a39b4912955f095e54f47ac859d275d12be23c816908b6135442e4347896a106c144847913a21104225844908d619f43a684af27665a540af811d02d205b40d08e092a7a0d1c3b18e911b6d12be235874d0fb612d420d89d10882112c224867d0d7a024c2b8856d0ace3ad42578a0b0c1a0712257c9d1096a11ac0498eb50ace15b42b8874d08360a2423c867d0af206cca9e88090d260d1c257954e90132744220846b2a7a12d4049841b051211e433e874d0ae215b475a8579250211244ff857f04821af411c845b2b8600a4b588add1d7e3cec7358eef1eaa20245cb80df03a259c24ffc7c10d7a08e4317816f1ea6255c56e851b09d209946a38a1f1a7627fa56ec7c10d7a2a4e3b187308af31f0425a86bd038a48940b485790b3a14722bcc73109d21462144c9d10882112c22484b508d619f420d846d15261f9c7d7944919aa2b9405f8093200a03ac0778c23199e40a42bc8509180e106c0d18f1501fa469456e81a10cca38041444ae588920cda549c9d1088212d4235841b23be40142258093276603f40d095070e9a2a4c3db868f0b8238042758f28952712d420d846b13a2477c04993b3021e1d34549460d8f6e3d642ce8e010f1e1e4c9fc815d0c1a1462505d6350ec63e1c947922c93a312d4235841b08ea27440499196868f3d4c4ab83471a7654321a3cb09096a04d43e089ff14160d1a4e8c4b5083611ac23984750cfa4eccb4a810f023a274409a92490342445c549d53d1ea6255c3f99023096a04d45728d3b152528b6a2487f103ce0c3473081a10cca15e24e8c74d225651243c3830d0fe2492473185790a761d1c6ba81a093871df47a7443388660e5a4d9d277013a0b0422d81a313663eec4e889c3145a1d5433e91a715c34cdc6bd8ab7840e4832516cd4912b236ea4e8c5090a1e269a4e1cae1182526ce4d98f6f1d663d5c6de816b03a645f40198d4a936705a40b68ebf1efe373c6a981d3274924e60668e912a31135623c816d09a9217662d8c13191a340c63b48099a8e05bc7778f2304d23d5204cc12701311f1e29d94d88f4b08e40fd8c8c88d712d435e804d0b9e4fcc3d287c70f3619ec4cc90e905c611aa3e3c7c1096a013435e85cf0f4a0864a8687f30d6651cc6978b3c8f4b106c220806706620cbc1688d75280a10243c681e71eb206447bd477d805a51aa0d6c1ad1d5d173e11c804c896b) (ReplayFast.packedGroup 6 0x22478682ff05f63c147788b6d1b4a2dcc78384f316de13d46994b73a78a45ac3278651034618847404b6fa0a642ea5b6c0e51a662db48768f1296db0224786870d09e63c1c01c854d04ce11fc86984a904fe12fa5abc0891e1a033c2d1854f0a9a369478380e716ae3bda5a6c0891e1a3c442c28b4d1b4a03940738d331dee2db4bca8b671e263c2c2798a951e0d2db66998eab01123c340678b6896cf022478680cf0b46152c5b34b6980ba23a447288170036000c0384b678c5602247868c972f2a3c4c37c935321ba597a5a6cb4d1d552d5ebca8b5189e63c4a5a6c07d01123c34788858516a22d3400d4b5181123c34067881311ca168c2a98f0709ea464c6994b4d80ba01ec6994b4b9be62d0e5a98f0a966b06ac831960e82cb059471842a3a4b605ac6f940ed863e07e2044c0cf01d203b46d28d33006601c47558b471032219440a8821102621340768d331d5603a46d280ef1dee033c05e80891be606ac9c891ff03e63ff476182c108c23bc496182071e0a0fb493e912f1d01022659a8f0f102a208440988cf01da34cc0748da500663aac0778ef7019e02ec5a182a31e122d342a58b510a0a3c1c8548f1116a6022488f8ffd05822d2a5a9c1a3034e3a0407e93a696a3205441088171a66017428e92d51f721d1c778893f1ffa0a0c0d386651d012d3649e80d505820b145a5cec31f963bc2151cb3509222054410881310f603b46998eab01d236940778ef7017613e42d692d51a9a1ccc77882fb1ffa0b140d181a705463a041f6930703312d0e40a882101da34cc0748da501de3bdc7858b431e1213e427792bf1e0e15448fb897301aa0b0416286bd1d864e047784b43966a3c3c40988cf01da34cc02e80e91b4a01f475580ef1dee161cb1093510bf22d0a59aceab01d236940678b47169637cc27b8b349697206443281ab03e92d1e0ea81d316873c4459dc7ef1e092cd6784881910ca204c42080ed1a66017475580e91b4a03bc77b80cf166a161c1418f0b167617dc3088e31203a051474080f328221fbc0d18b41a2123c1259dc7ef06563c14740846123592cd6409807d26a23c143f78f11148205847184873a32a34ca42cc85910e52cce472885f01b607e419394189443311c3f34041818a01045104097812e0bda542ca851a8d28663fb8a18966350d45784b2f9d1e43ea4e0c4170ecd0da6afe8897202622b490e836924410f4e2dd83d2925f2704497942894c70c8ca61821d14c5093614c824d0cb12c7e06c8b8c962b516ca304b05902e465256ec9d302262c12125c24b11112ace5278ad3043a2a724c2c5f92152261446a4aa98cca590a1c2c591219104363c78791021909de13b8b3087035bbc1c0838491773cc4b914431856604d21efca8b15190ace7bc840f163e375458a86d1081e1d6458f971507be03143988239009a0acc648912a85672c540629715047201341ef87590e62103c58f912b162a1b442079279056a0d4c3ac8ab305665c5421d837f19be329455a8305086222ec84d8f8915ba2aa49348cc488631b4421d8cdf07da116c1bf8430962b1d64b8a83df162a1e743cc8a730e622cae11c8c9114ef29dc5f44b2784f21b8a507d4d5141d29de5078a7729aa2a3258fc7dd162b5c5458a971b0c592c5621d8ddd067310ec1ee8338956b492423a4a0f94ea29dc55a473588361cd24f8c7530d56009c1578437141e04e44f8497d868209244be94c2950b2b3479443c188262a14b5443218782530c19095ae87bf0f7ca824a85804e2a12589c71706460924ad794c29623400ca454b0f86462c2610e9128960f08cc115802e93b7276c4f74b03841235aa57cc0d900ed2bb62a6965708fe48c2572c0e122312b8603180830b0e423256ec2fd04d23e22560c8231192422c23e85ff09521b9c35e8730947f1f943f082f505ee0c1c9ea49a98d864c8a135c26b147d10ce4d48dbf1b810f36209844108662a120d0c1a10a7655c41e648c19ac62304988461f8c2e187c7e7461b8c3618547e74aa7952a4ee49e24459817a02ec22c47d78f621f5a54ac5810a9a259a1ffc3ff251d290642088cf0c0a162c694939e932700e40388a5701b23ab2358ce3b1f9d15662ac94fc80d301a472385f91c85092e520824b132609a435885fd1a25264e69585fd1a21092e125827f04e6264a504c0c71411297e8dd97f494832b042fe8e291ba23452504c0bb06750b8e1718334864b2a545048a41064a297a54acaa7152a2d5a566c0cb21d52b2672e85f095831ac476c4aa7864e2a9a1e8c35720150de6014801d047d0a0e784858b1e2102ae0558055045a132c6ab40ab86961e741bc822d046a132c05540c5818a0a0c43542cf87a20b3a55fcbe11796534c8a68be484c3131425982611d11070e3cc842103851cd63cc81c2818b031439a4a1d943a2d4a559d2e92b621012174c7e505d2479250bc5ed09723d32265c7990f1e1ab450b409b8ea6007c11984cb013610dc82b4a178f7e3a4c50b802e84c305643e38f4b04c12ab63a986af04561b8a52ec78f286e3972516cfcf1365274685a84e31e991f1e3df8a2c88cb499c3ca40c5877e0e0c0624215874a096c39584eb0f320854a4284651d1106565d385d913f9031655e80c528de0efc0ca864305a50656062819528dd0f363a886ab086e14ec9b142cf94ea2bac1e68b68832b)))) (q (q (ReplayFast.packedGroup 6 0xbfc0e980031b4a01f44cb905a811f074c0018da500fa17dc00480cf00ba00ccb3d89811026206442088db10ca0c0c2158f81282e052474081a31c62100c8f3400381123c3406780e501ce34cc77b8eab08c2074c83d967b000614ba004c0891e1a04fc784858303ee36940048d331d56039c77b808f092e260457c8003167614be02e81d326a22cca24bc1f71b4a3aac0738ef7011e033c40c88650fde14bc782413f892e3c1c0048d3303ee369475580891e1a039c77b808f09e63c4c95f876d21da206c449813e892f002469981f71b4a3aac0448f0d01ce3bdc04780c31326206440e886511de2a547858b6701664f3c2308b3a83ef07dc75542e78b023c2a0fbc0091a6600cc04780891e1a260440a8819103a208443288ef1f023a040fb8f07092e152c2a782e6892f022478680cf0176496c04585a31be616045a141f7801234cc0198981103a23bc40a882101123c3404780bb0aa645ac54a925b169502c65a98df28013023c0448f0d019e02ec0728da51d56002478385530162068c0d581a71be63a045a9888b01db3c2c327858115ea4f12058c0e51b4a022478680091e0e154c75580cf22d62094414886511de168c05996668013002427a8f08801303946d2807d1d5603ac77b80b11e1e023c0448f0d019e03b478380090a96153c785848b2d1e2aa43278e81034e073c0fb909d030637cc07c849683ef160c031885710a6213447780b710be39cc18f81f68013022478685831d5603946d280b11e1e023c87a88e911ce422c46e882124b637cc145800909ae13762fe849782ba38c2145c0e51b4a3aac92d8df3019e02ec045828b0346069c32782a391163a02076ceab01ca36940448f0d0aa643d4474908b1192588cb0b8e3102ba37ca058c08f01623c240768da5092e1374783806301123c342c1855316763aac0758ef700fa4d4440f82a289bb142c24bc0ed1b4a02c47848d33092e02247868583019e45cc8ca44978a9603b46d280891e1a023c2a78f0b09ba325c9a994148873369469980891e1a160c0678b0510c623a40918f070b463e042a5854f08033a04173d6911e150a2e06780bb24b6022c4d18b4a8247160c2a985a281db02c404780e501ce34cc77b80c31e0e048c87680ec8247023c05880e51d56030c78380e71dee206c44981230a124afc09fc9631675048e04780b101863c1c0738ef701123c343b680ed8a123c4a061ceab01ca34cc0448f0d1e12160c03180cf017e02f401c898300e21b9c409881711861fbc3b38f050e66074c77490d31de21d1c78540b1811e022478684f10c1e3c1c27e8f130162369407280e71a664afc77b91fb0eda206c06189171e16597c37387270eb21f12058cc97017e023c27e84f10c1e3aac05887e92aa502c678380891e1a154c0428f13011e02ec64b91c30e0a02c42ba877f26561d643f7864f0cc61f141da8e8116ee59e458082e7027e38c2058c6610efd023e78880b11e1203b46d28eab00fa018c0448f0d0b0a033c0ea808f0e22006c84688e5160a168c699855301d63c1c77b876d0a1a3c4a047c0891e1a16140918d3301d63bdc17f82fb1e0a3bc414588e911ce422c46e8821011e3c2c242854f2c42238429586051d02193c71884012085023e0448f0d019e02f43a3849701aa3b0c103921f08720b042008b6d011d125e2a585531a9a122c783428b81123c340678c970b465e542a5854f1e26125c785412383aa02247868585019e02fc58288e91226168c2a5854f0aa63c2c7838b6f26d503b60588f091e2221cc78584851d56039c77b80e51a66018c0448f0d1e22161406781231e0e03b42a580930ade168c82c88e705fe0bec46e8f051de257b48e68e808247161401c8a950a9a4dcc47488e720b20a2c13f88c911ba0bec25484bf21a503b6785848501063aac0ea80e71dee018c0448f0d0b0a033c0768ef105f624fc388908b0eda135c78985f90a123c3a076c0531e163aac0738ef701ca022478680bd01da0a9416d82072666487c9e686d922f612cc09142a59a6609acbcf8ec281db075403180891e1a1614067881310322074152886511de03b42d348739d5607540738ef700c602247868585019e21cc409881d102e233c477893f169a168c778847b0a963532439ceab03aa039c77b806301123c342c280cf192e21cc2d197950a963c4c24b8ef1127e2d5c8458b4c892f353424b93da96af3aac0728ffb1a652d360448f0d01ce3bdc2c280cf0b46152c9a98eab03aa039469980bf0176325c26b89410bee18143738e3127b63bc487789150d0e193ca9f85410f2a00ac3dc815a90e73aac0728d3301123c340678b6901ce3bdc05f8c9705fe0bec7828ef10e8e21cc2a187eb26c121ce0738ef705f63bc40728d33011221cc78640b181123c347888585169a2d5c78584910162369407280e71a663bdc17d8b671de223a46a6881710e702542b18fcb1e0e09ac13340b19e222d345ab8f0b01123c342c280b1104620a440b88ef16ce3bdc075887281633c445a68b571e1612440588d3301d63bdc75582fb1de235343a3854b1fce035492d86751d8637ccb5e8207258902c65ab8f0b016202247868585019e4654409881d121e23bc2d1854b0c562dbe327868696db069c7404b5781123c342c28b5711d2239c40b88c911ba20845b68ef701ce03ac4398da496db) (q (ReplayFast.packedGroup 6 0x369469991951032240c78785cd0f8618e2109c86503e907de01c8a570a9a11fc780881483c30004061c58d0b5d022604480010b2616ba044c64901863c2425d8f071ad213ec699878b0b721e4c0448eaa83bb11fc25340c38c923c3c2a585cd09763c1c6b491f908fa16e44bc8f110b561a6c0e681ed03ce07ac1d98e811c6203e42fe81451086212c4638905094a0f8c31a40b1a03a3a02049d717232902262d5854b0b9a325c01c8981102a231c6fe84a71e1211fcaa98f0b0eb251f2040c0d72e72022a004c5531a79001e2a785a28003024c6d280e51a6601740738ef700023c4475581d501123c3400385850012033c05d80811de202c416082db04d62be4501881310322074782886511de0ffc0fc89651d020c7c86f408180ba07542c2808105f643bc49f871110ca205c0fc832715f102c60498da501ca34cc02e80e71dee00047888eab03aa0224786858500121e443c68793019e02f464b8213056e2d3c1fe8e811e0a01fc391409380023c4475581d501123c342c280cf0162168c475886503ea024c6f98eab000e02ec0d181a7054502c60448f0d0aa602c4783409381123c340008f111d561614067803b0356024c78380b123c6022a058c00701123c3405f854b0a9e4dac7854017a166473a003c64f002e001c74080b11b4a069c75540b1800200243c9864f000e19ac33a87e50fc24f2c3388e81002e068c75581a51be603fc02796e12e8e0db41a68e97069e14fc4a44007802e068c0448f0d00023c442c280090176042481381991e0a100c0f08ef1000e369407280e71a663bdc75590ef08c221949e740078012005c0d190271e0a042405d819908063bc40008f1103c202247868585019e001c77b80eb1a6601745828ee8800f002400b81a3204e3c140008f1103c2033c75580072fa9005e00b8eaa8127154c8f1916a802f000478881d5019e07d4003c0011e2207540448f0d0b0a3ef2001c90f0d0d000600480891e1a000c75581f700023c1c00b8d33132600e44098815109a20840ee8e81000e45ac4d680931b49001e001877f0162369475581dd1d0206946f9804f001203fc0008f07002e030c0448d331326204c46180071e1a193c9e28f0b09223a5c95d974683bb00047838089002e34cc4c988131186001c0048f0d017604240cd941103b902c60008f070112005c69989931026230c0038eab00123c3405d81a701623a047858109033600f632793c4802f001c0008eab001202ec0728da5002e069c0d58e811be604248ed819b009204ec0b591f8800f0004783800900063aac0fb80891e1a033c0d18007007904fe27f8f08807b00f474081a300023c1c00480031d5607dc0448f0d1a66264c01c91a5102626b46d2884d0127039c77b84610efe3c1432783a9030603e4718403d83460004783800900063aac0fb87910f1a1e4c0448f0d019e02f464b803d1a6601744c991a5102e369407380c30122024c77b8b4f26ba3bc47858581127d00f60d1801780023c1c00480031d5607dc0448f0d019e001e07580e51dee36948b5882510ca1fbc5a04001802e34cc0728da501d63bdc00480031d5607dc0448f0d019e02ec01e81a3034e02c47408f0b027e56b42c0841107da100c0008007178e3bc201ec0171a6603946d2800900063aac0fb80891e1a599c43388ef051600f4244848b1e123c2c2a790f4851702247868eab0012000c0fb966710c2208400b8d3301ca36940758ef7019e4774045828b0a9e122c78541f783a6074478283a91c6100f60728da500121e343c98c97007a00ec7618df301fe41a200bc06d0746005c0bc40b1835602c2047c8fb1d01005e75583a31c620744036805d0012022478680cf09e23c242c1843901ce014c77b808f102e24fc778821303ee020c03f8f0b1d02042400b41f787f62cea047c06d0012022478680cf00e20a940fb803504121b6404743fb80da3aac2788f090872039c77b80891e1a160c02e9351102614240fb43a380da017475580030012022478680cf01760ea4082815b1e0a0d541d18df302f600d427880711e12204c2c1843901ce005c77b8f0b01064d421d1c009000602ec082815b06960d541d48f051d560224786805726be3a4c78580830b020e8c0d184b12e890e8e0e980891e1a45c4b33852f10c63bdc58280e71b490a2e00480bd05820b241628ec31de2082402c8e8f056d077632783fa827f00243c8878d0f2602f464b82c1058a10aa001c00901123c342fb80031e0e0a2c6998a571026206440e88cf1082219447790d11e121874718813f203a3c1474081dd02120e8c75543fba78a3c2a1d1d417152a068ca088f0a8517000c78385f70012033c05d80eb01ca0a2c77b8da51d563c24307861d1e1e38c40e88b351be601241d18823104a41fc4808865203a18cc68f8e810b9a068c8ed9424874700243c680891e1a325c8b591cf0346069c16082c51d023bc41fd93c88517000c78380e51b4a00fc0448f0d0aa617dc86888d111ba208414540038bee022478680030166160c2c08f091e1613cc30e8e3109ea0e8c755442b969e3bc21d1cd3303ee204c40c884110ca253c80e941701e60e8c74041f79a66465457c8da501ce4afa001c7ef000504fe2fb8009203a4a5c740400380063aaa047c23d06da37ca001cf05011e34cc0758477011e34cc0758ef708c2) (ReplayFast.packedGroup 6 0x6cc0de82eb1d02073cb33886310c2219c4328817109e23bc4c080050306193c49b8fdf1e12147c83e90f50db217dc2a5866d026e1ac409482bd21e104b60768f0702463c3c7868585025a068c0c08e3102ba34cc06e8eab03aa58748b8822710c6219c2fc881711de3c248ca918f0b4613cc6d28ec30a960af495f422783aa58748b8886310ce219448088ef20fa18dc4b28f090e422d420c0c12d03463c340918f0f01da3c1c0ef85fb044e34cc0c08841028a3aac0028960844f04b40d18f0d01da3c1c27a8f09069e3aaa096c12d1d5506062fd8181044e2d44784422781ba161440988e511fa01dc2d387210c6d060606e81df1fb2290489d412d9e1a048c0768f07025a3c3c71885fb0d0205e427a850d1e1218947898a4114b623f431b88e50e422592096c1d51e1a03842c280ed1e0e00040ae8d3300ba03e44b285a30a9648446d2807d00664654b3d881308b6006c17c831f06763bda07cc1d501c223a44758b69102e21948ca8077231e4f3c6d2831d1d86423c77b40ed82463c3c78680ed1e22161475580f91c6205746998a5721e620740d188ef069a259a07cc5850bf64c5c0708915123223ac43385a3065a347a076ceab093a048c7868c9701da38c40f5815d1a6614642908a571fbe187440988190c9e230c8bf8865154e00f47858e810922597c3308f810dea36940278e9281db3c3407080f9069a04b474080fd03ce5044076819a825b3c341138d3302463c3c09685f7203a0e8c4258f09120a14042758637249a3c4a096c12d1e1a048c7878f811b4a05f40708ef901f20d341138d33027a022417288e921ea168c78485810a023c2c7898fc92cbe483c1d9818126522c62172c00101f204b478681231e1e3e046d2817d01c23be41138d33211641fcb1191351e12140473381819e26000443a849d1e0a109c2308ef7211e441c1728ec32d7e10243608b36825b3c3407c834d044e34cc09e81231e1e03840448001192e218c4308867211641fc41088ef2c46168c2d48f090b0214047858f1309221db47338ef70766095c0f38a0924923a04160901d239e17dc6d291c72fea423c096974681f3074478681231e1e02240d1966710c62184845907f109e2084b11916b1e1236942cd81b31d0203e480e913503025a647df85f70c9e1a6c0f68f0525da109c4c54227827a048c036817882473c34317864302d605847558d331c62048c78484f109fa3c1c7898a571026230c1a48f11007a089c740434994ae2074477881910ca03842c28d1f12ce0cb60d1834c807b166c19581e71e1600f434d422794ae20544638813108200e478481d100ba03840008c9700fe03e480e91350f56089c00d88db1e2216047858e67238e12447828389065a1ffc0fe802f00aa049c761834d277d0cb624084830c11089e52b881d11de206443281d1016a2b92091ceab02c238c40e8816b1a66017478680e10c86160c69086051e22048c284832d1d0201fc1fd8863211a0d2477b82271f0236921a4c00105fe399c782422782d634cc02e8eab02c238c40e88f0d01c2190c69086051e22048c284832d1d0201fc2c183fb211a0be407c8f13093a180430384d10c5e02240008c9707fe2be440988cf108244d48a08ec3006e0d24785856309165cccb478661044e17a21a4c4852cfa25d43748349129a294a1ffc26f05d601aa1fdcd330002205c8ca80771b4a4afc13782eb061a01aa196cd330656079c785832d102e465403b8da5257e09bc0d9908e865b000457082f90b3e0332091c1611c623aac786816b1a6634843028f110b061344070864300023c1c28d803914ae11f44c1870d1026205440e884111de048c6d283fb1d0206cc196832b2076435443a43fb9a421804303805d00fe03e489a87ff06921a9c87f43a3959643421a7c0e11482217c68f434d8002152c2a988751b490c9e1b693d6856f4ae44c042a3890a2b8429682f90e661fbcb54428b8b0643d4474908b102e3fec26b426b8ad2155c6d280931e15077642396208113192478780891e1a09ac0ee828b1e0e0adc784851909ba0a8a15bc5011a66295c40e88ef152a3c2c37c965e854719241458f0704d63c3c0448f0d0b9a0adc78485011a66295c1518818856f0a2c78386491e1e022478685cd2e3d0a2e13586491e1e022478685cd000212ec2f284b10a1a13cc6998f09051636944da88748517465440c881d10ca23bc15b85f91e223aac7c090f51d02153c5548f0a83bb16e44da80890c9209ac0ee8f09230a17dc7878f0d0b9a000443a8da505163c1c2868d33056f41f4151c9030c650a2e868803f0aa615c20eed1851e1a1734000850109e634cc78391f91da600e452b862b10ea20547858db5118e0772135c6491e1e02242e680011e2604ac13591850fae21d46d282a3056e240c40c91951a6613d48fc93fb0fc2476414542b78bee18ca151c7d70b723c4c28b851f098205744228a7284d704ac78986491e1e022478685cd000209ac78485170a3e160c25d84c1242205746d28e3101ae17f4b3f8bb114b6240438e88e90b4d09ae32487d902563c4c044800104d612dc4c884c1210a21d431587c51b6a2dfa135c12b1e261924044826b0a4247e4539828b0cf20a8c152c7591fcd0a8e2ba90d510150a2e8f7862b1b6a2dfc5bc86d1150109ae0958f130c92000425d921109ea))) (q (ReplayFast.packedGroup 6 0x154c040431fa8ae5dec82142e58aba0c7c6d28823104a208403e80d320fe21947c08e8109f600146f982e503ce199432985f70c22583c71842e59e12018c0028df300023c4414181d503ba20b4adc82f91c62078c79c4007800a37cc0d280f71e1e0b948ac80071a650c7e0028df30a96157492d8da485d7073c0008f3905cf0c3418c8ef704aa3c12172c0051be6073cb338f0d01b223b47838fb90c9e23ea135c0050cad095606f9108845303d47b6422780e63bda107d0a92a5e45620eec5f90c0a059478741bd80025e5412a8ef6836b00146f981eb03ce38c47558e81034a347a0c0ca5721b22a520b5d65f0eb25e1a0b0c4fb1e1104de01c89808253158c7858581000213d42798d331e26037406188e911ca205c46d807705f20ffcabc4123992e43a208fc0d9227a07d207dc5071a65030e2a5856305ce168a046c0d1232a04dc40c8f1110ca34e203ac64f2b7d001e2838f06800b325c00380c31e0e001403a81a3011a152c2ae8da5007e02c4699816b09f605747878f091c6217f407d808b104641fc80e8e81036a156207dc007011a00142ae8da501a63aaa058d19501a24682046c00703c20012044c9f715cd01d60028007000201d42ae887480eb001c00280c31e0e369403a8d3302d6144c27d815d1e1e3c4c7848e310bfa3aac06980891d861b0423e8da5007e163400085af0a9612a446288c9119e208c26d808d0dce4f6c9f1408980ea34cc0008089000e13ec784816b1e1e057471885fd0a263c4c02480050b1a030c64b85af016203ec90787d917821c7438b8bbb28b62f8207dc7d9237102c6ab78d512e4615b453993e924663b4203acda5000e00142c680b100ea001c002858d011200042d7854b127a0b0408f8d668163001c002858d011201d49eb83730b1a000464b85590b5d01d66d29195102a20840008ec30b5e152c49e80d505824f8c77b924910550016002807502c23c3a03ac0c31e0e00140ae8d33007201d40918da5000200140ae8d3301863c1c785847f102620644618865016207ac0f18f111d563a04b0e88e10346152c43a40b1902a231c0918da501623c4c0008089000a0574061862f0a3a3c1c69980391e1611fc64b812910ea03ec2a591e11d8504a60588007000a0574061862f0a3a163c0918da5252215ac64b916481f7057407d903b2e8e423c114836d257e138c8dd91b90f66056a091c0b11e2600140ae80c30c5e14746998f071e1611fc00391a301a2154449e897705821af43608ec300aa4f347558ef1034e0b147408ef703c60c344a840b1800a057469980c31e0e3c2c23f800709f23c242c380b11b4a46542a88093102617dc2fc88c31e2214ac2c881eb275102c6785800709f23c242c380c31e0e0004002815d1a6600e402e80830162068c0d98eab1d0203644c090f3039e204c78888db0b2207ac076c2f9019902c60278f0b000e13e478485870c5e030c7838001011200140ae8d3301f604ec81d8eab271a03644c186e71f7e1cc2002cf0b01863c1c0038e31000a143c27c85131e1e3c2469985fd0072588446c881d00eb260475540059c623c2c03a80051e1d01d60618f07000e05ac27b8d331e12161c03a80932c42229c6d288d5257e09bc37e80b1211d01d600384f71e12161c0b58d3300be020c0618f070c0a3c4403a81a31d56028e2c8803900be000406c81d12d1a4334409884d11b61fbc17c8f05019a10a40f392ab1d0101d6003859109ee3c242c380c31e0e05ac699803908fe020c00080751026233c461967d0dce1fbc7828eab26a23bdc8f68733041e16ba002ce31000e18bc00285fd1e1213ec0bc40059c623c2c0618f07000e03b427d8f092c42234446a88210dfa40747408005034606cc7558da5007e034c8da4005800e13ec784962111aa1bf40618f071d560744ba9814506fe0014051854b0aa247bc6d240a3ac42235448188d1118e030c783847f0952028c31b40ed8c5e05e203acd3300ea465495f826f211e3692061c0070a06141c2778f0f1a663c240618e310bfa03b478580932c42369446a90770dfa02c60d980b081db34cc7848f0f1c6217f413581e08187001c00080ed0aae030a076c001000e3aac2778f090a0e34cc2818f0f1e16048c0f18129034606cc0768da51e2246540498591102617dc34d88c30c9e268c096c54b0b5d04a683b91e71b4a024c2fb846b2501048e7858089000e141475584ef1e12141c69985031e1e3a0409190771b4a024c0d385f70bf2276c788933b0c25048e00080071d563a040e784ef1e123c2c2c385071a6603642818f0f034603b4788859103d6033417c882f0bee184c34d84550cee562c33740ed8bf20774b0e400781da3c1c0918f0f1e1a3aac070800709ea14340ae8f091e2638c42fe858302ae074417c812910be239477c979508b64f5477b4129919e210426b80150289001e7868eab01c204b478880ed1e0e048c6998129030236948ca813702f220740f588ef16a63c2c2c080068303038400088750a96158c78580830b02168c474881700ee463c761908f1dee399c2978f04825334cc7868eab01c204b478880ed1e0e048c0d181371b4a06cc74081cf2cce219440c918f1d8604a40bc413781c200cc8ca881510322084432808b256a3e042a58400825303ec0d18d33025a3c440768f0702463c340448001192e) (q (ReplayFast.packedGroup 6 0x158c97080530142122c0468542800f006c03a800709ea3c1a003c047034601d42488595001a3a040088f1103b600146f980f7000e36947879159106e21340c1864f0a821574786891b1d55011e0038da50036011c0068e811e1e00146f980010142158c6ef8f070baa020431986390bee1f0404789da810300146f980f711fe412c047915880eb001c6d2801b008e00447888f0f000a37cc0008f090bf201d4050854b0aba158c7868f0721a25c2cb0b407580223c447878f090bf20a0c0028df3001a3a0407b80071b4a068c1078f070ac601d4488401b80223c440038da50a4600040408f0d0b1a15742d74011800a37cc0068e8101ee001c6d28f0f003615742b18f0d1e0e004469980dd1072023e0d28eaa8023006c0038da50ac63c1c2ae8f0d0a963c3c0028df300223c24b0b88c911d2045a008c01b000e36940028df31e1e158c78385d5008615742b3854b0022003474080f7011e3b0c0699159107e14044668f130d8212b2069c501000a37cc7618f0f1e0e17546ef8f130dca1f643608ba1165a1f140bf8ff51721023e00d80071b4a023c2b28122811f00146f980071b4a006c2b18f070aba3c346ef854b001a3a0407b800101a6023c04f40d3800a37cc78785d50086011c0288d331d86295c40a88c7209612b408d82232879006e0028df30b2e003474080071b4a006c01080470a8234cc32788fb1d55006e00d8f07000e369400080a1011f068c75580051be63c3c0068e8101ee456441d81cf12363c3406981eb04d502362108c972af9006e0038da50002325c970973322a64844210957c802300340038da51e1e00146f98001011a196c047801b0baa0042047c08d0cb600340038da5000a37cc000804300233c1c2b192e10022454a00dc3ed000a37cc006801b1d0102361f68597001a3a040038da51e1e00146f9936d1e0e010c2ea801b9d5603dc0d291f5225d00360038da500020034788866503ce006c0d19411033a00740158109013e3f3473383e4803702347868f0f000e36940068f110b2e19949b68f07000a37cc2ea8043003638c40928eaa8037003478880071b4a586cac480071b4a0034788961b1d5606e433290430b2e4db47838001011a3c3478780470036152c0478fcd1cce06b2047c0051be61754021847b0922129c78488c911d243d200dc00d1e2219942cb81e70002105c2a2400d811a3c340038da51e1e148c0028df30102035c75581d502ca03840fa886320fe589c71881e3020600347838563011e000406681bd0a85003607081d503ea218c41d885f0a4600146f9800122b2002c006808f01da006a06bc0071b4a148c0468f0d0102011c7878585000a37cc00081a323de152c2b18f070086175406b85a311d2422c83f88c9120242a4b1384a7095a18e47848e3108f612d42ca91e702663a4c22640d7811a3c340708eaa810334cc06e8080811b001c6d28523000215740468f1101ae068c8f78d330102036475540d781ae199c00080071b4a0234788855d031e062c8f790771d5634cc8798f06831f035c32f800524ae00040038da50aba16347878df31e72063c05093dd20ee526400e80211e0e0f5c0cc85430baa2774209874f22c1063e06b8001000e36940468f110aba16347878523031e3aac0ea81650a8606f469980d9010106f639982f9008e579401782c1055207f477882a123160b9a0b2c0051be611ec24584911e0e3c242ea85f91311035e00080071b4a0234788855d0b1a3c3c0028df326da18ac2a08f071e1211ec1fc408d8cca079c20b8394800f3c3c0028df30002021475581ab011a0024788858d000e3a0433281e71f723ce478385d501ae38c407a899d0a960cac3db914681af199418f9212800f3aac0468f11000a37cc0d580091e1e03dc0e7826b03d6034c41d9159000e3c1c4308fb9109e3712069c86305d50236291808d000a37cc78780d303aa06ac00481f50a0e218c783908b21520582046cd3301a202067878f0b000a37cc6998035010201c44098819119e240c047808d1e0e175485486331e1217dcb2f86f90a41023e2cc8f0a811b02047868d330b0a00146f9803500e2207447785a30a964dac3278d331e1e3c340028df3006a01c440988412c4e38c4045881d11de243c2c2808d1e1217e4341408d837a2d42045c0051be6078c0478eaa810334cc000858d0b5e00146f980350a9615746d280b100fb06ac7554015a2623c12004c07d001213d47868f0900120054787808d091600042868f13011617e42fe8f111c62165c0f580cd061a3bdc3b680811d55022e786808d0012022c2a5850d1e26001404280d70eda3bdcadf8257061a4f54348914f13bd035e7868f090b06005478780d70b4e23a448087c30c6d022e7868f0901ae00146f9803b011620a44778117a1ea3aaa046c0051be600ec7868f0b0a9e035c045882911de224200ac01500fb34cc7558f0d011a002200ac50b00133c34783916b104620ec8d28d33000a37cc01d833b1e1e00242e98015022e04fc8b588231192422c40f855300fa018c196847d21a217fc25487fb0f4e086c3878345212500560028df301ea0592004d16b104620ec06b803b0012005408c433ba2d6208c41d80d70baa456400a80088103160c0028df3007602042a78f0b0a96035c73988eb10ca07d47c081d51d022aa4788432d8b06) (ReplayFast.packedGroup 6 0x246d280071e1a03840ea80010a1614241fd8863003723a403f81f4802b068c908400b800e07540018f0b000a37cc0058f070086005400d851109ee34cc78480d900e2205c570401b9e1e000c785808300163c1c003858903aa005401e8d33000a37cc2ea847f09f625e47844015800e008c00a801b1a65011e0ee8006803713ec2888f090bf23c3a00ac0a905f200146f9800b1e0e010c003801b00e2204c02f8f09148238c400a8047044d017e0028df3000213dc2c78f0f2c4e38c4066804780063c2c0f196330115008e05480231a6600146f9800b1e0e010c0018f0b000e162403888131032233c48191831e1213dc94c8f0e8047000c785800b1e0e11fc00380051be613ec2888f0907f23c3a00ac00105fe005200dc6fd103202a40028df300163c1c02180708017002c00381d5000a37cc07d800d806a047a005c0051be6068c0d590771b49001e0018f0b0016161c2c08f091e1a001c2778f06800f3c4400380031e16002c2c08f0d1e1e00146f9800d1a6600d44c0881910ca2054463881310f602cc2bf80010baa11fc253854b0aa2149c2928da511f63a040f38f75019a01cc77882e71dee068c94194991d8500360018f0b0016161c784858100f9002e0068f0503a63c440018f0b010600146f98001001634cc01a80d91302020440c830310ca006a005c00d1e0a001c78880050002023400580230606011c7ba400b800e3c3c0018f0b000a37cc02f800b00c638c4784808f1e1a13d478385d50a9a01d2047c06302c102367888007000a038406f8f0d1dee01cc023c1eb02e9008e788859f001a3c140e980071e1e000c7858083000a37cc00088db10be008c0d28e8103ce033418697d51ded008e0e980031e16020c416882111b6217c0118da5211a232412a96671dee3c3428985071e26011c783402383a600146f981ab001247fc12a81f305823bdc22d80228103017481e898080ff068c061921080fb13ec786407580063c2c23f80051be6010c25388c51196230c41e852b0232193c0d181a528ae3a02023c0031e1611fc0028df30baa010c1d784a70d82152c15e8ec2807b017406c903d026d003678880011ccd001e0038f10801300146f981ab0011001e0038f0900063c2c0028df3007a00342fb86112c420204718403d80063c2c0038f090b0e018c00085030a16142478680e107f6218c7338f0503a63ba4778801b836a3dd2006c0031e16001c784858700c6020c0028df300023c1c00685910a2234cc06c90cd10262d1c46d82f9019a079c0f58e811c620694051400d9e0e000c78580071e12161c78680e10a9a003428a8d3314ae260c40988170dce230c9e2864f0fd2167c54782a2801b3c1c0018f0b1e1a15340708f091e26003474081e70036169447388dd278a193ca7c401b80021db485e8ef6801b000c7858f0d0a9a03840028df3008612142c380630106000407b81a50012369400d9121001a3bdc761830d1cce5f5c3608f05118a237c83387fb0e663bc40fe82d50571006e0d281cf01c2084c475400d80063c2c00091211dee0c341708336800f000c7858083000a37cc278860f1e0e010c23f84f71e1a03842c0854d09fe13f46998f1314ae25dc409881d0d82213446188ef1d8614b401e965722421ccc740871d1dee3b0407b81cf225e58bc4ba829d1de1000e0018da51d5600146f981ab001200347838043000e07842a582e5016234ca001ceab00ea3c440ea80030aba3c3403a80470346000c2ae8f0d1d5601d4788858500363c24070854b000e168c27f80f91a6501d600d8f091d56001c0028df30c1e01d427f965f1d0234cc47d864f0549011e75580e1008e07d203ac60f02d5006e75580030aba3c340028df300fa3a0403f81cf034a0234047801b00ea000417c80cd03da3c1418182ff1dee1d1c16a8b850571023e0028df31d5601f474081a5039e01fc00d8075000615747868565001a00044d381c5082a023417c80cd03da3c1418187471f5502362c1806301c2457203ec0030ace159464b959d00ea000400d81e7019a1994a0891b3003a027c22881928037000c2ae8f0d001a3c1c2c18eab01c2152c788804703aa07d42d181a311d203e4845801b1a6501d6001855d1e1a160c75580e10a9600146f985970a663c4402381d503ea168c0d181a511ca3a0452094571c61000e755800d1e0e00146f9800103c23c340708075019215fc2cb8f11008e07540fa81a3034a47bc0508e811a66007452b819b1026193c001407583c23c34755800d1e0e001c0028df300ea01f42fb860f0c223c247188583230602067eb960e80fb01d47558007000a37cc03e8f090c564d7432784ff1d0223ec699407d80fa34ccaf291ef03460784786858300c601d475580e1000a37cc1958e8108de03dc33b869b0a8a07b478290670e8e3bc203ec1e11e1a160c0068f0708fa018c03a86811d5603840028df30086148c52b89831026233c42690d10f4e0cac740807f01ee073c0d2895f030644bc3fd8f950b6e0d0c353900e80eb3aac0f08f0d01c23c440ea804703ea07e40d191ef1a6603e451a4047801a3c1c0038863102e295c699813f001a3c1c431881714ae34cc8458f110037077486840118b064e7c302979b109500360028df3001a3694008807d001100462818006801b014c0008563014216649b686770002))))) (q (q (q (ReplayFast.packedGroup 6 0x12bc6928bb717962dfc14c8181a50a4c0a0b8c1e702d73adc9cb408d811a27c20b2c297213d058659e816502c22cdc3f99549167d05860b0816b167d05860b883c7167e1ecc8c88161164905d64ff81c482e302648bc416b9a9e05968c88b2482c3193492f413f81a24a8c206413390d60faa094c30d282504961b38d5f018a2bda091c96f14d5047e20c957c8237513c5ed411990d62b9a08bc2b301310436530927312e10426b31903905dd040e3548d8b01f2292a07dc37127ad03e6ae486de81ef2b74561407d877e031403e40ed8d5a1b8a06fd035217e4faa06bc17f06d1034e21f897e8187273c4fd89f513a65bac4e540b994ee3202059c7e70f0e1012055cbf717fe5cec60940a98cf65cb2051c2190bb1027e48488b107e5023e8b380ac811b1aac0c2822b0466531429f802e81171274a1f4083834202e2040c1f10f361edc4ea9581132a0d74220892e80ff51dc04f9479015d01f67df886b037501d62388be480c7017c13e8b9a80bf353ca3940478c2e59e2021ced90bfa38a201ec80713e900ae68d8e7904e639ea012c2650f6a4da2006c3bf2a0a545a004c155001a00141d2800901561f1c3df898f0772492c1aa823700aa05c2006c799001a1aa40048205261a0014ac1945b09d624c474493230a361f8c2c990b8801b0eac004c931183202b45378799001a1eec53384990d520e9418b84b30046170400683a522ea12643cc86a91262306405687bb062e299c259802327ce00247fc87e30fc22a7c002886b0ec600ac01280ef2c0d00962e296070a0649746d885c50bee04ec01282771561009659883df1a0e00946cf832327a20a1c15b92c680571eec7ac8de528dd008e7999368801b4f9c002800d1a8e596c86583170ece167ca32400da7ce0024a838f28801324c460c80ad27ce001493181f1270e5b6c3a9849d098a3a2434e87890d520c240048085001a0bbc74c8fd1003609bc542830d0ab5006e53d8a4f20f21552006c2d51a8e29ba004c75324c607c4b6d86a9061202b43c493e700560bd49b78307001229f43fb8da7149900266d38a84800b001460c93e70012003427a850b00f6058c0b493f91aa21b7cb6d87e10fc657940e58d510f321edc4e493d91eb218a474490750f263eac18b8216801b0014498800d14ce1b8435786ad0f121e443c7800927ce190c03c807b02c605a431389bf00061774a1180cd08aa2daa006c0050dca299c3f186e10f121e3c00493e700f6058c4df8eb51e5211d2004c9310012001400d86e50fc61b843c883752a2e1e243c7807900f61b1c0a7800c803700240028931098a12cc00d87e30ea601ec9bc95170fc62844505401b8a16131427a800500461b7a004c0050c8601e400486e50dbe13d4011400980f2190c0028c19015a4f9c49887e30ea6579401e83a517c2006c37086c70f1e1e443c486ad029e26fc1ba963f0a8613ec6da8ab300123b9a00dc931007a0e943a987e300f213d42598a7910d601eca2e801a807b001460c87532bca1f8c03d80790c8602b49f389310f32502c01e850709ea12cc02187bb042a0c5c6ed936906ea17042a3805f071a011a02fd2c920a9010e0028079007a13d403d80432cb6519412c8f58808f084476a8f411b5e3d0c2a78ab280870984131403d8dc2299c35784cb04c500ae0f88a36804735440a78f30802b070433f400b95ce29bc1e18b18800b005449884b3000a397c03d84bd160e4b847448207041213d43218065074a008c0158e6725920c64312946513820cdc0b1815d0ebe4f646ba85d11f0e00f45f0800b15622b9c5378b1907864c9201eca151b124c7a015c023002a01ec25e84b3000a2c1c9708e89040e082472f86d3098213d424e864300ca0e944988799206200ac1df816902c600f49ec947b2dae1e8c2e885b12a1a4494a398a71263d00f631286810f324f64a3d87a3007900ae0118005002a3a24104820700ca130449884bd0da613d432183a50f3200ac3db93d928f61e8c3f88681007b2afc5bf402b8412081c81880650f321edc9ec947b0f461fc43e2861f07024492011c065002a12cc0028b071d12082472f84f5074a24c400d92070fde519200dc3352a2e0f241f58be1042200047a286eb1e7d005603d8643000a01941d2804b12621e648428f311176492c36e87e310d61edc11b8fcf0412005479487670b5e031c28b8a3920360c6430d8619077a25b200ac59d0b26145a005c9ab13fa1c5c4e540058f32001428584f50da62722002c005126251ba002c07b029e00a400285c50096002c90b966b03e21e24006c9bf1ee5002e01580291d2e14c49204009949e1c5c5c440058c861714015802900ca012c00284e700121efc0ac8e93173e0ef40f6807b220900260a7800509ce171449887b70c4e1a6443583eb242e106475b807b1471001e5d3871714b100160a787b72c7d000e0f3810d005d0006755800700163c3407080031e1616240028df300363c240008f07008611fc2a681810b4634cc47484ff1192584c787400180363c2400580091b4a001c78681d500063c2c04180051be6000427a8d3300ba003409480148037002c0048da5000e3c3407081d500063c2c0008485007a3c1c0118f0f0bf2372c46a908b10ca006a01ec0031e161214003800b1e1a03842c4854d0302168c69988e9008e422c6e540238016) (q (ReplayFast.packedGroup 6 0x579c19c420b803607c41a484748393006c3a7879b1fb503063a7823d04160216156836c803716e46d99019230a07c43cd8085057e0bb400d87e106223a6200dc1f10b72006c060863b06165b0c9878475065e0722185c01b06160302188c7b725bd0c2e0f8847285db4bac0c7c7e1031e3a6215fc63b2032006c25884c10b7236cc0f8879b1d1a3ae47478f3528ae0aac987922d005d03063db85b92032461406080851b6607c43cd92df1d321f84322946e83c740bca3740c18962177c04284b10bd603041b8418f8fc24dbc15f80bd1c3d03060a781f10b7236cc74a863b02b24c04a114085896213042dc8db30c761e6c3db8fcf005e053c98786bb109208f200dc4c10b7236cc3cd829d0f6e3d6c80c91850c763e3c3db84b1098212742dc8db302b207c43cd83d703c6139c27584f309ea3bec0c782ed017a11641988b8b004a02146a3801b018229ea176d2111b0a0c2c18882ec831f1edc229818f03360d2a0f1d019230a18ec7c787b7096216e46d98629029e515c0f1834b805e3a3cb7141e38f6e16e431d86230d2e18a49648db3203246140ac81f10f36091c74c87e12d86078c22c92a92215078e75b8a0a82b342d40aa81e3064e0d2c0ac87bf0b721e6c42284e3083d078e41881e310060dce1ee946e83c7461431f901902aa0d2c3df81f10b721e6c92385ed025e1f8474c81e325be3d321b8d2f7098600ba1b4c949003e26ca1aac36103f10d2e1a5835513a2425a1a5d01906d20d5c1aa8353069605643df81f10b721e6c31f93c325ee17b44e187e112910da6261835506ae4024017415982b20d541ab837106d200bc24890b486d30da40f8879b06e617acabe437386e205641aa83570f2254dc0174371825e0da61b484c325ed0db6ade874886d305641aa8357005e402497b434f86c206b21a2c1f10f3655f20acc3450f7e16e43cd92f702b2130c70a434986620c221a2cf5126950ce627a850b2c7d05660ac87bf0c8658fc2e28de7005257141ab87ef240d0cb635695d0864f1ee419c832d086e299c19384472d520c5c1ee958e865b0cb41a287910d5e1aa4acb9206868b0d140258055064e0f74af94345aa760d14016834928dd0d3604880e50cfe18ec28c4349853a496411b43458f32560c749802f040a481a19dc4d502690ce619384c509663a4c91d832d888e0c9ea9d946e863f0164025851886131d7c3db8de50ec23d62181cc3d0fcd0be61028fb485d71b3488d42e7acc64fd417742e58f2e1eb452f42e18b3646bc396895285bb073c0b042b79e2e372478e42b380c25a0213ecf9727de3e8c2554261a492034a04bc7530b8617145838097005d063e014801d200e3cba0bac2f70096411a0a1c24907860002095c3231bb101fea9e812b07c60ac4901862f02ea016c0a1931e80b719e4455805b098e1d4409791f900fd05d609590f704fa18bc1308219125206b43f9875304562f8cb08908317be2f2435192d282871fcc557892921ee06b4095827d0c5e098410c94a3112e404c3f9834107921f044c8820917c62f242db8fd30a52523c0b0412b8c5e1f0409588a924ca1e4ca3783dd0f4904ae3e08a29125206b40628175021e04ac1eb821906ce225c809818f028643da0c7c7c1125206b40628175021e04ac10487f30c5e20340b089ed031e2f220a1c3d70fea1e6c3e082b7056610d40a142b78f3616ec84187b91f9d0ace159948b0c5a1a049818b5882eb18bc3e08175056e51ba0bac17502c20b7449481ad06861fcc31792570f822ed44f68be317922abc1218fd304110b7692c83c882eb18bc3e08e6902ea51ba15cc5bf0b7a2c1c13041758cf60f7420d8174856f49e421d82b7026a1de416a963a856f495c19c42b388265374a5a948b03ce28f2152d0a302c10a8e3a287668543343c1bd827f04e637aa14ec86b07ce4c7214dc76b14d90a5e3fb8bde85131fdc52342838c9a3efc1f494fa84fb09f43d6827684fb53ec324925f04ef449458c426f8682525a135c69f13ce0884389931484c31a24056425988323bb212bc3411c3109565638a7c844f09fc43f40b1806602c210dc1d304a90036435800c842b0f0c589421398922162107c9a922e908263598b7e8287050c5bf40ff81fe0c9a088c6b520dd0106020811083f35434578404783d6011a0fac7e3161507ce7bb91b283c7170c70341e184e6223a0eec2b30731076e3ab8a66839f044c2da817f152e48d437b41bd87ba3dba0ddd4e1163106e6a968eb4836b353ca2041ada88206b4a86931d15cd06b6a8683e915cd068625993228327105470d84070322385c16e8408831f14a40bf90a3113a225c49a901307ee3e920c2c10f02262a8a0c1c2230d420a6c486909e82372ac458c811907862c4c5f080b302362cfa0c0d7251ca905c61e18b0882370c8c5848759145102cea3781190f6a103c22090fd0ec61d645148be7030627bc08d8ab1201a10d458c8a6f043a530c531889d010e248c4438b7f289e54745ed82990f321d447bb865d0165046ea3790fd0ec605c43da946f21fa11043b18759030627bc514950526f634949be93f10f0e2c6408d8f1f20a9046e14c8be70d020efca37844102321a6434a897f176e2f2c16b82d1234e16dc537818116fe19e4a39965914e2227424e89230dc6046a0c1ca2928de110434081351e6e0a240c486990d2a) (ReplayFast.packedGroup 6 0xd263b18eb68257087409541e583ca079ca1342a7854e2f22163c95720460652162c441069224ba153c2a70fe62f2a15dc799053a1cacb088102856f41149a083dd05a60e0c720869a854f0a740da87f71a9e290c32693ff1f7e35f45ad83e116ba088434f8d8115f5092612482c70592329a124cc7d058a31fa114c0191879077e18987472dc906662258331082d065e6b1892b123e14f4351871704921eb43db879f0682513c87f8baf255e157c6c78374831f1eb43da87890e62032c93541858f6e066c15d8006824b1fcc091c7b50f5a2f8438b82490fd21e346ae82a70f721edc9bd928107ca106407b80070f6a1d9c064857f0b3a222c23a87ad0f6a3b0409183750e61048e7928e351e3637d40ef8228821b147c39886d90a3103de3dc87b52cb501e63da87ad17c21ee414e807881972014398407987d6596c0a140258f5a2f9a00ec9d31396273410a89fc800f1e0409280a302460434003811f125e19cc14e87ad2a221eb41a58b9d13de1eb414e81131f864bbc0f84007824a028c3c0820b0f5a29bc10487ad053a54443c487b50f5a0494051812307121f841c685930b3a1664239802502de11d40b687810416001c28d87310dc60af4685818513dd001e14e834b0f121ed43dc87ad024a028c091810d071219cc1c685930b3a1e2c34985990ce211cc012816f000e11d418d878101922f841058509003a065c92583f4803b12740cc8029003a063c10c80f7113a227c43c88f7052251cc1248ff11619001e5f0870d14e6001c28d924b093a0ada012c7b90f160e3434985990ce24a043c080cb004a16742c983890ce61f840928123021a1ed43d680a317c2082c14e8789069611d41ca91ef00f212742868b7f018229cc003924b056f065c11d8a27139610f49594079a3de01b418d87ad0f6a1e243c5834b053a126c28b80790e1a1cc479a86e304320adc5278ad302ca2ca215bc7ad0f721ed40dd82b6872b05cca1280570a310e3609287b507190e4618980cc871304943da878b07120e3623a832f0ecd0e263498c2682471e043c580670cee2ef4197957d1d6e1a4c091410d824a028c08687b50f5a2f841c6862f0f02082c3dc878906960e448dc8e0f13b651cc0898b191f8623041a085b3145248a4538811f0e9e2f6c24e945507110e463c0878d0ce65b24abe880d08ea0b5c6ae410d8f6a1eb45f0838d0c5e1ee414e8a271586022433991f9028212740868aea871b1eb43da8a73028219cc8dc87171c1d0e261a5867323720924a56889d10f20a4418d8474814704941a580a2832b06b4aa6834e81471ee404c87ad0f020a743f991250562543487b83410282124c1c481150ce6013498f80a328e504963dc87b50f020d2c0928099032a29b41588493009a08641c4922f053a1eb40fc87b91ea6255c81194a322490e267cd89f900fd06563f981258f5a049453787b50f5a2f843dc8781053a0e240fc8b2117822ae41a0821d2986227449192f317de1d2c4c893951c1e06521c4c7ad0f72046a092c7b50f5a2f843dc829d0f3e0d2c537811b03f22c845e08ab917e60924a61897d0d46227444b892d295e180437840f7a95a03dc09243819526289a1bdc80501590dd63c481410ea61b8c26088050cfd0dc614e8abc86970efc98e834a86d3031457b8ac5078628ea1a6c0c515a6293c1e18b0086970a7411ac23506960f2c1e181188697031412a87f3001508d606291250469093e062824f06960e4438c8a228697095451987151461093e11a83c50da908d6062800a839353cc7bd840f1b5506760ce819b003a0722116c1310982093c11682350c922b22127c4cd049d0d26220841b079a0abca0280910812079c20b434595a6273c0438a8c86732b8c56989cf15be2b146d48a8c83df105c3f581ee8623023445942bf936e1fcc15f430f853a06b215fc2bf13361fdc4db430b855e10242298416857f353c4dd41178792026408b82be85db18bc169c3dd05a50afe728931e822f1f04a3786bd05820a740fd81ad0fe6068c25a80c5057e045c3ac81611be22f7a15fc7f3034612d4536829d035a1af416081fb018a1b4469d8957057e2f8c03f86a1140e17dc42a8161003218b215fc6d1018a1f2c3bb877326290ab62218444854b0194000420b8cea26f20f8c2a50359060614e818083c72f7c1248b1682d753a434c869702d5072675c8af30811056686382f681833e346e7854f1f21020604c82b0803718ec8c285b90f36406400d93fb25ee4aecb238121010203040ac81c907e22ab46bc87e103c61edc4e141e383e21edc1b441c98fc207c4271832d0efa0bdc2b5834d145d05660ac84eb09ce0204794415982b246142c992d882b316e431d801b25ee14640ae8fe0818354c431595350a3205749fc408180364aec8c28081010b00b4042408180364bdc2dc964701823d4480c80808183078c00d92f702424fec3f085b92c8e36cc80c863b230a05640f8816902be4c3c7a880c1086e2e8c74c82ad07e20d7495086b70e61030600d92f7024216e4b2381590f360fac3d8953b1385006e2dc8db3230a0564258801b0182072433985eb010a082c31d8173285a14347c281328417053c01740858e9e1ae404241c9868a006a060c1c904160c3c00d84b1098216e46d990190c76461433985eb0e9e07c40608e99055a1884017814f02e6))) (q (ReplayFast.packedGroup 6 0x4f9c07f80f90272529475f8dcf1ace38340d5931e81f31aac07c93e7053a42fa07fc1bd27ce0d4c4c88799058210641059263011a0b8c16882db055211d435580f902961e6422e844b01fe3a6cad692e681ff1aac07c814b27ce1e6422e92e71b9e1e3407f8d6d1c1a01ec0d4956885c706f43cc875927ce0d4c1d58f23041611741bb8199075d06f617192630f32082c0568339037a0d4c22e87c1053a0ddcb588f23075e11b411a8f6e875f1064160845b1eaa0bcc8f892ad23de02fc6a981e10dce38da1bbc41901461fc4349869515110ce6168939728890b8e1a9879905c6103c220934d201a1974a02945f20010b8e1718c1901590b8e0de833904320a740de83bf05c50d4e14e87510e9602b43e2807f04321b5c0de8353077e3d4c4ab902306ee06521c1c7c501830a743ba80c086ef0a743a98751015a485c3a587c500fe1b5c0de87e30fc226443cc8f2120a204d405196a702b6359c0b943538e961f1403f8751015a1b5c0de8339a8fe3dba0dec0c503790c8e50a82ed853a0b8e1638f5285b31e9c48e42bf84ea46e2149c11325fd086e1a58d09052506461a0922882ef0d2c4a541119b261fc205bc1d305fe086c43280b68217015414e94de8183543480b83c6804740d490b85ca801329a4354828f12ae408c062800906f6086484f83c680130024b0887e30d5205dc085837b06a62aec7f692031bf22f5a004c10b0d520dec004872b14d20d7c3de82bf06a62aec81a92170b96008c0888fed03220302088c79922f606c4b5b40c186a62c447f6402394d20d7c08586a906f6002490b945b0e561fd415f83dd06a62aec2d8828f12ae23cc36887e3082a4c8ca52849d1d1204448a484f10eb201fc01185d701822d2215fc0c5051e255c811821907ba427c8bc410b8eb201fc39587530d5259a424e81a106f60aec91187f514d2031414789572046086484f80090f3223cc799924b0b62042c1ee85d710662c8a15dc233276e02b20ebc1d726450ace3958004851f0f243f986d10f8203143dc8f530c5e0bb470783dd132a0e0c3f28aaf022e0ac44c382b6833b1d44a48419b881e53a48068441153204d483a8699033652fc0ce425d95322d8a12dc7990e6d05c64e689cf13ae27ec4e981711395090615f82b2846f0afcba74229857e54820fac2bf2d55076615f962e82530afc3fd4107857e20d205bc2bf016d040e15f88da814f0afc820403f84523342011c599206a150a004c6a90d7a1ef437380c506fe516c39580090da2008c05396690dba42143f187290206571cb24810700024e0ca43821105c63cf47938f4126b611fc4378877118e24cc39292bf09f657946da8daf007e12a2083c6a90e56029c36e87e30012592414e80232cd2421408195c70e521b44a2d86bd018a096c032903504220b8c11b8f3d1e4e34fc0288aef1b5e041c7a087630a85041e2a88973140a2e1c5c48b0f1651040e354872b014e1b74b3490850fc61afa053c72b0f7a1f4c39580a70966131474987bd0f321aa408881d900461b6c0eb82bb070651ba053c72b0f7a1e6435484f11f8a008c36184b3098a3a4c55d8377051e1a14a3740238e561aa43cc87bd14ce45d424c96db27ce12cc3f18e931e66008c27884f506ee3a2412d86c9076a1afc120402394ce12cc3cc86a909323ccc39587bd02223a24083958128590026395945b0d521e643de80c50012040c08895d9004604a43948a6722ea126454f83ef2db612cc3f18ff91d123a4c799810b2b0207d42e48feb1bf6029c50f83392b9a2a2a094c0c50e56040c7b186e70252164c011945b00120b64a788f672cfa235437e84c509661aa408887991d12097479942d98d52576406296690dba48543f1932b1e8a592410841298d521cac08195d900ca008c0628f6302220b6428d402382061cac01193e682070afc39580c50d521e643de86e706fe139427587090002417c03081290e964f9c0bb914901f2083c5838e5f1e6642fc7b58d4b020645ec79680dd0cc2199c180935b1ee243947454129818a1caca2d94871ece04a47b586bd064613c427f8f5f1a9611fc2a680dd12ed0c8e39587bd0d521e64384905f24960c8c062872b0dce13d46a5870900020dfca2d94871ece04a47b580dd111a3b9c36d84c109d603147b78fc5075e4afc8dc43af866a171c34243238e563f14062800928b6521c7b381291ed61aa4b3486dd1ebe1f8c2a68a4f153a2e241918f45132a0cd2094c7090e56516c35486bd09f613bc6a5951f2cd23d7cb628dbd12e604a495f4377820e47ca004c0090d520dec395945b018a0444aec8f6300460b64b348f5f22224854b628ff9264a36f414e9035291a3d9c3f9855115350b6639580c50db60b647b3859916290b6639586e72cfa235437e85c70e562aec744825d818a0dfc0798107021639348388e8a80471cac06286a92bb201946a5825d0222516c3cc87bd0e9642143ad80f90342171c0118e8903b2042c23295810a820db474582d906ee37ec8bd90c105824a9c6de40098e560024062945b09d213941d78f6b07661d6403f43b38d7a03147b784f109fe42147af8d4b0a8600e406e8f670fe62bb21d7c4f709de3dbc842807e874706b48108160849b22b4809817f049a4882173d3ed05cd0e6652e8a170bdd0e5655684372b690e366a787308713103c9fb97350809) (q (ReplayFast.packedGroup 6 0xcbc01d96a50102017cb6b9313138101ae004803b0fe25a94045805f01021e64041829d0d3607ac0b9806b2ce6028c060c4bd0159028e3cc86d32b022c1a035c03b0106020400487f12d4a1a6c0f581730ea62ab403593231e5101ae00483310076022c02f80810f320a74355808f057656043e4802f154245da01dc08b0102002420c8799053a1e2c3c487b70f6a023410c80a306621f2401d943f00d618bc03f819922ee105c060837108e6037c28c855911a5037e317831b0f8201b40b485f1074e02240b28b1c8183597c2ce91771e51008e14e802280d7020400487b50f1200eca1f808d0432022c14e8abd018100ee04080090f121ed404680a3065e1d4c03583310f9208ac02f808b0f6e05041608083053a116c36c84b3097a1304744926b0cfe1f1403f803b0a160474af083bf029a3d4a01dcdcf1d7e564408e90431c1a39ac01d81d12745032e03f80228147002420c81a881170204004808b0f1a1e243da8d75011a0b449cb408d8f8202b406596da8117022c040800908820b1420c8753010653cc7bd81c924f6079c3c883c108120aec0d08b2e811705ac004405f81020c9c05140098102017c004808d01061cd40459185054e0dc414e87c1263e51cc16e950c80471f0416640098102017c39a802300124e143e281bc8013086404680230f8a06ac01180810106002422b885c811b008c040805f0e6a022c3cc8083081e1104a7981f32019008e040805f0f820a743ac8023018a0a3c4ab876122ce408c10c92db011a1a12011c08100be1cd4045879901060a74011840f088253cc0f98fe908121e4c0ef80df06121d448ea916721821b642d6857481bf022c04182611ef5008e040808f0eb21e8414e8abd0116008c3f88425053a1d6410c950d0f821fcc12a8ad711322f7c0bb8b168047017c040802301061e64045829d0d561d447e785b126c6148c10c868106e20a9c408819480a34244512402380be020435580df004619e492984c71cba01540288ddf0a1e0672011c0810d56022c3cc808300460204355805f0e6a0a74045875104b6037c29c83090b8a02f405d802f00963a44321831f0c3205ca06fc0810d56022c3cc829d24321e5202fc0830216037c04080ad27320a7481a926b0f8a08640c981ab054e067c0c285b500bd067e3b294010749042e04180df010202b49cc829d206a49ac10c808b0f32064c0858a150705042e14e92170c5e01fc2dc8fcf02163aec2f841938106020405680df27320a7481a926b043203141c1862f05a601fa011c29d242e008a0c2c0ad04321f04a868a29224a1a2c11840238d62008cac240df811602040568185026a1d84355874b08825a94a79879901060a7481a806701be0db415e833724923af4093877f03822d3c3218615063d061604080ad01161104a798799081e020c14e81f31fd240347f7879306b61d2c9a6867f1d7640d4532408b853a02040c9808f242e1edc3dc819f02b6020c0c29399082e40d4935808b0f1606c4b6c8d6700f605ca0d8c7b90102064c0478219030a020c9cc8371053a1e2481a926b038e1e7c31781b0833f064c0408083030a023c9cc9249035202ec3c4829d206a49ac0e387e90fd6022c90b819f08ee07bc0b3815f0371071e38689e283731f943c585ef06e2023c14e82190f721edc3cf953d03630b1c3e541a98fd611d20c2c08b0102064c3c6829d081e11047f4808f242e2ad40c2408b835254141df808a8353020439a80ad0326020c14e9399206a49aa045c0810e6a02b410c81930e9626640418063053a06b43dc87b70f821fcc8928e0f2946227c45088f712ba2ea40458f5283271ee414e8a15053a020c3db87b50f7201fc3e2879f0f9605364aa814b8f821fcca868a29224a08c487b8de3179104e67f98fb103ce507208bc1c726aa072a020c0410b9d03e6224859320d606e2051c447010621741ee9259068d020604087f30562045c5574081a4b20202046c33f0fe60d52041c0a324b2020c0408139011a0a7404180410b9e14dc07c868f0f72111c0a5879b0b7618340a6879b07ba44047a684df005e0edc1e8414d8b761e6c3dc87590ec20f4c301814d06ae0ef209cc0831ca2020207cd3410147026404182b0811b020c20789950101020e07c825d010602b4154840f132a028c3a98141011a0b8c09c824e81470aa43cc8441081e03e4944819313220974317829d0362028c38681a88363264407c825d0552110420787992512064c317829d0e961f140d440a381f209741548441081e265404180ad0f320a7490b82e3071206c405142a98552020c056821901f218bc14e83230273020c05680f90c5e50fc36d813885c71ed43b293230e5650042bb42a984ba2644728814b851e255c479829d02964c7a041c99104ba1cd425e943f010606f212ec64301f31e6414e80f90ac22a64704868f22aa097405693531606437212ec73504b9093e33a80ad04321f943cc80a3132a06aa051c40f08824d3405187f12d521974a8041bd80fe0a740d4c34b1ea6255c0d4931e83570a7403f832281f31e641a9845d06964c7c07c829d132254f43868f5312ae06a6479814b8f8243dca398adb2a1903e64c887c1076203e41a981398f8a249410c943f093a1e6422e8991053a1d6407fc6d5138e1f0412789a528e503e63cc835308ba264414e81bd0d56) (ReplayFast.packedGroup 6 0x1fe017806700fe0cbc198878106f901fe01787990f2e1e7411c800314ee320423687990f3a08e43cb8a7718ce4924017806706361f743c087df1f26465c3ac80e70336306c08b8ded02e2069c630402f80fe1e5c040802f000609c2040c0670f0a1fbc32194a6805f01fc0178acd0fb61f7c1608a090f3a1e5c1f5951700ce331c4b78f930eca39843ac8c6f2f7a3e0c66781d32e7a0e1c611805d000200cc182838b09d621b46298ccd0c220e7c28c407f80ce01e63c2913280cf019c035c7970f321cc2033c7990f2e29cc035806719aa11b4b6b806b000601d40338cd508da1e04b528eb680eb1e643cb879d165501ae2fb87990f2e29ccb9b837f02aa317c63c81d102921bf440c830d27aa3e0c60b91951861019e3cb879d0469017e3cc879d05a208e201dc7970f3a545a017c7990f2e1e7411c83eb2a2e3204012c00314ed008e1a5877a802b1054048830b0312105a005c1ad22da0582001c0030791001e0038003005d001e14e81ad0f5a1ed45f080070f721edc3c68015004a019c5db8b1914de0854558800b16fe01ac0b0831100762f943f686a32aee2f2a005c7ad14de0a743dc800b16321e040e1802300bd01ae3d687b7176e0a743dc800b0f6a2f845378b19042a2ac41a0823b03761e7c3c487f701ee01ac12995431fe24bf44f786a311e223e447a810f022a2f9445188a1179602141c98361013e04f410c817d2bce4d12035d46f16fe2ac458c834114de002c24e84a1045e08641b085d90436225c4f78959163e228c6c88177057a4a72033c7ad28e5017e4f78293179500ee03c84410245008e1058078802b1eb45ed80150f5a29bc3d687b504d62f8200ac7ad0f722c62003c7b90f6a1edc3d6829d0112383c0118be11632001c5ed91b906960642003c7ad0f6e0a7404487b900461ed45f080071632383c8dc82151561001e01787ad0f6e0a7404487b900462c641a087b50f3e1e243a984190076201411784c5069606ec00a8e9906ea0a64003842508820e3c0358b3e802b1edc01187b50f721eb43a9802f007646e40dd834b0f1208bc2598805002a5b6c14e808916320d045f08e0f0f3e1e0422e90d7054e017c14c873900ea06340428b3f268a019c212838f00d74bc48b640678f6a019c19782d50ebe061c4e0405f8f6e1eb420c91b90f72008c58c87b517c2383c14e8089031e065c03a403b80be0b443db87ad23720d2c10c802f08321ee40118b190f6a2f8414e80890f3e52b444b88a3007605da02fc7b70f5a383c3da802317c246e438b87b903760d2c10c802f08322c6414e80890f3e1e346ba8b3f213e227444b887911460a440bb831b0077109423a402f8f5a51ba011c7b72a7900564048b7e8013006c0cd40058a26141c8424003810200243cc805f0116000c01182b3000a145428080150d5600bc0c089c9160d008e011808100120964056822b0076022c02f84c114ba192453286ad00fd008e02f829d00d62854045808100120864056809b0a9600bc3a984190046000c01d805f0f321af4107837b183212f43c78f310a2a1404b16824701e63bcc893832f2d5211b40008f611eba018423e8045045101ae040829d01062494035950c8107008c001803b0116017c04080090f32020c14e8a6900d650fc3e28759093a59cc05186d3038e03fc935875f05b60444046c07b1d6901ae011808b00be0a7454140238076022c02f808100121f0431780230d5600bc115806b076201fe3cc829d057213043ca82450be101ae011800300f60c22017c08f0101008e317805f0102002403f9313002b022c0408009002a02b404d84190076017c3cc808d0f1e1abc1239127065e0254b5440158006022c02f808100121e6414e822b0466001428086cf13920d74a9c802e800700ec02f80810012000c00a8023045608cc0cc806b0c5e01fc04ac3310896112475b8f590b3a1cea035c009012a017c001801500460664045821900d5025602f947e80470a7455e8081001200540568735012a000c2258eb70b26167428c862f04b2249401140958182020200ac00301160204004814108321d4c00a80ad224e0bdc2b78394802b00240408003089605040418015012a025c33f84170b5a284a04bc081012a1aac14e805f001208ac001803b01161e6452e801b0f2a5c941d48f4d0c9205ca04ac0150012106423c83bf010208ac10c87530006112401d808b02821e64041829d0f8a56d417980971d6a025433f8a5d00361d9c03f86a91ea61e544ab833f20460d3a04bc009083202043a98003011608acada82f3002a017c23c83bf046600ec0a080bf0b3a47c470f82590aca025c34b832d0e762c1c0b392e2812f1f1414e80ca80d71f1417640158f82017c0408009083211e41df822b00061d4c22584490076022c0a08083002a56d407c82f32a5a06fc066859d0ec601ac0b3810c80d705cc0358ecb0f8a18bc7a9829d029901ae3e2862f1ea6255414e8097029500560408009053a106423c83bf0432000c3a9842501161d7c75a952d05320e8a001c009083211d401d87f12d4a020400481410106042c34d806b0666079c0b680030bce12f405682bd0029000e0408009028200ec041833302da1fc4b52869b03d6022c556811d015a08bc04d86ad00050476040862f06e250fc7a9895720460a7402f808b04320652085c0090662)))) (q (q (ReplayFast.packedGroup 6 0x2663738a72812b020401187dd0f321f7c3ed809509f213dcb818c17198a33fc01c809914425b3c652905d1026205440d88211126008c66287992d9e329417e827301b61e7404d845b13c20ca204dc841004633140af8c5f0f325b3c6528c79128a0dfc13980db2712337c0e8879b0136051480e80f318ca03ec0d9927f034630c47fe8cb2813717ec3f78d008133025427c84f719fe026cb81409581021f743ef87db012a026428e816d144202b40b38c5e816343c411c40ad815a0dfc89f8c78815b33c405180ad27da3292056c023198a036c94588131482340442080f523ae1fbc66f40a38f061e04754870a8133143c04c813d010205cc3cc879d27e608e401187df0f361f6c05140998f3202043ce823927e6008c3ef879b0fb60264051d20d01f605641039337013f164c93040998f2e1e6404087310dce1e7411c82c100461f7c3ed8099187e30cc61d8039013e0fac22d847503c2042461b409f804630ec1bf83a1010630da04cc7970f32020439886e70a1e05cc01ac0350f321e749f98239004602641bf83a1013e32640418cb881330b0401187df0f2e1f6c3ce83eb0132116c23a85f70212006465081e11981027e01a802306fe0e8404d8ca10106330204dc5d515a9026601187df0f2e1e741f597f108e9025604087990f2e1e6c6068c0b182e11f4287873118261b9c04a8bf902be2fdc2ea8062812b1e643ce93f30472008c3ef879b0fb617f400c84db17ee235490680fb0dfa056480e81b317f5020603a808081171e643cd848b0aae133a040c0811992022602c80230f321f7c3cd87db0f3a08e43be91fd099e15a40ac408180461e643cb879b00ea32d460380390102335439884f90a1e1b9c6658cd107b20004139905d1026233c9f085f72371020e13982fd2f5a4172040c023196a0a3414d407f94b2127c52740758f3a1e5ca8b80230e0501ce01187df08f21e643cb879b0f3a0b3c50e849f05bd017e01c8037190900be001807480471f7c58d899501064f043cc8b1b00460e34041402396361f7c011802f01d6486a017c02301061b9c58d802f0fba1e643ef87970fb61e7402f8073017602fc06780e7066201fc0448b390a1215f4020808114ee3f8c1a6408986fe03140008c07111a3202039c02316361f7c90d405f8fbe2c6c0118473010603bc287913102f1008e04186f9010601cc92482c1039a032405d8b1b08da1b9c02f80230112022c2d7850f0a96304c6728c7719da24f406c8983185e161c8578cf481171f7c28c928902ce022c63a8c11193e336c621809518b1022e0458bfd18e231cc06e8dc28117345c0458c0d1882315c64d8cd9012b0e2c89f408b81c2160c04a808b1932260c60040959812260c66b408b8b060384182824103ea204c46c85ff09b2438460540898a1214146098c7719f2328466e8ced00ba0374182858303ea040c46c88132e95008e58d83dd077e020c386802f0f321e5c3cd879d0c5e46e40428089012202640118519093a0252011c79b005e1e5c3cc80910f3a0224707831b0b421dc4011894280bf2c6c23680830e1a00bc3c381630a1a144c28a8169012e02140458c4b00be357204bcc5b18ee33e46508cdd19da31141c580e1060a160c11b408b80da0efc017831b0f2e1e6c3ce87852372021404480df02ca2cfa039c00301162c6c3cc87970f3a01cc1a48a7680e701cc58d846d07ba1e04373845b0f2e5a9482a8eb700fe033c63d8c671916320c643806103a60c142c1965d020e046c3fc409599ce02cc59f4091972a2f6a045c6f9010502163cc87970f361e7404491b92e3a08845ca8bba81070214001808b01d603bc28d80831635023e3858a728107039c07780eb017e02ec3cc87830f021e5c3ce833100fe023c53b807517fe319c539870b214e00b488a87590105022e04a8097281a000c048875f00ea0c3475b81cd08b61e0475a87590fe2337c13281e703d6022a04bd40d000602143c187810fbe025403a8cf101220b0404b8eb71e521b9c3858a012cc600b40fe8cb31d6a1fc434a8cdf03ce15246328cf7053e220cb3e4097800601d41978091012e1d8c13240978006024404287830f021e5c38581bb194902563cc879714e61d8c04287970f3229cc3c087830e16503400191970f3a2ba43cd83510fba1e1c3ef8eb7011e40dcb3190a71ee63ad46fc87f10d2a007c15383bf083a079c0e7803d2d72489471f816925b239c2047c7df018a0f740408331055a11ca042c0850006023a048c0c507ba3352047c02f0f321e5c3ce8a6f035a2f6c5f382210e3a32443be87592fe90216001859d163602148cb832f005e1f743cc87810f0e1f7c3cb879b0f3a033479484e5011e2ba41a88f731d6a37946fc83bf03ce1a5420e82a7039e00f409c81c5117e489496c84cf213100f63cc87970079023e06681cd08b61e0475a8de519be07ac0f397550117317c6328ca521620c148cc40858f321e5c3ce80bb017e03ac07780e7066201fc53b807519162ffc6338c1b14e61394041948700f2153c64440839836465440a88210f361f6c3ce854b134202c492d81a3034e30d463080fd2e8901e63cc879708bd019e1119700805f1e1403380790c86529c1df802f0fbe5eaa03fc7990f3a3adc11c407980ce01e403f40818f321e5c3ce8239017100fe2fb8785108a190c0b1815d007d) (q (ReplayFast.packedGroup 6 0x161c24286e7135e14b2033c0730026008c033854b0aae15a46448cbd010230aa033c09f0f321e6c88e8073002600ec01187df0f2e1f6c3ce82f701165d141eb809518fe308461d8b71068a019c1ef409580260f5c3ed80230fbe0bdc3cc87970f3a025453b8c1a812b00ec146801307ae1e5c37f408f8e661e5c3cd879d044e0b241ef87471871022e02f8023034602246448cbd18560a048e490b3223d02263ee87990fbe1e6c245929f039501ce00987dd0f321f7c3cd8073181e122cb848557253e072c044407380e6164c930807309de30340098bff0046301401d87990f2e2fd404481a3223e208c84580992cf902265ff8023180a2fd416487db0fbe0bdc3cc879b223a1e5c3ce974507ae0f7c5fb407389de303424285870b26004c5ff8023180a01042a5856917ea0354411881f2116230cb3e852d0dce1ccc18b876680d7004c01187df0fb613dc02080450b26015c03582f705de03a4039408397fe1b0460540738f021fc43ac8e5b285501ae27b8041008a015c3c187810f0e1e140358ff90e821d1c88696630f2e0774a37406b8b26011427b803b0026008c3cc87810f2e1e7400187f128de29dc22d8eb518fe2ffc6438c6718fa323c06780e905f6017414681d50b16029c01182491842306c1618c1e80af5bf401d40458fde0112020c03b0e1a1e643c187810f2e023a01dc03b0a1e305c0098503006a008c6628c910172204c46780450fde13dc2878cf10a0633a423e8d010b16135c3028c5f03d20c64748807302ce335201dc59300261e643cb803b19fe323427c80950e6100ee05580450026010403580570a0a00d401d80c11026233c836808b0046020c65d8c95197211f41368088810709fcb8880c5193242a4051403b80260114055804100d6015c28280350046020c10690730e06030440988cf0076332c66490a90fde334a041c083102603060608981004631b405cc27f2779020e28288cf0116020c6558cad21521fbc658408b990e321485497428107233c02e80230402020c65d8cb908fa4f8409485f70bfa03cc62883ad2fe1020e3cb827f01b60bec161806f1036224ca38832880af008c6628c910a3a33c413f80db006e01bc4098815119e210483688212cfa5c4467b8ca52cee015c041406b808202ac0228013004613e42778cc5192200d413f80db00de204c40a884120da2084b888ca500ae32cc11387332195015e18a8c91004633143ef87db041a015c0748c7905ee30c493e911f034e319202bc38523523d1c6808c5f214a3192020c0ab008a004c01187dd0fbe1f6c373805709f213bcb818cc5192200d413f80db00de205446380412cbe13b467b802108f601ac51085d5094e152c2a88c3101d2028492e8f7d1d0e0bba035ccf70fba1e6c3ce878522be068c8d18c31036631e433790f31a0207b434d40418026015c2778035015613e46488023198a09fc06d806f102a20843738045008203a40358ca5116e0dfc75a9736808332440118cc50f321f7c3cb87db0f3a0bdc618946f14ee01042a580d480d70c54132839b2ca1015e055801300461f743ef87db00d63314648851d19e209fc06d8037017217dc00c88bd144233dc02b808a817301ac0098085192101ae373806a81571e5c3cc8c1718c6305c27c8c0d0a0a302c0098bff1826008c60280ab180202e413488d680e70efc03940ab808a0c543cb8799182e1cc42828c0b09f2004c5ff8c130f0a0214055930f2592057c7488073180d03160118cbb2e22326a060c023253631fa05cd71d27c10256373802319fe304c6608ced0a0a00dc13f80db19ca01bc23e8813119e41b437d8ca1011307fc9ba408399661ccc113408184fe0cf406a405f8046036c0688c20808b008c3ef879708ea51ba01ac05f181601145ff4013811202e4041842500260254386808100461e643c187810fbe1e5c3ce8a730e1613dc52887970f3229cc37387810f0e1e6c36883bd06a200d460585d5182502e6009809500461f743cc87df0f2e1e6c3ed879d040a5d5c11c8ae921e2598c36883510226474401e40838026043c04a808100461e643ef87970f361f6c3ce8083040a42dcbab823905f232dc6048031058243c4612828d2cc604fc36883808107004c04a80810f321e5c04180b914e6059c37380348173059c3ee87df0f2e1e6c5fe8c0918260e7400c85f72502557c5fd81a513b502b6011827b04ea3012051c7ef1945020e009810f012a1c343c187812dfa123c3854013812a1e643cb8a73012a020401187990f2e1e6c05184f709d61c24041815f002630146608c5118da325406c827b271232dc3f780b91985004e0408095014613dc384808302be13ac37387990f2e1e6c0098c1317f2300413a80ad0fde305405cce0f012217ec38d8bb6815b2ff46008bf900461e043c387df0f2e1e6c1de8c0908ea5d941c5815100c618c457f40138102025405184f70e12020c0af86e70f32036c14690ed1026206440d906d10ca224c05680b9156e036c01187df0fb60bcc6578c93189e31ac074970f271207440098ca907aa399c2fd8cb081730b0417d8f190652119c63440ad81b6057c02a87990f361e741bc823f01f607f40d1970f189a347c63440838dce008c5fb8c3b187e30dc01c808306fe1e643cb879d04720fac160845b03c1028e386879706e6028a04dc6eb17c1) (ReplayFast.packedGroup 6 0x7f41798797005e095401d86e7006a004c6088c010eda5c3c60b88770df22364033402f802e00ec37380350026008c3cc87df0fb61e741a5805704720bcc0178037182230046038c0300c202b460b80530082127460880e309a2160c2ff85192116059c49f8bf903a22ff2029c79d0f321df43cd8c0b17725c24ba48c0d181e152cb3e908b11d243d45fe40378f3a1f6c01187df0f3208e4878801f05e61df49f9868d051a09cc64f8031994a1b9c0188c9914ae204c46785ff0df2326a018c7990f361e7427997092e92326c64e809d21ce04ec46c8031186d00be3ce80170fb6008c3ef8799006a015c11c90f1003e0bcc3be93f300761b9c009879b197e301464a868d015a33140178cb9221e5c24ba48cbd013a439c09d88d9187600c640e928a805f1b9c01186f91b8632ea00bc01300461e643ce802f0472081c86082c123fa016400b8cbf180a308401b8cb8802f005c017820723fa01643cc879d04720b048608035002600c41398c9f183a326401bc553127900c6009879d005e430400b820723fa0164018879904720b0401d80350f2e30446008bf5181602b402940178f3a00bc8608013040e47f402c805500621e6411c82c1007600d43cb8255002e00dc6088bf518161db4029d1cf0aa6305c56080418df2303201bc7970f361e7401b8c2d188604fc0018380806f1b9c3b6803719d232641e786f919c100de37382671026205446788210bfe473c61886f91851005e0118cbf180a308465c801704cd00be01d86e7006a004c01187990f061e043ef879b0fb6015c02e8cbf180a31fc64a803703fe0104385802f198a0b0417b8fdd05e2139440986c120da32e41288053016a133c2a593728083008c02e8c7f006a3254602803700261a3465f879700ae095401d86e70f361c3402082c1239222341788813102a233c43482250fe60d0437c8a5919764adc2ff89410f5616cc24393aa80bb1e5c01a805704aa00ec373801300461f7c3ed805d00be3044600876d2e22305c43b80410df2236417b8067981a59f42ff975a80bf00ec3cb803500ae095402e86e70026008c3ef87db0d1a017c64f876d194a010437c82f71936472440988cf21ce17fc64e97091931017e01d8797006a015c12a805d006e1b9c6e6971080bb1b9c01a801317fe31ec64583cf0eda321c37c8c9080af015c02e8bff04e631ea02ec27f0859015e0118c0518fe09b464a404180761b9c3cc8797008200d4011879d04aa015c63f87f314ed015e373805717fe31ec1e786f9190d015e3cc87970f3a0092020c0350026008c6088c9f197e322c346827300ad00be01d86e7006a004c01187971a8e095401780410eda304464f8c8b0d1a015e440971080831e5c3cc879d0046009463f403b806a004c01187990f2e1cc45398c17198a33ec65282730ede095201ac0230f321f7c3cb87db0f3a00d43988a7325d200ec64882ef004900ee01187990fbe1f6c3ce8205016100d601a870900761bec017403b806a00ec37d8c16807700d401d86fb19e100ee01d80350dce004c01187df0fb61bec67d851b00ba0bdc6489709006e02e467b910321cd00ee01a80230df6331201ac01300461f743cc87df0fb61e7401d8cbf0082081402e82f9047232e42be8c21006a43c2020c041004600ec602879718fe0a1c12a4041804600ec0098769197d00ee38686e7002600ec020876d0e1233ac28d805700bb0164bab4057851a008c34687990fbe1e5c3ed879d191600dc9048cf32e1230b417b82c9141a29da020c03b051a015a01dc01318221db401187dd0f321f7c3ed879d14da0a045ff82052eae0be411c80590afa2fd48788c0b006b598c2a986d100f1004e011801300761c3403580410a3a00d46028c1317fe020c140805c806b01ac01d870d008214740098023006a330463f8cb9050e1b0402ec7990f2e1e6c5398a7514aa13acba0403580d600ec38680410a3a1e643cb879b051a00d453984eb2371015e3cb8254806b004c020803501b600ec146806f102641b4035870d0a3a323402b8cf500ba214486593db0e66089c657405d802601ac646803b0f321e5c6508a730dce5c4202bc01300d6323401d804119ca1b0401a80db051a01bc40a88c70e1a14742c7897308fe30bc25480e90259010603580130082304c02e805719e901760118cc1191a1e643ef879b0fb6122cb8485572cee022494f82f7185e0f5c047405780d6010460980231982004c646803709de33b401d8ad10dce015a020c4ef004601cc03380410122036463640418026017c01d870d09de01ac5f5806700e6010418b805d006e02e404a881910ca068c0748c7312d2587466c838519dd017606d81a301d201742778317190e161c63390ed016e20646418865070a5874647405f8102019c0398013007613bc02f80910132321c60d8033012902663ed80230fbe0bdc3cc879b223a1e5c3ce803701722054410809518520b2488f81a32e8a0f5c1ef8c40812b1e643cb809915a10246009803b00461e643cb8cbb18fe0a1c01b8099241102060338073002600ec2778041062e01ac38680230f321e5c3cd854b0b5615a4407805f039a020465d8c7f050e00dc45e92090bee022e707870f0121020602f828d0102321c60d85870066076445e82ff0bf25d0c6414081806e02e440988151186208406a8c2915a2))) (q (ReplayFast.packedGroup 6 0x3061a5880081730d2c91440b78ea6075c98940b58d1e0a9a059ca2901631d6404c40af915e408c84f902522d9004e7388012809b02ac25f804d124102b604693030411000e00189c48157000c5ed4031800600c2053c0030235028e00180b2813f000c0dd409d8006046204dc003018502660018be0812f000c4c2409580061bfa048c0030421023e0018638811b000c5db408b80062c02044c00313dd021600189fc8107000c55c408180062ac203fc00317cd01e60018a9080ef000c59040758b760a9a039c41b0cfa016a02ec05d054d01be33482a6809b08640268bdb150e088403f406b88823492033ca6d00cb1cf450c82890fee28ac12b8a4880c31f844f94011802228b202fc0111ac90176008845c80b700448954059802226f202bc0111e55014e0088bb280a30044b4d404b802258b2022c0112aa501060088fa8807700449b34035802246ea011c0111f9d00760088794800b00140a38011000a191c9a385bd0f261e2c2d890c5021e389c153872f006a12ec33c91851f7e0efc0b4895b05ca53b42bc965b0a3216ac25180230e9a44ac00e922b08c60864174852300761a04a138425036a06540b0889d212a248c0bf89e913da49d44f5403b8caa242444d81f080472d1493d83852d510076002864712f6431439780350472108c81d93192cb6286a002cfff007651d415386490486043c00287510eaa1d340018ab113de2cfc08c8a29068605fcb7888b111360d8c6af83bf04463f02002c0030232001402294751ffe12ec121812f008202bc291803b026219e432485ed0f1616c408782a7141e007401186551212226c1b38d5f06d1008e00884bb1ffe090c0978041015e19e432485ed0f261e2ca3a8035230a1a043f8955b0ebe0234705401d80220a9c1df846906ce225c80992f50ca9001602284bb1ffe090c0978041015e00ec33c86490bda1e3c3c585b1021e51d41538035230a516c011923f17c214d410c8051003a06742d6800500960efc1b38897049a0582025c6131bc9011600880410cf2090c0988fff00765d82020c0110cf23f6ca37403f8022047a01ec0110fcd00eea3a84bb0cf2461432485ed0f161e4c0e4946e806f3a9c73786511d4500d625d8649257639d415b946e8063216c0d7817f167d00be008801b0b72458a011c4c900b5006633a82a6802f1d2c10940138a3e148471b84e1099d003e12d800e8023004c00b816302de05a402280190a26140428696f5004600bc62d8cf919ca33f407a80108047005c009816f02d2058c02280190a025bd43c287811bce000c3cb8c5d176d006600c80450026005c3ed87df02d205bc0b187dd144233fc62f973f1a010066009801700321e643c281630f0201146f3816f00ca000c3c187970f361c3401184fb0e1600dc0458be080471c34009801700321e643ce823902d205bc011816300ca000c3c187810f2e1e6c3c28a7306a22ba4987870b0b3a13d401a803124ee00f40898c37005e0afc61d4035808a008c3ed87990f3a006400982390fbe012c8fe81590fba15cc8f780190026012c00b91fd040e1f6c3ef87990f3a08e40b487dd038a008c0ac80e527e61e1c3c28669006a033418c825e806b004c00b87df02d21f743c08f7d0fe100c600b801300321f6c3ef87990f3a08e402591fd02d21f74011815923de071403287810f061c2c27a878502c605bc98780e50efa521c1958fb703161d7200cc017002605bc01a800300261e643cb879b0f3a00c401d80190a0213d46488ce90baa0dbc56c4019806a00ec00c810f002e004c0b1971d189500ee0188003006a043c00b801300461e643ef87970fb61e746468cff0a2614042868cf919da339453b82f705de03940b1831318ee316c0e880f5002233f473380970df64632018c003002e008c3cc87df0f2e1f6c3ce870d007600fc6608c8d006e0a0453b82ef2cc638141ee8031149900fe01a80190bee00ec0878017002602140b18c4a807700d4001801309f613d401d80190bee00fcbaa8040807f008c3cb879b0baa00fc5d38c7f0eda322a020c0190bee008c3cb879b19320afc65c403f8f321e5c3cd85d50d822e8201dc0230f321e5c660803b191900d600b8035005d00ee67c8ce50eda1b045f74037994233fc3c187810f2e33b4385809a805f004c0b7802e806b005c00987810f0a18bc01a850102c605a43148085186900d63178003002e004c01187dd0f321e043ef87970fb61e140b18169186a30ec510828114ea1b0461f84f50c520212018c02319ba33042308c76805f05a4622401780ea004c0118cb5002e3354017851109fe333c3b68cd5004632d400987990f061e043cb8a7314da1c2c1408065190100be00b8cd5004632d400987970f36334401791b9010a09d41528c80805f004c66a87990f2e00fc539401780261434664851519a214046658513199e008c65a87dd0f021f7c3cb879b0fb61e14637870300c61754181815d0c52314c8dc81570bfa0c745aa4013806a004c011803b0dce005c0178031180a329c64a868d10e100c6017801700761b9c01a801300461e643ef87db0f3a017411c90f103fa00dc3468031193e421cb87403180461a343cb82550eda1e743ed80230fbe1e6411c90f103fa007c179877d27e61b9c03b881320da5c3c01840378f3a005c3ed80230fbe1e6402e823921e2) (q (ReplayFast.packedGroup 6 0x9da020c753053a06b4514805d016a000c9a0805304ed00fe0a086a30076018c3a9829d035a0d0c2d987a705b2241c44b893b261208d402e95fd011100ee0048d8f01ba0234380808880630824a37800f005e05043a98001053a06b41a18419001628a43548235006200246c780dd286e023404485290b6e05fc45a86590532242474c889b209d00c614e800f005e08d4a3787650f6a05043a98001035a10640058a2907da018c4ca8277006202342d9917526460864835849d213e1d8c53888970112404c06f952d264e02b2018c00f016e00be000829d035a002c51480ab002f1bbc38e80d4801f002c5148001053a06b404080cf0ddd002e14e823528de1d6414e800f035a00bc20c8001013200c43778717132a1bbc04c808d0f4e1aac14e81ad068600fc20c874f04ee005c04f8143001611d418d832f0076227444b88791146032c0628393043201b409e96db086e5134284800700c605cc020825a8077428c84f8219289a018c0208002801710641f6842508da03344529023115e427c471800a80630a740d684190e9e000400483090ebe02f405d833108ea1094223809904ee1ea4377809f019a09bc4528003112a02ba017c00101560d0c3ac809901721bba007c001061e0d0c040800f01563864058400fa8de0c3c04086ab0e961d6404c803100ba003c017807501ba17cc026803a801f02041048089010e000c0074031a8de0c3c0008031011a0024a3980d701121bbc72880a6806351bc18787590132020410480010b6e00c40448e51007709dc10a86ee80630204126888502561bba007c007053a1aac3a58e1d001d00060008161041251bc14e802503f2020c536821d006210d403b94c3113a221c6ec803b010900c618d939701210006018816128de496413b946f00024e5c197844100fe1bbc09280a31b4d014e06186ee80630584162946e805f01d406e86ab0be600b4975402b80320162013c01901c215ca012c027086a51ba00dc1831451005601483591fde081ca079688801318ec00a87bb09d6002426081da801301ac00a802f1b2a406400d802b021e02d43ac800900a50056017810f0056006c04c8015015629cc34f886b005602ac03580250d8a249c4508052802b00ac017810f0c76006c2dc84c101525cb43f080dd013a00540048031043238cc07691c480630d2c1b34015845a0014355944d26ae42fc81a801522ed0026017810f0056006c002889b28de020410480890012021c01840538156020404e822306ca0d0413b402f8c76491c00d80050b724044999802b093a425c055806b005e0194012823900a629cc3658da1124e0204044809d012a472c03c4065805621aa029c63b248e130c03585b909d64c3c6ed814f00a500be31d924501ba00ac2dc9011248e127484b80ab003601ac38684f30e6235c4967814f2d120a743ac946f004a28a4806809b0d9605840408285013900ae03585b90bee18f43d8872f028e00acaba8f85248e404468c80dd00361cb426184f30a0a143401793330096518c3149733029e054cb4481fb0e0e59946cb8ec91d3a3b1c6918ec50a9e0a2a015c1470e5e1ec431e897b00d616e42e685f7000a006ca1c81212dc20cd4a6683db00fa057c0b495731dfe18a44df965b016a1a6427984f92d1203c41c880d100ca08e444487fd0c6623f44818841103207ec015901d1c5604dc68840d184720cd453688890c662f6447e821f108200ac80e8e2b1c5a389471489b1131a3442045d18913b101ae73a946f0c7e0b4a02bc6a328a24ce2026c7b91d260072020c7e1001a037c3f293e7086e127480f810f00822794a1040418cf6001cb52889525ca508201dd46f000210c403f8027814e1bba00ac5991b8d004e000874d0269003620a800d01be00f2006c013001a51bc00081350a461e443af874901460a7401d939725b200548678a73004a1cc411c8da11dd6153c1044015a72e000420a813508060d6c14e8014801b009c006939728dd009e6ba946e801b58c4a37932d082a0394003800d00021104a798fe92d4a00f402081b727525ef4023860b02e5005686781c1024e0052009c027000203940098415000e04d414e946f013a00f4a8294f3291e35d41df8909067e1e4444d83610e92009410c97330dc5009e00080e50026028c003813505320ad4a37809d01024b74b52948f272e0344485831b110e0b2c10c8223164e02aa00ac2b51d12455c21b40138b6a51ca006d28728dd000696e841528de4e5c00094f3280a001c16b89988003015ca8283bf272e0cbc19880010e660cec14e80271eb2003475b85af0e7e06244cc806b0d4a05a40b6812700261c3414c804c801b5a943c580070cf6368a000c027058210540d18a290e9e1d6422782af002a29cc1738731001a0e5c1628a09026600047968dbd0602080c4138d4b00f6105a013c75328de266400394f3011651bc0138441067609e2045c753004e1054a37899908824e5c00396a51d6e3ca4045916881a716cc2ed408b887e079c0698ec1081101e603c8087011503a645c8a2881cf509cab096a9018e4ea2072c99928dd01be06e806e81c716449d440db81b602d433582a681c314ec15340df8cee0a9a06ec673054d036e2e082a681ab0d2c1dd40d186260a8a067c34b161d03361a58efc81970d2c14840c586960a52061c34b1181) (ReplayFast.packedGroup 6 0x14e8003005e0a5c14e80008007000c000803b0079000602480250002001c002804e800f06b401b869f0e26088401584d30442174c016892b14c1000e00980408003018c02680170022003c002801500120004005801f00520084bf88d7f002a0044007801d053a006c000800b000a0aac1ac84130032008c3868007001a085c2f685ef0d3a127408781ad000600da00ec015000249bc00e4015802a0a740d680190c92001401280370442009c56b848d0089009e3fb954d004e00f2015c42f0055008e13e8022805b0d2c69b402b869652b2013c34b2835006e01f8022802300d40114005804e008a001c0c100490006011804d0036003c00485cd004e0a7400a80050076005c00084f30006014401685ed29da17d40648bd7021e057c00840178046006c007850d1555000614e801504720134018801b0b9a00e400b81fb1dbe349c0478903103200042828ed7026e3a7a000c0230b9a00c400b803900360a7400a823903f63b7c047890310323b646938005009a003c00480270a3200ac96584b120fa01c42fc8033000236644da8e208063008c14e81ad155e29b4013804d0e1a00c458b83210076078a000c34b1dc2012c0238001008500b61318265005a48f201bca6d0fee00da028c00f001213b48a885bd0bd900be01d802e802f005ca92400185c20002027c283000101364cf800080972a940004049a7fe0002022c9470001010677d8000807f1f34000403d802e2d8201dc72d000100e600b8334806f005c52240358f9e0002018c01716c900be3d780008057005c19a82391db9009e1f08000804b005c3204023a63a000200ec0010c96003c3a984c90732007c115801c804300b474782ab0955000e00080dd00ea17b425880091afa0b84b2f8002803b104c4b5401b8c960002005c00b1b4500664ad8000802f353c00040138c9a0002007c0011df600047df8001028e19ec007872f0cf239d400480170bd61434999800112f605cc9408012802f00043e681470e5e003c33c8e751afa037433d80090b9a006400e8017021e178c090815f00965a24008d6e103f60efc11c80210022006a010c001047225ec19a8a7f0a32038c0108aa51db23b5c04b8ee08043000411c897b066a0c941258022803700dc071801a802f002400b85f08023004400083bf047225ec19a84f901c6008419280230542057c1254023800225ec033402180020efc76d8def154a366476c8d270126057c0344011800225ec11c833500223b6c6938edd03ee3b5a008c00112f606b42338010803b000400c87cd028e19ec4bd800f0e5e08e433c83351cea35f406e80090b9a031c05d80c911a60994052851914fe0114276972508f64dc4229815f03ca07ec00d808b003a00846cd81a71cf9008606c803900e2205446384a702021c7c2198edd20ca3b2200ec6f31a09006e7528ea11a3a07dc751401980021cbc33c800f12f6051c33d91ef02d217c400c81e50025006600081470e5e003c4bd867b01ba16fcb44801383f608e4383808a801f00040a38e750e5e35f433d86790fca1f844bd8013001e16fc2f085e3003247bc03d940d02e90066004817302b603244698938802700043ea878b002617ac286817a802f59e40b9401196aa2d7c5228afd1f3e2d82007c001001e051c00b8011000208f43d6802280230004004800f002619e42f58e75028e005c00887e50fc23a6400d8e1f23de41dc05d80bf003205ca00dc001001e004c73a87e10cf21f9474c80090bd6051c00b801112f628fc17b81730e862824566801982b635f471b87cd22361d14803401180021f943f0897b0f1a00443e8823d0a1a05cc082815b017628240508060802f00040a38e750fc21f9400780130bd619e425c80170f1a3a3c00887d106ba0414a0f40178002004c77d80010f9a0baa009c5ed1ad217c49bb800f0026000400a887d0fca1f844bd874305ee051c82340158e5e0002009c0011f7e004c2f88169000217c439785210f9a0142009c0010be2004c84c87d8802700042f687e11ad24ddc00787e51d3203742f880091afa005443a91ef017602fc0094015800217b46be87e11ad24ddc00787e51d3203742f8800912f6018418393d514122b34009c51909da12540098d5906d61f3400e4013800235f40048e7527be1f3401a805f267e0ff4073400f800200244bd802121b61f843f28d7d098617c40248055009e018417a830723622b34a04400d8f26503c5eb840a801719242de8e5d1e9a2b3a001c07500dd000600180050001001e00a80750045000e04e800702c201fca37800b24b2028c0018277058a1bbc04c80c31451002e03f8025000e0582001c00d0005001e003835f0469001ea39801307da00341af807f0002001c044800303e202040e7889d112e227c00c8923126a22b447b800b011a009c24e800f0fc6005c055945b003603a404c401793724c14059400f800200f402d8751001d004ea39946f001a0004003802b039e0222006c07f28de000439a8073015628a400b800102c2004c00640278226034a00dc0e10d561d2418980190dc6009c2bd92c3001a4242007c01b0155002e05a80db0dda1fc2000c07f28de003c017814100020a740d68343001628a4104803101321a8c01d8063007e023402085290b6a556402b86812682)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42412 : (runProg 6 (evenMask 217) (s42412,get4 s42412 0) p42412).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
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
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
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
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h48 h64 h69 h76 h80 h84 h100 h112 h119 h120 h127
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u36 := (R u100 Z1818 100)
  have u55 := (R u119 Z2825 119)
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
  have good : Claims4 f s42412 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3322,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u1 Z817 1),(R Z5059 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1487,Z5978,Z1487,Z1487⟩,⟨Z2204,Z7147,Z2204,Z2204⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3524,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z983,Z5194,Z983,Z983⟩,⟨(R u1 Z1668 1),Z6362,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2401,Z7322,Z2401,Z2401⟩⟩,⟨⟨(R u65 Z422 65),Z3727,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1141 7),Z5462,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u100 Z1854 100),Z6702,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u119 Z2651 119),Z7585,(R u119 Z2651 119),(R u119 Z2651 119)⟩⟩,⟨⟨Z620,Z4262,Z620,Z620⟩,⟨Z1346,Z5741,Z1346,Z1346⟩,⟨(R u7 Z1981 7),Z6915,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2949 121),Z7812,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3373,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z879,(R Z5082 u84 84),Z879,Z879⟩,⟨(R u126 Z1546 126),Z6058,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2235,(R Z7197 u80 80),Z2235,Z2235⟩⟩,⟨⟨(R Z295 u69 69),Z3570,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1046,(R (R Z5270 u48 48) u112 112),Z1046,Z1046⟩,⟨Z1730,Z6434,Z1730,Z1730⟩,⟨(R u57 Z2512 57),(R Z7403 u80 80),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u76 Z470 76),Z3778,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1193,(R Z5506 u120 120),Z1193,Z1193⟩,⟨(R u100 Z1870 100),(R Z6782 u80 80),(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨Z2684,Z7627,Z2684,Z2684⟩⟩,⟨⟨(R Z651 u69 69),Z4566,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1375,Z5777,Z1375,Z1375⟩,⟨Z2030,Z6957,Z2030,Z2030⟩,(R u57 Z3020 57)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3422,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z916 u84 84),(R Z5118 u84 84),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R u127 Z1583 127),Z6142,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u100 Z2276 100),Z7236,(R u100 Z2276 100),(R u100 Z2276 100)⟩⟩,⟨⟨(R u71 Z327 71),Z3613,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1076,(R Z5324 u120 120),Z1076,Z1076⟩,⟨(R u100 Z1752 100),Z6518,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2576,Z7490,Z2576,Z2576⟩⟩,⟨⟨Z512,Z3823,Z512,Z512⟩,⟨(R u57 Z1239 57),Z5575,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z1919 u69 69),Z6832,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2755,Z7691,Z2755,Z2755⟩⟩,⟨⟨(R Z699 u80 80),(R Z4912 u84 84),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1395,(R Z5814 u120 120),Z1395,Z1395⟩,⟨(R u121 Z2121 121),Z7004,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3071⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3470,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z966 u84 84),(R Z5163 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1614,Z6238,Z1614,Z1614⟩,⟨Z2332,Z7281,Z2332,Z2332⟩⟩,⟨⟨(R u7 Z343 7),Z3670,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1114,(R (R Z5397 u48 48) u112 112),Z1114,Z1114⟩,⟨(R u100 Z1792 100),Z6602,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2610,Z7519,Z2610,Z2610⟩⟩,⟨⟨(R u76 Z576 76),Z3868,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z5633 u48 48) u112 112),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z1956,Z6890,Z1956,Z1956⟩,⟨(R u127 (R u119 Z2866 119) 127),Z7750,(R u127 (R u119 Z2866 119) 127),(R u127 (R u119 Z2866 119) 127)⟩⟩,⟨⟨(R u7 Z725 7),(R Z5026 u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u76 Z1430 76),(R (R Z5845 u48 48) u112 112),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2167,Z7066,Z2167,Z2167⟩,(R u126 Z3207 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3327,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z845 65),(R Z5064 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1497 u125 125),Z5994,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2210,Z7159,Z2210,Z2210⟩⟩,⟨⟨Z268,Z3534,Z268,Z268⟩,⟨Z987,Z5203,Z987,Z987⟩,⟨(R u65 Z1689 65),Z6378,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2426 u48 48) u63 63),Z7348,(R (R Z2426 u48 48) u63 63),(R (R Z2426 u48 48) u63 63)⟩⟩,⟨⟨(R u65 Z430 65),Z3737,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1161 71),Z5476,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u100 Z1858 100),Z6720,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u119 Z2658 119),Z7590,(R u119 Z2658 119),(R u119 Z2658 119)⟩⟩,⟨⟨Z628,Z4290,Z628,Z628⟩,⟨Z1353,(R Z5750 u120 120),Z1353,Z1353⟩,⟨(R u7 Z1992 7),Z6922,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2955 121),Z7827,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3380,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z895,(R Z5088 u84 84),Z895,Z895⟩,⟨Z1555,Z6074,Z1555,Z1555⟩,⟨Z2239,Z7204,Z2239,Z2239⟩⟩,⟨⟨(R u7 Z305 7),Z3579,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1053,(R (R Z5285 u48 48) u112 112),Z1053,Z1053⟩,⟨(R Z1735 u36 36),Z6458,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u121 Z2535 121),(R Z7412 u80 80),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u76 Z478 76),Z3784,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1203,Z5540,Z1203,Z1203⟩,⟨Z1879,Z6796,Z1879,Z1879⟩,⟨Z2694,Z7639,Z2694,Z2694⟩⟩,⟨⟨Z657,Z4602,Z657,Z657⟩,⟨Z1379,(R (R Z5789 u48 48) u112 112),Z1379,Z1379⟩,⟨(R (R Z2056 u36 36) u48 48),Z6976,(R (R Z2056 u36 36) u48 48),(R (R Z2056 u36 36) u48 48)⟩,(R u57 Z3033 57)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3428,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z926,(R Z5122 u84 84),Z926,Z926⟩,⟨(R u127 Z1588 127),(R Z6174 u80 80),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u100 (R u76 Z2283 76) 100),Z7246,(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩⟩,⟨⟨(R u71 Z331 71),Z3635,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1088,Z5342,Z1088,Z1088⟩,⟨Z1756,Z6538,Z1756,Z1756⟩,⟨(R (R Z2585 u54 54) u58 58),Z7496,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R Z518 u12 12),Z3835,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u57 Z1250 57),Z5598,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z1923 u69 69),Z6844,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R Z2770 u125 125),Z7713,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z703,(R (R Z4918 u84 84) u120 120),Z703,Z703⟩,⟨Z1401,(R (R (R Z5820 u48 48) u112 112) u120 120),Z1401,Z1401⟩,⟨(R u121 Z2128 121),Z7023,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3091⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3489,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z971,(R (R (R Z5173 u48 48) u84 84) u112 112),Z971,Z971⟩,⟨Z1633,(R Z6298 u80 80),Z1633,Z1633⟩,⟨(R Z2342 u125 125),Z7287,(R Z2342 u125 125),(R Z2342 u125 125)⟩⟩,⟨⟨(R u71 Z364 71),Z3691,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1119,(R Z5405 u120 120),Z1119,Z1119⟩,⟨(R u100 Z1797 100),Z6622,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2616,Z7557,Z2616,Z2616⟩⟩,⟨⟨(R u76 Z586 76),(R Z3903 u84 84),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1316,Z5641,Z1316,Z1316⟩,⟨Z1963,Z6894,Z1963,Z1963⟩,⟨(R u64 Z2895 64),Z7759,(R u64 Z2895 64),(R u64 Z2895 64)⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5036 u48 48) u112 112),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u76 Z1439 76),(R Z5854 u120 120),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2177,(R Z7075 u80 80),Z2177,Z2177⟩,(R u127 (R u119 Z3254 119) 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3341,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z853 65),(R Z5069 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u126 Z1533 126),Z6010,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2222,Z7179,Z2222,Z2222⟩⟩,⟨⟨Z287,Z3548,Z287,Z287⟩,⟨Z992,Z5220,Z992,Z992⟩,⟨(R u65 Z1698 65),Z6394,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2440,Z7381,Z2440,Z2440⟩⟩,⟨⟨Z450,Z3752,Z450,Z450⟩,⟨(R u71 Z1169 71),(R (R Z5488 u48 48) u112 112),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u100 Z1862 100),Z6750,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2668,Z7594,Z2668,Z2668⟩⟩,⟨⟨Z635,(R (R Z4394 u48 48) u112 112),Z635,Z635⟩,⟨Z1364,Z5762,Z1364,Z1364⟩,⟨(R u71 Z2012 71),(R Z6933 u80 80),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2962 121),Z7844,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩⟩,⟨⟨⟨Z35,Z3386,Z35,Z35⟩,⟨Z908,(R Z5097 u84 84),Z908,Z908⟩,⟨(R Z1575 u63 63),Z6094,(R Z1575 u63 63),(R Z1575 u63 63)⟩,⟨Z2245,Z7217,Z2245,Z2245⟩⟩,⟨⟨(R u7 Z314 7),Z3593,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1060,(R (R Z5296 u48 48) u112 112),Z1060,Z1060⟩,⟨(R u100 Z1740 100),Z6482,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u121 Z2544 121),(R Z7442 u80 80),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u76 Z482 76),Z3795,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1222,(R (R Z5552 u48 48) u112 112),Z1222,Z1222⟩,⟨Z1898,Z6807,Z1898,Z1898⟩,⟨(R (R Z2714 u84 84) u120 120),Z7671,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4655 u48 48) u112 112),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1387,(R (R Z5796 u48 48) u112 112),Z1387,Z1387⟩,⟨Z2083,Z6988,Z2083,Z2083⟩,(R u121 Z3047 121)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3445,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z940,(R Z5148 u84 84),Z940,Z940⟩,⟨(R u127 Z1594 127),Z6190,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2310,Z7259,Z2310,Z2310⟩⟩,⟨⟨(R u7 Z335 7),Z3644,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1103,Z5350,Z1103,Z1103⟩,⟨Z1765,Z6554,Z1765,Z1765⟩,⟨Z2592,Z7508,Z2592,Z2592⟩⟩,⟨⟨(R u76 Z525 76),Z3841,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u121 Z1271 121),(R (R Z5610 u48 48) u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z1931,Z6878,Z1931,Z1931⟩,⟨(R u126 Z2815 126),Z7725,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4959 u48 48) u112 112),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1409,Z5830,Z1409,Z1409⟩,⟨Z2140,Z7046,Z2140,Z2140⟩,(R Z3118 u128 128)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3501,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z975,(R Z5178 u84 84),Z975,Z975⟩,⟨(R Z1654 u128 128),(R Z6318 u80 80),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R Z2347 u125 125),(R Z7294 u80 80),(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨(R Z386 u80 80),Z3707,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1125,(R Z5415 u120 120),Z1125,Z1125⟩,⟨(R u100 Z1846 100),Z6646,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R Z2639 u55 55),Z7568,(R Z2639 u55 55),(R Z2639 u55 55)⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R Z4150 u84 84),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨Z1328,Z5715,Z1328,Z1328⟩,⟨Z1969,Z6898,Z1969,Z1969⟩,⟨(R (R Z2901 u54 54) u55 55),Z7766,(R (R Z2901 u54 54) u55 55),(R (R Z2901 u54 54) u55 55)⟩⟩,⟨⟨Z761,Z5042,Z761,Z761⟩,⟨Z1461,(R Z5866 u120 120),Z1461,Z1461⟩,⟨Z2186,Z7096,Z2186,Z2186⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3355,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z864,(R Z5075 u84 84),Z864,Z864⟩,⟨(R u126 Z1541 126),Z6030,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2230,Z7186,Z2230,Z2230⟩⟩,⟨⟨Z291,Z3564,Z291,Z291⟩,⟨Z1023,Z5245,Z1023,Z1023⟩,⟨(R u65 Z1704 65),Z6418,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u127 Z2446 127),Z7390,(R u127 Z2446 127),(R u127 Z2446 127)⟩⟩,⟨⟨(R Z462 u12 12),Z3757,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u119 (R u71 Z1175 71) 119),(R (R Z5492 u48 48) u112 112),(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,⟨(R u100 Z1866 100),Z6761,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2675,Z7615,Z2675,Z2675⟩⟩,⟨⟨(R Z646 u69 69),(R (R Z4442 u48 48) u112 112),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1370,(R (R Z5770 u48 48) u112 112),Z1370,Z1370⟩,⟨(R u119 (R u71 Z2019 71) 119),Z6948,(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3413,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z912 u84 84),(R (R Z5112 u84 84) u120 120),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R Z1579 u63 63),Z6122,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R (R Z2268 u12 12) u36 36) u48 48),Z7228,(R (R (R Z2268 u12 12) u36 36) u48 48),(R (R (R Z2268 u12 12) u36 36) u48 48)⟩⟩,⟨⟨(R u71 Z319 71),Z3606,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1072 u69 69),(R Z5310 u120 120),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z1746,Z6502,Z1746,Z1746⟩,⟨(R u121 Z2551 121),(R Z7470 u80 80),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z486,Z3803,Z486,Z486⟩,⟨(R Z1232 u120 120),(R (R Z5567 u48 48) u112 112),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z1903,Z6814,Z1903,Z1903⟩,⟨(R (R (R Z2741 u54 54) u55 55) u61 61),Z7680,(R (R (R Z2741 u54 54) u55 55) u61 61),(R (R (R Z2741 u54 54) u55 55) u61 61)⟩⟩,⟨⟨Z686,(R (R Z4666 u48 48) u112 112),Z686,Z686⟩,⟨Z1391,(R Z5804 u120 120),Z1391,Z1391⟩,⟨(R u121 Z2112 121),Z6996,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3451,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z954,(R Z5155 u84 84),Z954,Z954⟩,⟨Z1600,Z6214,Z1600,Z1600⟩,⟨(R (R Z2320 u46 46) u61 61),Z7267,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩⟩,⟨⟨(R u7 Z339 7),Z3651,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1107,Z5380,Z1107,Z1107⟩,⟨(R Z1788 u36 36),Z6574,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2602,Z7515,Z2602,Z2602⟩⟩,⟨⟨Z535,Z3861,Z535,Z535⟩,⟨(R u121 Z1279 121),(R (R Z5625 u48 48) u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z1952,(R Z6886 u80 80),Z1952,Z1952⟩,⟨(R u127 (R u119 Z2862 119) 127),Z7742,(R u127 (R u119 Z2862 119) 127),(R u127 (R u119 Z2862 119) 127)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4984 u48 48) u112 112),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u76 Z1423 76),(R (R (R Z5840 u48 48) u112 112) u120 120),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R (R Z2159 u46 46) u58 58),Z7054,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R Z3123 u128 128)⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z3512,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨Z979,(R Z5185 u84 84),Z979,Z979⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z6342 u80 80),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u126 Z2391 126),Z7307,(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨(R u1 Z398 1),Z3715,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1129,Z5434,Z1129,Z1129⟩,⟨(R u100 Z1850 100),Z6674,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u119 Z2645 119),Z7580,(R u119 Z2645 119),(R u119 Z2645 119)⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R Z4170 u84 84),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨Z1338,(R (R Z5732 u48 48) u112 112),Z1338,Z1338⟩,⟨Z1974,Z6906,Z1974,Z1974⟩,⟨(R u57 Z2945 57),Z7783,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R Z783 u12 12) u48 48),Z5049,(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨Z1475,Z5962,Z1475,Z1475⟩,⟨Z2194,Z7126,Z2194,Z2194⟩,(R u64 (R (R Z3289 u48 48) u63 63) 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3323,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u1 Z823 1),(R Z5060 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1490,Z5982,Z1490,Z1490⟩,⟨Z2206,Z7153,Z2206,Z2206⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3525,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z984,Z5198,Z984,Z984⟩,⟨(R u1 Z1669 1),Z6366,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R (R Z2422 u48 48) u63 63),Z7330,(R (R Z2422 u48 48) u63 63),(R (R Z2422 u48 48) u63 63)⟩⟩,⟨⟨(R u65 Z424 65),Z3729,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1143 7),(R (R Z5466 u48 48) u112 112),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u100 Z1855 100),Z6713,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u119 Z2652 119),Z7586,(R u119 Z2652 119),(R u119 Z2652 119)⟩⟩,⟨⟨Z621,Z4274,Z621,Z621⟩,⟨Z1347,(R Z5744 u120 120),Z1347,Z1347⟩,⟨(R u7 Z1984 7),Z6918,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2951 121),Z7821,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3375,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z882,(R Z5083 u84 84),Z882,Z882⟩,⟨Z1547,Z6062,Z1547,Z1547⟩,⟨Z2236,(R Z7200 u80 80),Z2236,Z2236⟩⟩,⟨⟨(R Z296 u69 69),Z3572,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1047,Z5275,Z1047,Z1047⟩,⟨Z1732,Z6438,Z1732,Z1732⟩,⟨(R u57 Z2518 57),(R Z7405 u80 80),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z472,Z3780,Z472,Z472⟩,⟨Z1195,Z5511,Z1195,Z1195⟩,⟨Z1871,Z6793,Z1871,Z1871⟩,⟨(R Z2689 u36 36),Z7628,(R Z2689 u36 36),(R Z2689 u36 36)⟩⟩,⟨⟨Z652,(R Z4578 u120 120),Z652,Z652⟩,⟨Z1376,(R Z5780 u120 120),Z1376,Z1376⟩,⟨(R (R Z2052 u36 36) u48 48),Z6959,(R (R Z2052 u36 36) u48 48),(R (R Z2052 u36 36) u48 48)⟩,(R u57 Z3021 57)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3424,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z917,(R Z5119 u84 84),Z917,Z917⟩,⟨Z1584,Z6150,Z1584,Z1584⟩,⟨(R u100 (R u76 Z2277 76) 100),Z7241,(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩⟩,⟨⟨(R u71 Z328 71),Z3620,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1077,Z5325,Z1077,Z1077⟩,⟨(R u100 Z1753 100),Z6522,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R (R Z2581 u54 54) u58 58),Z7491,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R Z514 u12 12),Z3827,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u57 Z1242 57),(R Z5578 u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z1920 u69 69),Z6835,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u119 Z2757 119),Z7692,(R u119 Z2757 119),(R u119 Z2757 119)⟩⟩,⟨⟨(R Z700 u80 80),(R (R (R Z4914 u48 48) u84 84) u112 112),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1396,(R (R Z5817 u48 48) u112 112),Z1396,Z1396⟩,⟨(R u121 Z2123 121),Z7017,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u64 Z3088 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3471,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z967 u84 84),(R (R (R Z5165 u48 48) u84 84) u112 112),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u64 Z1616 64),Z6262,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2334,Z7283,Z2334,Z2334⟩⟩,⟨⟨(R u7 Z344 7),Z3671,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1115,(R (R Z5399 u48 48) u112 112),Z1115,Z1115⟩,⟨(R u100 Z1793 100),Z6610,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2611,Z7520,Z2611,Z2611⟩⟩,⟨⟨(R u76 Z580 76),Z3875,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R Z5634 u48 48) u112 112),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z1957,Z6891,Z1957,Z1957⟩,⟨(R u127 (R u119 Z2868 119) 127),Z7752,(R u127 (R u119 Z2868 119) 127),(R u127 (R u119 Z2868 119) 127)⟩⟩,⟨⟨(R u71 Z742 71),Z5027,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u76 Z1432 76),(R (R (R Z5847 u48 48) u112 112) u120 120),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2169,(R Z7068 u80 80),Z2169,Z2169⟩,(R u126 Z3208 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3328,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z847 65),(R (R (R Z5066 u48 48) u84 84) u112 112),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1498 u125 125),Z5998,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2216,Z7165,Z2216,Z2216⟩⟩,⟨⟨Z269,Z3545,Z269,Z269⟩,⟨Z988,(R Z5205 u120 120),Z988,Z988⟩,⟨(R u65 Z1692 65),Z6382,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2427 u63 63),Z7360,(R Z2427 u63 63),(R Z2427 u63 63)⟩⟩,⟨⟨(R u65 Z431 65),Z3738,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1163 71),(R Z5478 u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u100 Z1859 100),Z6734,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2663,Z7591,Z2663,Z2663⟩⟩,⟨⟨Z629,(R Z4302 u120 120),Z629,Z629⟩,⟨Z1358,(R (R Z5754 u48 48) u112 112),Z1358,Z1358⟩,⟨(R u7 Z1995 7),Z6925,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2956 121),Z7835,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3382,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z897,(R Z5089 u84 84),Z897,Z897⟩,⟨Z1558,Z6078,Z1558,Z1558⟩,⟨Z2240,Z7207,Z2240,Z2240⟩⟩,⟨⟨(R u7 Z306 7),Z3586,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1054,(R (R Z5292 u48 48) u112 112),Z1054,Z1054⟩,⟨(R Z1736 u36 36),Z6462,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u121 Z2538 121),(R Z7413 u80 80),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u76 Z479 76),Z3786,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1205,(R (R Z5544 u48 48) u112 112),Z1205,Z1205⟩,⟨Z1893,Z6799,Z1893,Z1893⟩,⟨(R u100 Z2695 100),Z7641,(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨Z663,(R Z4610 u120 120),Z663,Z663⟩,⟨Z1381,Z5790,Z1381,Z1381⟩,⟨(R u100 Z2057 100),Z6978,(R u100 Z2057 100),(R u100 Z2057 100)⟩,(R u57 Z3034 57)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3430,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z932,(R (R Z5124 u84 84) u120 120),Z932,Z932⟩,⟨(R u127 Z1589 127),Z6178,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u76 Z2284 76),Z7252,(R u76 Z2284 76),(R u76 Z2284 76)⟩⟩,⟨⟨(R u71 Z332 71),Z3637,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5345 u48 48) u112 112),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1757,Z6542,Z1757,Z1757⟩,⟨(R (R Z2586 u54 54) u58 58),Z7497,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨Z519,Z3837,Z519,Z519⟩,⟨(R u121 Z1265 121),(R (R Z5601 u48 48) u112 112),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z1924,Z6846,Z1924,Z1924⟩,⟨(R u126 Z2803 126),Z7715,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R Z704 u80 80),(R Z4919 u84 84),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1403,(R (R Z5821 u48 48) u112 112),Z1403,Z1403⟩,⟨Z2131,Z7027,Z2131,Z2131⟩,(R Z3095 u58 58)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3495,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z972,(R (R (R Z5174 u48 48) u84 84) u112 112),Z972,Z972⟩,⟨Z1634,(R Z6302 u80 80),Z1634,Z1634⟩,⟨(R Z2344 u125 125),Z7288,(R Z2344 u125 125),(R Z2344 u125 125)⟩⟩,⟨⟨(R u71 Z366 71),Z3692,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1121,Z5406,Z1121,Z1121⟩,⟨(R u100 Z1799 100),Z6634,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2623,Z7559,Z2623,Z2623⟩⟩,⟨⟨(R u76 Z587 76),(R Z4126 u84 84),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1317,(R Z5644 u120 120),Z1317,Z1317⟩,⟨Z1965,Z6895,Z1965,Z1965⟩,⟨(R u64 Z2896 64),Z7761,(R u64 Z2896 64),(R u64 Z2896 64)⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5037 u48 48) u112 112),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1442 u84 84),Z5855,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2180,Z7082,Z2180,Z2180⟩,(R u127 (R u119 Z3255 119) 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3351,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z854 65),(R (R Z5070 u84 84) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u126 Z1535 126),Z6014,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2225,Z7181,Z2225,Z2225⟩⟩,⟨⟨Z288,Z3550,Z288,Z288⟩,⟨Z994,(R Z5232 u120 120),Z994,Z994⟩,⟨(R u65 Z1700 65),Z6402,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u127 Z2441 127),Z7383,(R u127 Z2441 127),(R u127 Z2441 127)⟩⟩,⟨⟨Z459,Z3753,Z459,Z459⟩,⟨(R u119 (R u71 Z1171 71) 119),(R (R Z5489 u48 48) u112 112),(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,⟨(R u100 Z1863 100),Z6751,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2670,Z7595,Z2670,Z2670⟩⟩,⟨⟨Z637,Z4430,Z637,Z637⟩,⟨Z1365,Z5766,Z1365,Z1365⟩,⟨(R u119 (R u71 Z2013 71) 119),(R Z6936 u80 80),(R u119 (R u71 Z2013 71) 119),(R u119 (R u71 Z2013 71) 119)⟩,⟨(R u121 Z2963 121),Z7849,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3388,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z909,(R Z5100 u84 84),Z909,Z909⟩,⟨(R Z1576 u63 63),Z6102,(R Z1576 u63 63),(R Z1576 u63 63)⟩,⟨(R (R (R Z2264 u12 12) u36 36) u48 48),Z7224,(R (R (R Z2264 u12 12) u36 36) u48 48),(R (R (R Z2264 u12 12) u36 36) u48 48)⟩⟩,⟨⟨(R u7 Z315 7),Z3594,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1064,(R Z5300 u120 120),Z1064,Z1064⟩,⟨(R u100 Z1741 100),Z6486,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u121 Z2547 121),(R Z7451 u80 80),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z483,Z3799,Z483,Z483⟩,⟨(R Z1229 u84 84),(R (R Z5559 u48 48) u112 112),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z1899,Z6808,Z1899,Z1899⟩,⟨Z2719,Z7673,Z2719,Z2719⟩⟩,⟨⟨Z683,(R (R (R Z4661 u48 48) u112 112) u120 120),Z683,Z683⟩,⟨Z1388,(R (R Z5798 u48 48) u112 112),Z1388,Z1388⟩,⟨(R u57 Z2086 57),Z6990,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z3048 121)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3446,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z941,(R (R (R Z5150 u48 48) u84 84) u112 112),Z941,Z941⟩,⟨(R u127 Z1595 127),Z6194,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2313,Z7260,Z2313,Z2313⟩⟩,⟨⟨(R u7 Z336 7),Z3645,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1104,Z5371,Z1104,Z1104⟩,⟨Z1779,Z6558,Z1779,Z1779⟩,⟨Z2596,Z7510,Z2596,Z2596⟩⟩,⟨⟨(R u76 Z526 76),Z3854,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u121 Z1274 121),Z5615,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z1937,Z6879,Z1937,Z1937⟩,⟨(R u126 Z2816 126),Z7727,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z713 7),Z4964,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1412,(R Z5835 u120 120),Z1412,Z1412⟩,⟨Z2145,Z7047,Z2145,Z2145⟩,(R Z3119 u128 128)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3503,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z976,(R (R Z5180 u84 84) u120 120),Z976,Z976⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z6322 u80 80),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u126 Z2380 126),(R Z7297 u80 80),(R u126 Z2380 126),(R u126 Z2380 126)⟩⟩,⟨⟨Z387,Z3708,Z387,Z387⟩,⟨Z1126,(R (R Z5424 u48 48) u112 112),Z1126,Z1126⟩,⟨(R u100 Z1847 100),Z6654,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u119 Z2640 119),Z7574,(R u119 Z2640 119),(R u119 Z2640 119)⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R Z4154 u84 84),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨Z1331,(R (R Z5718 u48 48) u112 112),Z1331,Z1331⟩,⟨Z1971,Z6899,Z1971,Z1971⟩,⟨(R u57 Z2939 57),Z7777,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z779 u12 12),Z5043,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5869 u120 120),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2187,Z7097,Z2187,Z2187⟩,(R u64 (R u62 Z3275 62) 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3357,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z873,(R Z5077 u84 84),Z873,Z873⟩,⟨(R u126 Z1542 126),Z6046,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2232,(R Z7190 u80 80),Z2232,Z2232⟩⟩,⟨⟨Z292,Z3566,Z292,Z292⟩,⟨Z1032,(R Z5265 u120 120),Z1032,Z1032⟩,⟨Z1706,Z6422,Z1706,Z1706⟩,⟨(R Z2449 u112 112),Z7393,(R Z2449 u112 112),(R Z2449 u112 112)⟩⟩,⟨⟨(R Z464 u12 12),Z3763,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1182,Z5497,Z1182,Z1182⟩,⟨(R u100 Z1867 100),Z6765,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2677,Z7616,Z2677,Z2677⟩⟩,⟨⟨(R Z647 u69 69),(R (R Z4443 u48 48) u112 112),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1372,(R (R (R Z5771 u48 48) u112 112) u120 120),Z1372,Z1372⟩,⟨(R u71 Z2021 71),Z6951,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3415,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z913 u84 84),(R Z5113 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1580,Z6126,Z1580,Z1580⟩,⟨(R u100 Z2270 100),Z7231,(R u100 Z2270 100),(R u100 Z2270 100)⟩⟩,⟨⟨(R u71 Z320 71),Z3609,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1073 u69 69),Z5314,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u100 Z1749 100),Z6506,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2556,(R Z7472 u80 80),Z2556,Z2556⟩⟩,⟨⟨Z491,Z3805,Z491,Z491⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5568 u48 48) u112 112),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z1905,Z6816,Z1905,Z1905⟩,⟨(R (R (R Z2743 u54 54) u55 55) u61 61),Z7683,(R (R (R Z2743 u54 54) u55 55) u61 61),(R (R (R Z2743 u54 54) u55 55) u61 61)⟩⟩,⟨⟨Z687,(R (R Z4667 u48 48) u112 112),Z687,Z687⟩,⟨Z1392,Z5805,Z1392,Z1392⟩,⟨(R u121 Z2115 121),Z6997,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u121 Z3058 121)⟩⟩,⟨⟨⟨Z88,Z3454,Z88,Z88⟩,⟨Z958,(R (R (R Z5158 u48 48) u84 84) u112 112),Z958,Z958⟩,⟨Z1606,Z6218,Z1606,Z1606⟩,⟨Z2323,Z7273,Z2323,Z2323⟩⟩,⟨⟨(R u7 Z340 7),Z3661,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1108,(R (R Z5383 u48 48) u112 112),Z1108,Z1108⟩,⟨(R Z1789 u36 36),Z6582,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2605,Z7516,Z2605,Z2605⟩⟩,⟨⟨Z545,Z3863,Z545,Z545⟩,⟨(R u121 Z1280 121),Z5626,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z1953,Z6887,Z1953,Z1953⟩,⟨(R u119 Z2863 119),Z7743,(R u119 Z2863 119),(R u119 Z2863 119)⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5014 u48 48) u112 112),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1424,(R (R Z5841 u48 48) u112 112),Z1424,Z1424⟩,⟨(R (R Z2161 u46 46) u58 58),Z7055,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R u126 Z3204 126)⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z3517,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨Z980,(R Z5188 u84 84),Z980,Z980⟩,⟨Z1659,Z6350,Z1659,Z1659⟩,⟨(R u126 Z2393 126),Z7309,(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨(R u65 Z415 65),Z3722,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1132 7),Z5435,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u100 Z1851 100),Z6682,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u119 Z2646 119),Z7581,(R u119 Z2646 119),(R u119 Z2646 119)⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),Z4190,(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨Z1339,(R (R Z5734 u48 48) u112 112),Z1339,Z1339⟩,⟨Z1975,Z6909,Z1975,Z1975⟩,⟨(R u57 Z2946 57),Z7787,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R Z784 u12 12) u48 48),Z5052,(R (R Z784 u12 12) u48 48),(R (R Z784 u12 12) u48 48)⟩,⟨Z1481,Z5966,Z1481,Z1481⟩,⟨Z2196,Z7135,Z2196,Z2196⟩,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3324,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z840 65),(R Z5062 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1495 u125 125),Z5986,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2207,Z7156,Z2207,Z2207⟩⟩,⟨⟨Z247,Z3527,Z247,Z247⟩,⟨Z985,Z5199,Z985,Z985⟩,⟨(R u1 Z1672 1),Z6370,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2423 u48 48),Z7333,(R Z2423 u48 48),(R Z2423 u48 48)⟩⟩,⟨⟨(R u65 Z427 65),Z3732,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1146 7),Z5471,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u100 Z1856 100),Z6717,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u119 Z2656 119),Z7588,(R u119 Z2656 119),(R u119 Z2656 119)⟩⟩,⟨⟨Z625,Z4278,Z625,Z625⟩,⟨Z1349,Z5745,Z1349,Z1349⟩,⟨(R u7 Z1986 7),Z6919,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2952 121),Z7824,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3376,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z885,(R (R Z5085 u84 84) u120 120),Z885,Z885⟩,⟨Z1553,Z6066,Z1553,Z1553⟩,⟨Z2237,Z7202,Z2237,Z2237⟩⟩,⟨⟨(R Z297 u69 69),Z3574,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1049,(R (R Z5278 u48 48) u112 112),Z1049,Z1049⟩,⟨(R Z1733 u36 36),Z6442,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u57 Z2521 57),(R Z7406 u80 80),(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨Z476,Z3782,Z476,Z476⟩,⟨Z1197,(R (R Z5514 u48 48) u112 112),Z1197,Z1197⟩,⟨Z1873,Z6794,Z1873,Z1873⟩,⟨(R Z2690 u36 36),Z7630,(R Z2690 u36 36),(R Z2690 u36 36)⟩⟩,⟨⟨Z653,(R (R Z4595 u48 48) u112 112),Z653,Z653⟩,⟨Z1377,Z5781,Z1377,Z1377⟩,⟨(R Z2053 u36 36),Z6961,(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R u57 Z3022 57)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3425,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z922,(R (R (R Z5120 u48 48) u84 84) u112 112),Z922,Z922⟩,⟨Z1585,Z6154,Z1585,Z1585⟩,⟨(R u76 Z2278 76),Z7243,(R u76 Z2278 76),(R u76 Z2278 76)⟩⟩,⟨⟨(R u71 Z329 71),Z3632,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1079,Z5338,Z1079,Z1079⟩,⟨(R u100 Z1754 100),Z6526,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R (R Z2582 u54 54) u58 58),Z7494,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R Z515 u12 12),Z3830,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u57 Z1244 57),Z5579,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z1921 u69 69),Z6836,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R u119 Z2758 119),Z7695,(R u119 Z2758 119),(R u119 Z2758 119)⟩⟩,⟨⟨(R Z701 u80 80),(R Z4915 u84 84),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1398,(R (R Z5818 u48 48) u112 112),Z1398,Z1398⟩,⟨(R u121 Z2125 121),Z7020,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u64 Z3089 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3472,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z968 u84 84),(R Z5170 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1623,Z6286,Z1623,Z1623⟩,⟨Z2336,Z7284,Z2336,Z2336⟩⟩,⟨⟨(R u71 Z361 71),Z3689,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1116,(R (R (R Z5400 u48 48) u112 112) u120 120),Z1116,Z1116⟩,⟨(R u100 Z1794 100),Z6614,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2612,Z7527,Z2612,Z2612⟩⟩,⟨⟨(R u76 Z581 76),Z3881,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R (R Z5635 u48 48) u112 112) u120 120),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z1959,Z6892,Z1959,Z1959⟩,⟨(R u127 (R u119 Z2869 119) 127),Z7754,(R u127 (R u119 Z2869 119) 127),(R u127 (R u119 Z2869 119) 127)⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5029 u48 48) u112 112),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1433,(R (R Z5848 u48 48) u112 112),Z1433,Z1433⟩,⟨Z2171,(R Z7069 u80 80),Z2171,Z2171⟩,(R u126 Z3209 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3337,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z849 65),(R Z5067 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1499 u125 125),Z6002,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2219,Z7168,Z2219,Z2219⟩⟩,⟨⟨Z270,Z3546,Z270,Z270⟩,⟨Z989,Z5206,Z989,Z989⟩,⟨(R u65 Z1694 65),Z6386,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2438,Z7365,Z2438,Z2438⟩⟩,⟨⟨Z436,Z3739,Z436,Z436⟩,⟨(R u119 (R u71 Z1165 71) 119),Z5479,(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,⟨(R u100 Z1860 100),Z6735,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2666,Z7592,Z2666,Z2666⟩⟩,⟨⟨Z631,Z4334,Z631,Z631⟩,⟨Z1359,Z5759,Z1359,Z1359⟩,⟨(R u71 Z2007 71),Z6927,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2957 121),Z7838,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3384,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z899,(R (R (R Z5095 u48 48) u84 84) u112 112),Z899,Z899⟩,⟨Z1564,Z6082,Z1564,Z1564⟩,⟨Z2241,Z7210,Z2241,Z2241⟩⟩,⟨⟨(R u7 Z308 7),Z3589,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1056,(R (R Z5294 u48 48) u112 112),Z1056,Z1056⟩,⟨(R Z1738 u36 36),Z6466,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R u121 Z2541 121),(R Z7418 u80 80),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u76 Z480 76),Z3789,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1207,Z5545,Z1207,Z1207⟩,⟨Z1894,Z6802,Z1894,Z1894⟩,⟨(R u100 Z2700 100),Z7650,(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4650 u48 48) u112 112),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1384,(R Z5793 u120 120),Z1384,Z1384⟩,⟨(R u100 Z2069 100),Z6980,(R u100 Z2069 100),(R u100 Z2069 100)⟩,(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3441,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z935,(R Z5125 u84 84),Z935,Z935⟩,⟨Z1590,Z6182,Z1590,Z1590⟩,⟨(R u100 (R u76 Z2288 76) 100),Z7255,(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3641,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5346,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1758,Z6546,Z1758,Z1758⟩,⟨Z2589,Z7499,Z2589,Z2589⟩⟩,⟨⟨(R u76 Z522 76),Z3839,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u121 Z1268 121),(R Z5605 u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z1925,Z6866,Z1925,Z1925⟩,⟨(R u126 Z2806 126),Z7718,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z705,Z4935,Z705,Z705⟩,⟨Z1405,Z5823,Z1405,Z1405⟩,⟨Z2136,Z7029,Z2136,Z2136⟩,Z3106⟩⟩,⟨⟨⟨Z141,Z3498,Z141,Z141⟩,⟨Z973,(R (R (R (R Z5175 u48 48) u84 84) u112 112) u120 120),Z973,Z973⟩,⟨Z1637,(R Z6306 u80 80),Z1637,Z1637⟩,⟨(R Z2345 u125 125),Z7290,(R Z2345 u125 125),(R Z2345 u125 125)⟩⟩,⟨⟨(R u71 Z367 71),Z3694,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1123,(R Z5409 u120 120),Z1123,Z1123⟩,⟨Z1817,Z6638,Z1817,Z1817⟩,⟨(R Z2635 u55 55),Z7561,(R Z2635 u55 55),(R Z2635 u55 55)⟩⟩,⟨⟨(R u76 Z588 76),(R Z4130 u84 84),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1322,(R Z5650 u120 120),Z1322,Z1322⟩,⟨Z1966,Z6896,Z1966,Z1966⟩,⟨Z2897,Z7763,Z2897,Z2897⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5039 u48 48) u112 112) u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1447,Z5858,Z1447,Z1447⟩,⟨Z2183,Z7083,Z2183,Z2183⟩,(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3352,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z856 65),(R Z5071 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u126 Z1536 126),Z6018,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2226,Z7182,Z2226,Z2226⟩⟩,⟨⟨Z289,Z3551,Z289,Z289⟩,⟨Z995,Z5238,Z995,Z995⟩,⟨(R u65 Z1701 65),Z6406,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u127 Z2443 127),Z7384,(R u127 Z2443 127),(R u127 Z2443 127)⟩⟩,⟨⟨Z460,Z3754,Z460,Z460⟩,⟨(R u71 Z1172 71),(R (R Z5490 u48 48) u112 112),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u100 Z1864 100),Z6753,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2671,Z7603,Z2671,Z2671⟩⟩,⟨⟨Z641,Z4434,Z641,Z641⟩,⟨Z1368,(R (R Z5768 u48 48) u112 112),Z1368,Z1368⟩,⟨(R u71 Z2016 71),(R Z6939 u80 80),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3390,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z910,(R Z5106 u84 84),Z910,Z910⟩,⟨(R Z1577 u63 63),Z6114,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R (R Z2266 u12 12) u36 36),Z7225,(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩⟩,⟨⟨(R u7 Z316 7),Z3595,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1067,Z5301,Z1067,Z1067⟩,⟨Z1743,Z6494,Z1743,Z1743⟩,⟨(R u121 Z2548 121),(R Z7459 u80 80),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z484,Z3800,Z484,Z484⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5563 u120 120),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z1900,Z6811,Z1900,Z1900⟩,⟨Z2738,Z7674,Z2738,Z2738⟩⟩,⟨⟨Z684,(R (R (R Z4662 u48 48) u112 112) u120 120),Z684,Z684⟩,⟨Z1389,(R (R (R Z5799 u48 48) u112 112) u120 120),Z1389,Z1389⟩,⟨(R u57 Z2089 57),Z6993,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3447,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z942,(R Z5151 u84 84),Z942,Z942⟩,⟨(R u127 Z1597 127),Z6202,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7263,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩⟩,⟨⟨(R u7 Z337 7),Z3647,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1105,Z5373,Z1105,Z1105⟩,⟨Z1782,Z6562,Z1782,Z1782⟩,⟨Z2598,Z7512,Z2598,Z2598⟩⟩,⟨⟨(R u76 Z529 76),Z3858,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u121 Z1276 121),(R (R Z5618 u48 48) u112 112),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6884,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 Z2818 126),Z7728,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4972 u48 48) u112 112),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1415 u12 12),(R (R Z5838 u48 48) u112 112),(R Z1415 u12 12),(R Z1415 u12 12)⟩,⟨Z2151,Z7048,Z2151,Z2151⟩,(R Z3120 u128 128)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3505,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z977,(R Z5181 u84 84),Z977,Z977⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z6330 u80 80),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u126 Z2382 126),(R Z7298 u80 80),(R u126 Z2382 126),(R u126 Z2382 126)⟩⟩,⟨⟨(R u1 Z389 1),Z3710,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1127,(R Z5428 u120 120),Z1127,Z1127⟩,⟨(R u100 Z1848 100),Z6658,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2642,Z7576,Z2642,Z2642⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R (R (R Z4162 u48 48) u84 84) u112 112),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨Z1336,(R Z5722 u120 120),Z1336,Z1336⟩,⟨Z1972,Z6903,Z1972,Z1972⟩,⟨(R u57 Z2940 57),Z7780,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R Z780 u12 12) u48 48),Z5045,(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5954,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2188,Z7105,Z2188,Z2188⟩,(R u64 (R u62 Z3277 62) 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3359,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z875,(R Z5078 u84 84),Z875,Z875⟩,⟨(R u126 Z1544 126),Z6050,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2233,(R Z7191 u80 80),Z2233,Z2233⟩⟩,⟨⟨Z293,Z3568,Z293,Z293⟩,⟨Z1034,Z5266,Z1034,Z1034⟩,⟨Z1712,Z6426,Z1712,Z1712⟩,⟨Z2507,(R Z7398 u80 80),Z2507,Z2507⟩⟩,⟨⟨(R u76 Z467 76),Z3775,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1187,(R Z5500 u120 120),Z1187,Z1187⟩,⟨(R u100 Z1868 100),(R Z6779 u80 80),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2679,Z7623,Z2679,Z2679⟩⟩,⟨⟨(R Z649 u69 69),Z4446,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1373,(R (R Z5772 u48 48) u112 112),Z1373,Z1373⟩,⟨(R u119 (R u71 Z2022 71) 119),Z6953,(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩,(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3417,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z914 u84 84),(R Z5116 u84 84),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1581,Z6130,Z1581,Z1581⟩,⟨Z2271,Z7232,Z2271,Z2271⟩⟩,⟨⟨(R u71 Z321 71),Z3610,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1074 u69 69),Z5321,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u100 Z1750 100),Z6510,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2560,(R Z7481 u80 80),Z2560,Z2560⟩⟩,⟨⟨Z493,Z3806,Z493,Z493⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R (R Z5569 u48 48) u112 112) u120 120),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z1908,Z6818,Z1908,Z1908⟩,⟨(R (R Z2744 u54 54) u61 61),Z7689,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z695,(R Z4682 u120 120),Z695,Z695⟩,⟨Z1393,(R Z5808 u120 120),Z1393,Z1393⟩,⟨(R u121 Z2117 121),Z6999,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z3059 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3456,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z961,(R Z5159 u84 84),Z961,Z961⟩,⟨Z1611,Z6222,Z1611,Z1611⟩,⟨Z2325,Z7276,Z2325,Z2325⟩⟩,⟨⟨(R u7 Z341 7),Z3663,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1112,Z5388,Z1112,Z1112⟩,⟨(R Z1790 u36 36),Z6586,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2607,Z7517,Z2607,Z2607⟩⟩,⟨⟨(R u76 Z574 76),Z3864,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1282,Z5627,Z1282,Z1282⟩,⟨Z1954,Z6888,Z1954,Z1954⟩,⟨(R u119 Z2864 119),Z7744,(R u119 Z2864 119),(R u119 Z2864 119)⟩⟩,⟨⟨(R u7 Z722 7),Z5019,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u76 Z1426 76),(R (R Z5843 u48 48) u112 112),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R Z2162 u46 46) u58 58),Z7058,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,(R u126 Z3205 126)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3519,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z981,(R (R Z5190 u84 84) u120 120),Z981,Z981⟩,⟨(R u1 Z1663 1),Z6354,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2394 126),Z7312,(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨(R u65 Z418 65),Z3725,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1135 7),(R (R Z5436 u48 48) u112 112),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u100 Z1852 100),Z6690,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2647,Z7583,Z2647,Z2647⟩⟩,⟨⟨Z599,(R (R Z4226 u48 48) u112 112),Z599,Z599⟩,⟨Z1340,(R (R (R Z5735 u48 48) u112 112) u120 120),Z1340,Z1340⟩,⟨Z1976,Z6911,Z1976,Z1976⟩,⟨(R u57 Z2947 57),Z7789,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z811,(R Z5054 u120 120),Z811,Z811⟩,⟨Z1484,(R Z5970 u80 80),Z1484,Z1484⟩,⟨Z2198,Z7143,Z2198,Z2198⟩,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3326,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z843 65),(R Z5063 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1496 u125 125),Z5990,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2209,Z7158,Z2209,Z2209⟩⟩,⟨⟨Z267,Z3531,Z267,Z267⟩,⟨Z986,(R (R Z5201 u48 48) u112 112),Z986,Z986⟩,⟨(R u1 Z1675 1),Z6374,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2425 u48 48) u63 63),Z7341,(R (R Z2425 u48 48) u63 63),(R (R Z2425 u48 48) u63 63)⟩⟩,⟨⟨(R u65 Z428 65),Z3733,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1158 71),(R (R Z5474 u48 48) u112 112),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u100 Z1857 100),Z6719,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u119 Z2657 119),Z7589,(R u119 Z2657 119),(R u119 Z2657 119)⟩⟩,⟨⟨Z626,(R (R Z4286 u48 48) u112 112),Z626,Z626⟩,⟨Z1352,Z5748,Z1352,Z1352⟩,⟨(R u7 Z1990 7),Z6920,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2953 121),Z7825,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3378,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z887,(R Z5086 u84 84),Z887,Z887⟩,⟨Z1554,Z6070,Z1554,Z1554⟩,⟨Z2238,Z7203,Z2238,Z2238⟩⟩,⟨⟨(R Z298 u69 69),Z3575,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1051,(R Z5282 u120 120),Z1051,Z1051⟩,⟨(R Z1734 u36 36),Z6450,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u57 Z2522 57),(R Z7408 u80 80),(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u76 Z477 76),Z3783,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1200,Z5519,Z1200,Z1200⟩,⟨Z1874,Z6795,Z1874,Z1874⟩,⟨(R Z2691 u36 36),Z7633,(R Z2691 u36 36),(R Z2691 u36 36)⟩⟩,⟨⟨Z654,Z4598,Z654,Z654⟩,⟨Z1378,(R Z5786 u120 120),Z1378,Z1378⟩,⟨(R (R Z2055 u36 36) u48 48),Z6972,(R (R Z2055 u36 36) u48 48),(R (R Z2055 u36 36) u48 48)⟩,(R u57 Z3032 57)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3427,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z924,(R Z5121 u84 84),Z924,Z924⟩,⟨(R u127 Z1586 127),Z6162,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u100 Z2282 100),Z7245,(R u100 Z2282 100),(R u100 Z2282 100)⟩⟩,⟨⟨(R u71 Z330 71),Z3633,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1082,Z5341,Z1082,Z1082⟩,⟨Z1755,Z6534,Z1755,Z1755⟩,⟨(R Z2584 u58 58),Z7495,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R Z517 u12 12),Z3833,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u57 Z1248 57),(R Z5584 u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z1922 u69 69),Z6837,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u119 Z2761 119),Z7700,(R u119 Z2761 119),(R u119 Z2761 119)⟩⟩,⟨⟨(R Z702 u80 80),(R Z4916 u84 84),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1399,(R (R Z5819 u48 48) u112 112),Z1399,Z1399⟩,⟨(R u121 Z2126 121),Z7022,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u64 Z3090 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3475,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z969,(R (R (R Z5172 u48 48) u84 84) u112 112),Z969,Z969⟩,⟨(R u64 Z1626 64),(R Z6294 u80 80),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2339,Z7285,Z2339,Z2339⟩⟩,⟨⟨(R u71 Z363 71),Z3690,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1118,(R (R Z5401 u48 48) u112 112),Z1118,Z1118⟩,⟨(R u100 Z1796 100),Z6618,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2613,Z7529,Z2613,Z2613⟩⟩,⟨⟨(R u76 Z582 76),Z3892,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R (R Z1314 u30 30) u58 58),(R (R Z5636 u48 48) u112 112),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z1960,Z6893,Z1960,Z1960⟩,⟨(R (R u119 Z2874 119) u120 120),Z7757,(R (R u119 Z2874 119) u120 120),(R (R u119 Z2874 119) u120 120)⟩⟩,⟨⟨(R u71 Z746 71),Z5034,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u76 Z1436 76),(R (R (R Z5850 u48 48) u112 112) u120 120),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2173,(R Z7072 u80 80),Z2173,Z2173⟩,(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3339,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z851 65),(R Z5068 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u126 Z1530 126),Z6006,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2220,(R Z7173 u80 80),Z2220,Z2220⟩⟩,⟨⟨Z271,Z3547,Z271,Z271⟩,⟨Z990,(R (R Z5215 u48 48) u112 112),Z990,Z990⟩,⟨(R u65 Z1695 65),Z6390,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u127 Z2439 127),Z7378,(R u127 Z2439 127),(R u127 Z2439 127)⟩⟩,⟨⟨Z440,Z3750,Z440,Z440⟩,⟨(R u71 Z1167 71),(R (R Z5481 u48 48) u112 112),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u100 Z1861 100),Z6737,(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨Z2667,Z7593,Z2667,Z2667⟩⟩,⟨⟨Z632,(R (R Z4342 u48 48) u112 112),Z632,Z632⟩,⟨Z1363,(R (R Z5761 u48 48) u112 112),Z1363,Z1363⟩,⟨(R u71 Z2010 71),(R Z6932 u80 80),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2961 121),Z7843,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3385,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z907,(R Z5096 u84 84),Z907,Z907⟩,⟨Z1574,Z6086,Z1574,Z1574⟩,⟨Z2242,Z7216,Z2242,Z2242⟩⟩,⟨⟨(R u7 Z309 7),Z3591,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1058,(R (R (R Z5295 u48 48) u112 112) u120 120),Z1058,Z1058⟩,⟨(R u100 Z1739 100),Z6478,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u121 Z2542 121),(R Z7437 u80 80),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u76 Z481 76),Z3792,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1210,(R Z5548 u120 120),Z1210,Z1210⟩,⟨Z1897,Z6804,Z1897,Z1897⟩,⟨(R u100 Z2706 100),Z7668,(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4654 u48 48) u112 112),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1385,Z5794,Z1385,Z1385⟩,⟨(R (R Z2080 u112 112) u120 120),Z6982,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,(R u121 Z3046 121)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3443,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z938,(R Z5146 u84 84),Z938,Z938⟩,⟨(R u127 Z1592 127),Z6186,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2295,Z7258,Z2295,Z2295⟩⟩,⟨⟨Z334,Z3642,Z334,Z334⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5349 u120 120),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1763,Z6550,Z1763,Z1763⟩,⟨Z2590,Z7506,Z2590,Z2590⟩⟩,⟨⟨(R u76 Z523 76),Z3840,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u121 Z1270 121),Z5606,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z1928,Z6875,Z1928,Z1928⟩,⟨(R u126 Z2807 126),Z7723,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z707 7),Z4950,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1407,Z5826,Z1407,Z1407⟩,⟨Z2138,Z7032,Z2138,Z2138⟩,Z3117⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3500,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z974,(R (R (R Z5176 u48 48) u84 84) u112 112),Z974,Z974⟩,⟨Z1643,(R Z6310 u80 80),Z1643,Z1643⟩,⟨(R Z2346 u125 125),(R Z7293 u80 80),(R Z2346 u125 125),(R Z2346 u125 125)⟩⟩,⟨⟨(R u71 Z370 71),Z3696,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1124,Z5413,Z1124,Z1124⟩,⟨(R u100 Z1845 100),Z6642,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2637,Z7562,Z2637,Z2637⟩⟩,⟨⟨(R u76 Z592 76),(R Z4131 u84 84),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1325,(R (R Z5710 u48 48) u112 112),Z1325,Z1325⟩,⟨Z1968,Z6897,Z1968,Z1968⟩,⟨(R u64 Z2898 64),Z7764,(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨(R Z754 u80 80),(R (R Z5040 u48 48) u112 112),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1458,(R Z5860 u120 120),Z1458,Z1458⟩,⟨Z2185,Z7084,Z2185,Z2185⟩,(R u127 (R u119 Z3257 119) 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3353,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z859,(R Z5073 u84 84),Z859,Z859⟩,⟨(R u126 Z1539 126),Z6022,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2228,Z7183,Z2228,Z2228⟩⟩,⟨⟨Z290,Z3563,Z290,Z290⟩,⟨Z996,(R (R Z5240 u48 48) u112 112),Z996,Z996⟩,⟨(R u65 Z1703 65),Z6410,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u127 Z2444 127),Z7388,(R u127 Z2444 127),(R u127 Z2444 127)⟩⟩,⟨⟨(R Z461 u12 12),Z3756,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u119 (R u71 Z1174 71) 119),(R (R (R Z5491 u48 48) u112 112) u120 120),(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,⟨(R u100 Z1865 100),Z6757,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨Z2673,Z7608,Z2673,Z2673⟩⟩,⟨⟨Z644,(R (R Z4441 u48 48) u112 112),Z644,Z644⟩,⟨Z1369,(R (R Z5769 u48 48) u112 112),Z1369,Z1369⟩,⟨(R u71 Z2018 71),Z6946,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3412,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z911 u84 84),(R (R (R Z5108 u48 48) u84 84) u112 112),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R Z1578 u63 63),Z6118,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R (R (R Z2267 u12 12) u36 36) u48 48),Z7227,(R (R (R Z2267 u12 12) u36 36) u48 48),(R (R (R Z2267 u12 12) u36 36) u48 48)⟩⟩,⟨⟨(R u7 Z317 7),Z3596,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1070 u69 69),Z5305,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1744,Z6498,Z1744,Z1744⟩,⟨(R u121 Z2550 121),(R Z7469 u80 80),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z485,Z3801,Z485,Z485⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5566 u48 48) u112 112),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z1902,Z6813,Z1902,Z1902⟩,⟨(R (R (R Z2740 u54 54) u55 55) u61 61),Z7678,(R (R (R Z2740 u54 54) u55 55) u61 61),(R (R (R Z2740 u54 54) u55 55) u61 61)⟩⟩,⟨⟨Z685,(R (R (R Z4663 u48 48) u112 112) u120 120),Z685,Z685⟩,⟨Z1390,(R (R Z5800 u48 48) u112 112),Z1390,Z1390⟩,⟨(R u57 Z2095 57),Z6995,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3449,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z943,(R (R Z5154 u84 84) u120 120),Z943,Z943⟩,⟨(R u127 Z1598 127),Z6206,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7266,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩⟩,⟨⟨(R u7 Z338 7),Z3649,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1106,(R (R Z5375 u48 48) u112 112),Z1106,Z1106⟩,⟨(R Z1787 u36 36),Z6570,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2599,Z7514,Z2599,Z2599⟩⟩,⟨⟨Z531,Z3859,Z531,Z531⟩,⟨(R u121 Z1277 121),(R Z5622 u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z1951,Z6885,Z1951,Z1951⟩,⟨(R Z2821 u120 120),Z7739,(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨(R u7 Z716 7),Z4977,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1421,(R (R Z5839 u48 48) u112 112),Z1421,Z1421⟩,⟨(R (R Z2157 u46 46) u58 58),Z7051,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3121⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3506,(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨Z978,(R (R Z5184 u84 84) u120 120),Z978,Z978⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z6334 u80 80),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u126 Z2384 126),(R Z7300 u80 80),(R u126 Z2384 126),(R u126 Z2384 126)⟩⟩,⟨⟨(R u1 Z392 1),Z3713,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1128,Z5429,Z1128,Z1128⟩,⟨(R u100 Z1849 100),Z6666,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u119 Z2644 119),Z7578,(R u119 Z2644 119),(R u119 Z2644 119)⟩⟩,⟨⟨(R u76 Z596 76),(R Z4166 u84 84),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1337,Z5723,Z1337,Z1337⟩,⟨Z1973,Z6905,Z1973,Z1973⟩,⟨(R u57 Z2941 57),Z7782,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z782 u48 48),(R Z5048 u120 120),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5958,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2189,Z7107,Z2189,Z2189⟩,(R u64 (R u62 Z3279 62) 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3372,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z877,(R (R (R Z5081 u48 48) u84 84) u112 112),Z877,Z877⟩,⟨(R u126 Z1545 126),Z6054,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2234,(R Z7193 u80 80),Z2234,Z2234⟩⟩,⟨⟨(R Z294 u69 69),Z3569,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1044,Z5268,Z1044,Z1044⟩,⟨Z1729,Z6430,Z1729,Z1729⟩,⟨(R u57 Z2509 57),(R Z7400 u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u76 Z469 76),Z3776,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1191,Z5501,Z1191,Z1191⟩,⟨(R u100 Z1869 100),(R Z6780 u80 80),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨Z2681,Z7624,Z2681,Z2681⟩⟩,⟨⟨(R Z650 u69 69),(R (R Z4562 u48 48) u112 112),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1374,(R Z5776 u120 120),Z1374,Z1374⟩,⟨(R u119 (R u71 Z2023 71) 119),Z6955,(R u119 (R u71 Z2023 71) 119),(R u119 (R u71 Z2023 71) 119)⟩,Z3018⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3420,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z915,(R Z5117 u84 84),Z915,Z915⟩,⟨Z1582,Z6138,Z1582,Z1582⟩,⟨(R u76 Z2272 76),Z7233,(R u76 Z2272 76),(R u76 Z2272 76)⟩⟩,⟨⟨(R u71 Z322 71),Z3611,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1075 u69 69),Z5322,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u100 Z1751 100),Z6514,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2563,(R Z7484 u80 80),Z2563,Z2563⟩⟩,⟨⟨Z509,Z3808,Z509,Z509⟩,⟨Z1235,(R (R Z5570 u48 48) u112 112),Z1235,Z1235⟩,⟨Z1914,Z6829,Z1914,Z1914⟩,⟨(R u119 Z2748 119),Z7690,(R u119 Z2748 119),(R u119 Z2748 119)⟩⟩,⟨⟨Z696,(R Z4722 u120 120),Z696,Z696⟩,⟨Z1394,Z5809,Z1394,Z1394⟩,⟨(R u121 Z2119 121),Z7003,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z3060 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3469,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z964 u84 84),(R (R Z5162 u84 84) u120 120),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1612,Z6226,Z1612,Z1612⟩,⟨Z2330,Z7278,Z2330,Z2330⟩⟩,⟨⟨(R u7 Z342 7),Z3665,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1113,Z5395,Z1113,Z1113⟩,⟨Z1791,Z6594,Z1791,Z1791⟩,⟨Z2608,Z7518,Z2608,Z2608⟩⟩,⟨⟨(R u76 Z575 76),Z3866,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1288,(R (R Z5632 u48 48) u112 112),Z1288,Z1288⟩,⟨Z1955,Z6889,Z1955,Z1955⟩,⟨(R u127 (R u119 Z2865 119) 127),Z7746,(R u127 (R u119 Z2865 119) 127),(R u127 (R u119 Z2865 119) 127)⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5022 u48 48) u112 112),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1427,(R (R (R Z5844 u48 48) u112 112) u120 120),Z1427,Z1427⟩,⟨Z2164,Z7061,Z2164,Z2164⟩,(R u126 Z3206 126)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3521,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z982,Z5193,Z982,Z982⟩,⟨(R u1 Z1666 1),Z6358,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2396 u112 112),Z7320,(R Z2396 u112 112),(R Z2396 u112 112)⟩⟩,⟨⟨(R u65 Z421 65),Z3726,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1137 7),Z5441,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u100 Z1853 100),Z6694,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2649,Z7584,Z2649,Z2649⟩⟩,⟨⟨Z609,Z4230,Z609,Z609⟩,⟨Z1341,(R (R Z5736 u48 48) u112 112),Z1341,Z1341⟩,⟨Z1977,Z6912,Z1977,Z1977⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7792,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u1 Z814 1),(R Z5058 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1485,Z5974,Z1485,Z1485⟩,⟨Z2200,Z7146,Z2200,Z2200⟩,Z3319⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42412 ok42412)
