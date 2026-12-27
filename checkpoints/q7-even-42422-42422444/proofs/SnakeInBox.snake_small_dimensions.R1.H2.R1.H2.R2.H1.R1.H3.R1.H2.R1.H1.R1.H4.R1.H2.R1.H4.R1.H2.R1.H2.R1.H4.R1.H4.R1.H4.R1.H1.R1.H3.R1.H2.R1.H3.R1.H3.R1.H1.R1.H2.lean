import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s19956 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 126456320278586) (lf 90117) (lf 90117)) (node (lf 1387139475112869908) (lf 9150566961834990714964) (lf 1387139475112869908) (lf 1387139475112869908)) (lf 66526426865737) (lf 3522871)) (node (node (lf 3288604689) (lf 7527136367765052981292) (lf 3288604689) (lf 3288604689)) (node (lf 35738356162593) (lf 855766396733407240) (lf 35738356162593) (lf 35738356162593)) (lf 8634112179769926238370) (lf 3342703)) (node (node (lf 10404369013426366930954) (lf 128649974775860) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 48933703852103) (lf 7969714092754625363980) (lf 48933703852103) (lf 48933703852103)) (lf 130857723101360) (lf 1116998268757737496)) (node (node (lf 125355869642884) (lf 9150503900445091135552) (lf 125355869642884) (lf 125355869642884)) (node (lf 6107603027) (lf 7674674284960909033504) (lf 6107603027) (lf 6107603027)) (lf 3514795) (lf 1116978477548503068))) (node (node (node (lf 106663500726404) (lf 14630469704) (lf 106663500726404) (lf 106663500726404)) (node (lf 9076653869361651925142) (lf 9150639020528540401750) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 50033349713947) (lf 3293511)) (node (node (lf 29138736029701) (lf 8412634126500250615852) (lf 29138736029701) (lf 29138736029701)) (node (lf 6644392003) (lf 972867685371379720) (lf 6644392003) (lf 6644392003)) (lf 15504007367) (lf 3219847)) (node (node (lf 88521223348365) (lf 954863182198407222) (lf 88521223348365) (lf 88521223348365)) (node (lf 128657491853515) (lf 7305604288900155785236) (lf 128657491853515) (lf 128657491853515)) (lf 1108019663920054450) (lf 125351037239320)) (node (node (lf 129205167038635) (lf 1116998268757999680) (lf 129205167038635) (lf 129205167038635)) (node (lf 1531272257522516036) (lf 7969822192339821985828) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3244303) (lf 1116978477548699676))) (node (node (node (lf 188423) (lf 125358553464916) (lf 188423) (lf 188423)) (node (lf 12886417590) (lf 134704670638088) (lf 12886417590) (lf 12886417590)) (lf 14832853149) (lf 3375445)) (node (node (lf 10256632912558071889926) (lf 100062001020980) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 55530236715013) (lf 972885277557686280) (lf 55530236715013) (lf 55530236715013)) (lf 1630363545429098538) (lf 1116978477548142616)) (node (node (lf 1564823) (lf 1035927976699232310) (lf 1564823) (lf 1564823)) (node (lf 121509793849485) (lf 7969885233938512265236) (lf 121509793849485) (lf 121509793849485)) (lf 2023639) (lf 126454307012636)) (node (node (lf 792728653582860428) (lf 116554675683400) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 52232775720983) (lf 8781478932684030279718) (lf 52232775720983) (lf 52232775720983)) (lf 3522841) (lf 136350985551916))) (node (node (node (lf 81000834017446539126980612) (lf 15704342624) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 855786745484361882) (lf 1103496271203270726) (lf 855786745484361882) (lf 855786745484361882)) (lf 6510288977) (lf 3342687)) (node (node (lf 48932092846103) (lf 6443040820) (lf 48932092846103) (lf 48932092846103)) (node (lf 1026937276495052932) (lf 7231790286609372577804) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 15906676941) (lf 100059182432280)) (node (node (lf 12013838499) (lf 8043744288718243676218) (lf 12013838499) (lf 12013838499)) (node (lf 7449747535) (lf 7969876227838769135638) (lf 7449747535) (lf 7449747535)) (lf 16577716415) (lf 819740898920677404)) (node (node (lf 1369129474381430800) (lf 1053967664244621384) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 9076798002144061472918) (lf 7453376419664914595896) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3309863) (lf 112162400469046)))) (node (node (node (node (lf 155659) (lf 112163071557696) (lf 155659) (lf 155659)) (node (lf 34638441930775) (lf 1117009263874277460) (lf 34638441930775) (lf 34638441930775)) (lf 53332287234073) (lf 3506491)) (node (node (lf 1812111379) (lf 8412580083304722071596) (lf 1812111379) (lf 1812111379)) (node (lf 106115691323553) (lf 972859988789870600) (lf 106115691323553) (lf 106115691323553)) (lf 1603336999258325028) (lf 3424627)) (node (node (lf 14698373275) (lf 1053968763756265524) (lf 14698373275) (lf 14698373275)) (node (lf 44535120437257) (lf 6789149493632830849036) (lf 44535120437257) (lf 44535120437257)) (lf 811059) (lf 6443040792)) (node (node (lf 10847144907794593103878) (lf 8486457142587358347328) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14698586323) (lf 7674737335355692335136) (lf 14698586323) (lf 14698586323)) (lf 3211529) (lf 8043735265026314502172))) (node (node (node (lf 4630585349) (lf 15704342600) (lf 4630585349) (lf 4630585349)) (node (lf 1515577) (lf 9150612001129799385178) (lf 1515577) (lf 1515577)) (lf 1558295504352788506) (lf 3490121)) (node (node (lf 83418980732527781374738436) (lf 8043735273822407524396) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 15235326147) (lf 936839987327189000) (lf 15235326147) (lf 15235326147)) (lf 15503777959) (lf 10469212171)) (node (node (lf 720662262378037388) (lf 918834385984782390) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 44535388921925) (lf 7231844334202947633172) (lf 44535388921925) (lf 44535388921925)) (lf 2023543) (lf 1117021358502264856)) (node (node (lf 1053944578930204834) (lf 8634112159970596012096) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 119311307530437) (lf 7969885242734605287460) (lf 119311307530437) (lf 119311307530437)) (lf 3178773) (lf 11543150636))) (node (node (node (lf 9739988966106397196292) (lf 119861129461846) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 136352328261814) (lf 1103500665894404116) (lf 136352328261814) (lf 136352328261814)) (lf 995415378645057692) (lf 3490133)) (node (node (lf 12282159251) (lf 102261024309300) (lf 12282159251) (lf 12282159251)) (node (lf 97926681079912863791333380) (lf 1071965570347876360) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 131407411765419) (lf 12482723864)) (node (node (lf 35736342732825) (lf 9150639002936354357302) (lf 35736342732825) (lf 35736342732825)) (node (lf 121510062301325) (lf 6789122477532624715798) (lf 121510062301325) (lf 121510062301325)) (lf 16577650871) (lf 774704902646890524)) (node (node (lf 1062946280693858444) (lf 117654187327560) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 103367511432038939215151126) (lf 7969876236634862157862) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3277083) (lf 13690830900))) (node (node (node (lf 112160656171140) (lf 136354877866086) (lf 112160656171140) (lf 112160656171140)) (node (lf 1432179320012849198) (lf 693631310173929480) (lf 1432179320012849198) (lf 1432179320012849198)) (lf 1859683) (lf 3391845)) (node (node (lf 31337759285257) (lf 1053954470104891444) (lf 31337759285257) (lf 31337759285257)) (node (lf 56630687899719) (lf 7969660049559096819724) (lf 56630687899719) (lf 56630687899719)) (lf 1648378493358686254) (lf 6442876952)) (node (node (lf 15235080355) (lf 954868679756546112) (lf 15235080355) (lf 15235080355)) (node (lf 6375989319) (lf 7969930271034297679894) (lf 6375989319) (lf 6375989319)) (lf 16510599358) (lf 8633895967397272535068)) (node (node (lf 3691421747) (lf 9150539935839179931724) (lf 3691421747) (lf 3691421747)) (node (lf 48934106603593) (lf 8781623057767711047736) (lf 48934106603593) (lf 48934106603593)) (lf 3457325) (lf 12214599734)))) (node (node (node (node (lf 548899) (lf 12885688384) (lf 548899) (lf 548899)) (node (lf 93696104703966975552176150) (lf 9150621005030519259220) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 136354006221012) (lf 3350935)) (node (node (lf 12013707411) (lf 954857684640268332) (lf 12013707411) (lf 12013707411)) (node (lf 106115624206496) (lf 882793492458504200) (lf 106115624206496) (lf 106115624206496)) (lf 15906676901) (lf 3252619)) (node (node (lf 18143888236565) (lf 7527136373262611120182) (lf 18143888236565) (lf 18143888236565)) (node (lf 1663051) (lf 7969876222341210996748) (lf 1663051) (lf 1663051)) (lf 2007251) (lf 963886874261880856)) (node (node (lf 15436529831) (lf 9150548936441364922432) (lf 15436529831) (lf 15436529831)) (node (lf 14430134467) (lf 7231889378995314442276) (lf 14430134467) (lf 14430134467)) (lf 3326217) (lf 9150539909450900865052))) (node (node (node (lf 4630683653) (lf 119860458373196) (lf 4630683653) (lf 4630683653)) (node (lf 35737953558553) (lf 1053967664244621408) (lf 35737953558553) (lf 35737953558553)) (lf 122610245001371) (lf 3342667)) (node (node (lf 954848892909928580) (lf 8634031084182186917932) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 14161633475) (lf 936845484885409800) (lf 14161633475) (lf 14161633475)) (lf 1892581) (lf 136347495333899)) (node (node (lf 990879889489035404) (lf 954863183003811894) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1495239061920104516) (lf 7969732111551181389844) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 7986798679) (lf 102265050841116)) (node (node (lf 26941055131661) (lf 963882476215304264) (lf 26941055131661) (lf 26941055131661)) (node (lf 119311307415701) (lf 6789194543922755797030) (lf 119311307415701) (lf 119311307415701)) (lf 3162391) (lf 11543314476))) (node (node (node (lf 106507) (lf 128657222615126) (lf 106507) (lf 106507)) (node (lf 1414164371814629402) (lf 1103496268921569316) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 12913153249393756520526) (lf 3424599)) (node (node (lf 13745439023113) (lf 981890277923356724) (lf 13745439023113) (lf 13745439023113)) (node (lf 125908377182403) (lf 5682263784414951669772) (lf 125908377182403) (lf 125908377182403)) (lf 1062978719843958954) (lf 14227767320)) (node (node (lf 10625612834976674545680) (lf 918836583665827898) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 8707854109071898132676) (lf 7969741119849947774998) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16711884985) (lf 864776894657495068)) (node (node (lf 4228243499) (lf 119853210615880) (lf 4228243499) (lf 4228243499)) (node (lf 122610110881943) (lf 7674638261661448142890) (lf 122610110881943) (lf 122610110881943)) (lf 3490077) (lf 786484))) (node (node (node (lf 9961593105863934033926) (lf 1053936877918650412) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 12953575607) (lf 720657306387382280) (lf 12953575607) (lf 12953575607)) (lf 6913024035) (lf 3539301)) (node (node (lf 48930482233353) (lf 1035944469373550644) (lf 48930482233353) (lf 48930482233353)) (node (lf 14362927298) (lf 7231817308207136849932) (lf 14362927298) (lf 14362927298)) (lf 1958125) (lf 864791188308672536)) (node (node (lf 1351717) (lf 1026926274868215872) (lf 1351717) (lf 1351717)) (node (lf 53331750395977) (lf 7969714100451206758426) (lf 53331750395977) (lf 53331750395977)) (lf 991297) (lf 864776895194464284)) (node (node (lf 12550856883) (lf 1035940071327137868) (lf 12550856883) (lf 12550856883)) (node (lf 66526963769431) (lf 7969930296323065118788) (lf 66526963769431) (lf 66526963769431)) (lf 3309873) (lf 136351656640566)))) (node (node (node (node (lf 1597573) (lf 136352327729216) (lf 1597573) (lf 1597573)) (node (lf 105015642841239) (lf 1035945568885276758) (lf 105015642841239) (lf 105015642841239)) (lf 16644776150) (lf 3162439)) (node (node (lf 1220629) (lf 1116987273641525292) (lf 1220629) (lf 1220629)) (node (lf 4765294659) (lf 828752495148040200) (lf 4765294659) (lf 4765294659)) (lf 56631493189671) (lf 3449251)) (node (node (lf 1279039888305635348) (lf 8412580088802280210486) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 99740291179273090748661770) (lf 7010438369321756573716) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 2023603) (lf 1117009263874179096)) (node (node (lf 90067113590792198824411146) (lf 9150566950839874437184) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1744981) (lf 7231952429390097743908) (lf 1744981) (lf 1744981)) (lf 3260685) (lf 9150566931048665137180))) (node (node (node (lf 11074183301) (lf 136353133035596) (lf 11074183301) (lf 11074183301)) (node (lf 66524816023605) (lf 1117021358502264928) (lf 66524816023605) (lf 66524816023605)) (lf 990912328639266970) (lf 3178833)) (node (node (lf 116558702747780) (lf 9150566939844758159404) (lf 116558702747780) (lf 116558702747780)) (node (lf 55531042021443) (lf 972878680487821320) (lf 55531042021443) (lf 55531042021443)) (lf 16644882660) (lf 85766739034136)) (node (node (lf 1826977) (lf 9150548930943806783542) (lf 1826977) (lf 1826977)) (node (lf 121510062301387) (lf 7674674278363839266836) (lf 121510062301387) (lf 121510062301387)) (lf 16712130791) (lf 117658213859356)) (node (node (lf 1351104630041640972) (lf 1035940071326974024) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 9002984002601856041108) (lf 7453313359374526644262) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3293463) (lf 119858310889516))) (node (node (node (lf 1155085) (lf 126458467762266) (lf 1155085) (lf 1155085)) (node (lf 104466155454634) (lf 1103500667773452336) (lf 104466155454634) (lf 104466155454634)) (lf 1827031) (lf 3440987)) (node (node (lf 31338296188951) (lf 1116998268757737524) (lf 31338296188951) (lf 31338296188951)) (node (lf 125908377182341) (lf 6272559594774731063308) (lf 125908377182341) (lf 125908377182341)) (lf 15906726061) (lf 15301640216)) (node (node (lf 12886220956) (lf 1035930175722291258) (lf 12886220956) (lf 12886220956)) (node (lf 8707854109071898083468) (lf 7969822184643240591382) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1941725) (lf 1035913683047710748)) (node (node (lf 7449600047) (lf 126450683084872) (lf 7449600047) (lf 7449600047)) (node (lf 9076798002144061571270) (lf 7674737344151785357360) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3277089) (lf 16643981364))) (node (node (node (lf 5435957261) (lf 9150404810258172526636) (lf 5435957261) (lf 5435957261)) (node (lf 1564859) (lf 972858889278226440) (lf 1564859) (lf 1564859)) (lf 15369789603) (lf 3457387)) (node (node (lf 1269787) (lf 119853210615860) (lf 1269787) (lf 1269787)) (node (lf 126458200121538) (lf 6789122472035066576908) (lf 126458200121538) (lf 126458200121538)) (lf 16040730801) (lf 105557948629016)) (node (node (lf 125355869642914) (lf 7822338327135587500096) (lf 125355869642914) (lf 125355869642914)) (node (lf 12396644407632368042000) (lf 6789149504627947126816) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 3260675) (lf 8412580074508629049372)) (node (node (lf 12550824083) (lf 9150639015030982262860) (lf 12550824083) (lf 12550824083)) (lf 66526426882073) (lf 3473717) (lf 116560715481146))))) (node (node (node (node (node (lf 155653) (lf 128655343566906) (lf 155653) (lf 155653)) (node (lf 1387137825643986964) (lf 1026937269984690260) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 48933972287513) (lf 3359035)) (node (node (lf 5436088337) (lf 7822284272944942678060) (lf 5436088337) (lf 5436088337)) (node (lf 35737953509409) (lf 882787994900283400) (lf 35737953509409) (lf 35737953509409)) (lf 1876069) (lf 3482023)) (node (node (lf 12550643867) (lf 136347495694388) (lf 12550643867) (lf 12550643867)) (node (lf 44535120453641) (lf 6789140486433576091660) (lf 44535120453641) (lf 44535120453641)) (lf 974931) (lf 112155286896664)) (node (node (lf 56628540137507) (lf 8043735284817523802176) (lf 56628540137507) (lf 56628540137507)) (node (lf 6107619411) (lf 7305793446681575456800) (lf 6107619411) (lf 6107619411)) (lf 3547567) (lf 8633995046589074866204))) (node (node (node (lf 872488965) (lf 786504) (lf 872488965) (lf 872488965)) (node (lf 9076626847213796245654) (lf 1026940568519573594) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1558297154224275530) (lf 3342663)) (node (node (lf 46732801155093) (lf 8633995055385167888428) (lf 46732801155093) (lf 46732801155093)) (node (lf 13356277955) (lf 828753594659684360) (lf 13356277955) (lf 13356277955)) (lf 16040911047) (lf 3416479)) (node (node (lf 121506840682645) (lf 100062001168438) (lf 121506840682645) (lf 121506840682645)) (node (lf 1053962173263995074) (lf 7674539170375017906196) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 2040053) (lf 126450683084824)) (node (node (lf 102266125508770) (lf 8486529200181396406336) (lf 102266125508770) (lf 102266125508770)) (node (lf 1531272257522515988) (lf 7305793448880598712356) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3260687) (lf 8634103132980131954716))) (node (node (node (lf 319495) (lf 126458065109076) (lf 319495) (lf 319495)) (node (lf 136352328261814) (lf 1103463281961631756) (lf 136352328261814) (lf 136352328261814)) (lf 14832804045) (lf 3391829)) (node (node (lf 10256777027746147745798) (lf 1116992771199516724) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 55531042086981) (lf 1071964470836232200) (lf 55531042086981) (lf 55531042086981)) (lf 1630361895557480490) (lf 11543085080)) (node (node (lf 1826967) (lf 1053942375477149750) (lf 1826967) (lf 1826967)) (node (lf 130305886871693) (lf 7969930269934786052116) (lf 130305886871693) (lf 130305886871693)) (lf 2023607) (lf 128653330300956)) (node (node (lf 1062946280693907620) (lf 1026937269984591944) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 48934106488855) (lf 7305766428382346068006) (lf 48934106488855) (lf 48934106488855)) (lf 3162395) (lf 12214255668))) (node (node (node (lf 112711552835717) (lf 16643981408) (lf 112711552835717) (lf 112711552835717)) (node (lf 1564735) (lf 1103500669249847366) (lf 1564735) (lf 1564735)) (lf 53332287299617) (lf 3440993)) (node (node (lf 18143619751945) (lf 125351037042740) (lf 18143619751945) (lf 18143619751945)) (node (lf 8412670172895966150788) (lf 7305577262904345001996) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15906676909) (lf 105557411659800)) (node (node (lf 15235063971) (lf 963872581281824826) (lf 15235063971) (lf 15235063971)) (node (lf 5302214727) (lf 7674737329858134196246) (lf 5302214727) (lf 5302214727)) (lf 16040845503) (lf 7527091322972686172188)) (node (node (lf 12953460909) (lf 1117018059967332424) (lf 12953460909) (lf 12953460909)) (node (lf 9076798001593970114710) (lf 7674737348549831868472) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3195179) (lf 116560447045686)))) (node (node (node (node (lf 286731) (lf 116561118134336) (lf 286731) (lf 286731)) (node (lf 31339772698647) (lf 8634103163766457532500) (lf 31339772698647) (lf 31339772698647)) (lf 66526963769369) (lf 3162431)) (node (node (lf 1812127763) (lf 8633941012189639344172) (lf 1812127763) (lf 1812127763)) (node (lf 106115288670369) (lf 720660604922314760) (lf 106115288670369) (lf 106115288670369)) (lf 195719848296484) (lf 3473779)) (node (node (lf 120409073868947) (lf 1117021358502264884) (lf 120409073868947) (lf 120409073868947)) (node (lf 48933166948361) (lf 7453250294686092181516) (lf 48933166948361) (lf 48933166948361)) (lf 679987) (lf 125351037042712)) (node (node (lf 88859811120685952352403462) (lf 8634031095177303195712) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14295916739) (lf 7969885240535582031904) (lf 14295916739) (lf 14295916739)) (lf 3227913) (lf 954848889352650780))) (node (node (node (lf 1409392645) (lf 16643981384) (lf 1409392645) (lf 1409392645)) (node (lf 35737953558581) (lf 9150621008329054142554) (lf 35737953558581) (lf 35737953558581)) (lf 122610379350219) (lf 3162443)) (node (node (lf 117108525670547) (lf 954857685445673004) (lf 117108525670547) (lf 117108525670547)) (node (lf 13624729795) (lf 972868784883023880) (lf 13624729795) (lf 13624729795)) (lf 135805726941351) (lf 14227767303)) (node (node (lf 990879889489084564) (lf 8412634131997808754742) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 44535388921869) (lf 7305631310497920057364) (lf 44535388921869) (lf 44535388921869)) (lf 8121147495) (lf 94568469331996)) (node (node (lf 128655344099490) (lf 9150620994035402981440) (lf 128655344099490) (lf 128655344099490)) (node (lf 119311307530389) (lf 7969903257133114802212) (lf 119311307530389) (lf 119311307530389)) (lf 3195157) (lf 100067101294636))) (node (node (node (lf 79791760533807327459983364) (lf 14362083414) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 16644571321) (lf 1103500666028621846) (lf 16644571321) (lf 16644571321)) (lf 1826911) (lf 3539285)) (node (node (lf 14429905047) (lf 105557948629044) (lf 14429905047) (lf 14429905047)) (node (lf 97926681115943860034904068) (lf 972891874627551240) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 1071986469458690250) (lf 12885426200)) (node (node (lf 53328528777241) (lf 864793387868880954) (lf 53328528777241) (lf 53328528777241)) (node (lf 130306155323533) (lf 7969714098252183502870) (lf 130306155323533) (lf 130306155323533)) (lf 2039929) (lf 7527046286976412385308)) (node (node (lf 3288719399) (lf 1026938369496236104) (lf 3288719399) (lf 3288719399)) (node (lf 122610110882003) (lf 7674737338654227218470) (lf 122610110882003) (lf 122610110882003)) (lf 3326235) (lf 14227767348))) (node (node (node (lf 112161729912964) (lf 136355146301546) (lf 112161729912964) (lf 112161729912964)) (node (lf 106115691405495) (lf 720652908340805640) (lf 106115691405495) (lf 106115691405495)) (lf 6913040483) (lf 3424613)) (node (node (lf 48929945329673) (lf 1117004865827602484) (lf 48929945329673) (lf 48929945329673)) (node (lf 98530627489893313900199942) (lf 8191020978444014092300) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16040943847) (lf 125351036878872)) (node (node (lf 12013887651) (lf 963875879145504832) (lf 12013887651) (lf 12013887651)) (node (lf 7449731143) (lf 7231844337501482516506) (lf 7449731143) (lf 7449731143)) (lf 15973728446) (lf 9150404801462079504412)) (node (node (lf 3959857203) (lf 9150548943038434689100) (lf 3959857203) (lf 3959857203)) (node (lf 66526426882133) (lf 7674737355146901635140) (lf 66526426882133) (lf 66526426882133)) (lf 3522861) (lf 125356540198966)))) (node (node (node (node (lf 77978150488493595035746308) (lf 125357211287616) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 101717107957911) (lf 9150639019429028773972) (lf 101717107957911) (lf 101717107957911)) (lf 14564376788) (lf 3547567)) (node (node (lf 14161191059) (lf 963864884029227052) (lf 14161191059) (lf 14161191059)) (node (lf 869299194036617376) (lf 891800691847462920) (lf 869299194036617376) (lf 869299194036617376)) (lf 15369543845) (lf 3375481)) (node (node (lf 18143888236557) (lf 7822284278442500816950) (lf 18143888236557) (lf 18143888236557)) (node (lf 50033081294923) (lf 7969885229540465754124) (lf 50033081294923) (lf 50033081294923)) (lf 2007219) (lf 116554675683352)) (node (node (lf 126456052375714) (lf 981890278326222912) (lf 126456052375714) (lf 126456052375714)) (node (lf 14698569923) (lf 7674611236765148987428) (lf 14698569923) (lf 14698569923)) (lf 3178765) (lf 8043744272225569259548))) (node (node (node (lf 10000375941) (lf 13690994764) (lf 10000375941) (lf 10000375941)) (node (lf 66524816023607) (lf 1117018059967332448) (lf 66524816023607) (lf 66524816023607)) (lf 999920078253867210) (lf 3440973)) (node (node (lf 116558702747794) (lf 9150539918246993887276) (lf 116558702747794) (lf 116558702747794)) (node (lf 15235375299) (lf 882806686598234120) (lf 15235375299) (lf 15235375299)) (lf 16711999717) (lf 10469212184)) (node (node (lf 1319067) (lf 8634031089679745056822) (lf 1319067) (lf 1319067)) (node (lf 1495237412451287052) (lf 6789149498030877360148) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 7986798647) (lf 105563585773596)) (node (node (lf 24741897609229) (lf 981896874993221704) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510330671253) (lf 7010591501604692099110) (lf 121510330671253) (lf 121510330671253)) (lf 3211543) (lf 112161729380396))) (node (node (node (lf 221195) (lf 136353804124246) (lf 221195) (lf 221195)) (node (lf 1414162721943142426) (lf 1103500666968145956) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 14967070935) (lf 3490135)) (node (node (lf 31337759301653) (lf 105559559241780) (lf 31337759301653) (lf 31337759301653)) (node (lf 125908377247941) (lf 5903624713299868942348) (lf 125908377247941) (lf 125908377247941)) (lf 1941739) (lf 14362001432)) (node (node (lf 10625756950164750401552) (lf 981886979388538938) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 8117504253868195217548) (lf 7969786155846221561878) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1121531563521802424) (lf 85766739230748)) (node (node (lf 7449468971) (lf 1026940568519524424) (lf 7449468971) (lf 7449468971)) (node (lf 119311441649815) (lf 7969876238833885413418) (lf 119311441649815) (lf 119311441649815)) (lf 3522845) (lf 15301640244))) (node (node (node (lf 1140957193) (lf 7084369473998944649260) (lf 1140957193) (lf 1140957193)) (node (lf 1581247) (lf 828743699054886920) (lf 1581247) (lf 1581247)) (lf 15504023779) (lf 3359079)) (node (node (lf 48932092846089) (lf 1117009263874179124) (lf 48932092846089) (lf 48932092846089)) (node (lf 15436669122) (lf 7305604284502109274124) (lf 15436669122) (lf 15436669122)) (lf 16040960177) (lf 100060390408216)) (node (node (lf 55528894341157) (lf 1035933474257174592) (lf 55528894341157) (lf 55528894341157)) (node (lf 12396576851988690042896) (lf 6789149501329412243482) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 794689) (lf 7527136358968959959068)) (node (node (lf 12282388643) (lf 1053954470105055308) (lf 12282388643) (lf 12282388643)) (node (lf 53332287348761) (lf 8781623064364780814404) (lf 53332287348761) (lf 53332287348761)) (lf 3375413) (lf 105565599039546)))) (node (node (node (node (lf 1335443) (lf 13690830920) (lf 1335443) (lf 1335443)) (node (lf 100617327796375) (lf 1053959967663194198) (lf 100617327796375) (lf 100617327796375)) (lf 16644776148) (lf 3211591)) (node (node (lf 29138736029715) (lf 7822338316140471222316) (lf 29138736029715) (lf 29138736029715)) (node (lf 5033730115) (lf 882795691481792520) (lf 5033730115) (lf 5033730115)) (lf 61029808136231) (lf 3506553)) (node (node (lf 88521223397517) (lf 8486367065097252634678) (lf 88521223397517) (lf 88521223397517)) (node (lf 129207314784459) (lf 7674521155976508391444) (lf 129207314784459) (lf 129207314784459)) (lf 1859795) (lf 117654187327512)) (node (node (lf 90068884532267569981440010) (lf 1026926274868412480) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 48933972369477) (lf 7305739405685070168100) (lf 48933972369477) (lf 48933972369477)) (lf 3326221) (lf 1026906483659112476))) (node (node (node (lf 13221666949) (lf 117661971955796) (lf 13221666949) (lf 13221666949)) (node (lf 66524279119897) (lf 9150621013826612281444) (lf 66524279119897) (lf 66524279119897)) (lf 999919527894007962) (lf 3244369)) (node (node (lf 1237015) (lf 1053936877919010860) (lf 1237015) (lf 1237015)) (node (lf 46734412161093) (lf 972881979022753800) (lf 46734412161093) (lf 46734412161093)) (lf 1925227) (lf 85768349646872)) (node (node (lf 1269911) (lf 981884780768084022) (lf 1269911) (lf 1269911)) (node (lf 114912724082829) (lf 7969822183543728963604) (lf 114912724082829) (lf 114912724082829)) (lf 16712130775) (lf 119857237147676)) (node (node (lf 97318390292645) (lf 1053954470104891464) (lf 97318390292645) (lf 97318390292645)) (node (lf 9003002017000365523092) (lf 7674674288259443916838) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3326231) (lf 11543511084))) (node (node (node (lf 42334217805837) (lf 136354072559706) (lf 42334217805837) (lf 42334217805837)) (node (lf 104466155454618) (lf 1103500668310323256) (lf 104466155454618) (lf 104466155454618)) (lf 53332690018385) (lf 3473755)) (node (node (lf 48930482233367) (lf 112155286896692) (lf 48930482233367) (lf 48930482233367)) (node (lf 1026937276964839618) (lf 6493920523659648335884) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 1941733) (lf 15435874328)) (node (node (lf 6644097059) (lf 1116994970222919738) (lf 6644097059) (lf 6644097059)) (node (lf 5436465227) (lf 7969849206241004863510) (lf 5436465227) (lf 5436465227)) (lf 16376496348) (lf 1053928081825628188)) (node (node (lf 1450033) (lf 128649974775880) (lf 1450033) (lf 1450033)) (node (lf 8191327264458147414166) (lf 7305766438277950718008) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3162407) (lf 102266795671606))) (node (node (node (lf 2214731785) (lf 7084387488397454164012) (lf 2214731785) (lf 2214731785)) (node (lf 1564855) (lf 720658405899026440) (lf 1564855) (lf 1564855)) (lf 15772475619) (lf 3506539)) (node (node (lf 50031738724379) (lf 1117012562409111604) (lf 50031738724379) (lf 50031738724379)) (node (lf 44535120453701) (lf 7231844329804901122060) (lf 44535120453701) (lf 44535120453701)) (lf 1941713) (lf 981890277923356696)) (node (node (lf 1026915284114751620) (lf 918839883542921280) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1712332) (lf 7231952427191074488352) (lf 1712332) (lf 1712332)) (lf 3293443) (lf 8633941003393546321948)) (node (node (lf 837769598262853778) (lf 963886874932985940) (lf 837769598262853778) (lf 837769598262853778)) (lf 53332287332425) (lf 3506485) (lf 117660227125306))))) (node (node (node (node (node (lf 286725) (lf 136351925076026) (lf 286725) (lf 286725)) (node (lf 1387139475112755220) (lf 1035944469373648980) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 66526426865689) (lf 3440955)) (node (node (lf 5436219409) (lf 7896071249239915102252) (lf 5436219409) (lf 5436219409)) (node (lf 106115691389105) (lf 891795194289242120) (lf 106115691389105) (lf 106115691389105)) (lf 195719848542276) (lf 3359091)) (node (node (lf 14698127515) (lf 1053967664244621364) (lf 14698127515) (lf 14698127515)) (node (lf 48933166964745) (lf 7231862344203410636812) (lf 48933166964745) (lf 48933166964745)) (lf 974899) (lf 116553870278680)) (node (node (lf 56628540203047) (lf 954868680561950784) (lf 56628540203047) (lf 56628540203047)) (node (lf 6107586579) (lf 7674728328156437577760) (lf 6107586579) (lf 6107586579)) (lf 3383707) (lf 9150503880653881835548))) (node (node (node (lf 1409359877) (lf 15301640264) (lf 1409359877) (lf 1409359877)) (node (lf 9076653869361651826838) (lf 1035947767908532314) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1558297154224275482) (lf 3408201)) (node (node (lf 46732801187861) (lf 9150503889449974857772) (lf 46732801187861) (lf 46732801187861)) (node (lf 13624713411) (lf 882796790993436680) (lf 13624713411) (lf 13624713411)) (lf 16040911015) (lf 3383707)) (node (node (lf 121506840682637) (lf 1026920777310076982) (lf 121506840682637) (lf 121506840682637)) (node (lf 128657491845314) (lf 7969687075554907602964) (lf 128657491845314) (lf 128657491845314)) (lf 2007269) (lf 136347495694360)) (node (node (lf 128654404575394) (lf 8634103152771341254720) (lf 128654404575394) (lf 128654404575394)) (node (lf 1531270608053633044) (lf 7969876235535350530084) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3293455) (lf 9150611967044938924060))) (node (node (node (lf 581639) (lf 128657088397396) (lf 581639) (lf 581639)) (node (lf 136352328261814) (lf 1103472078054785036) (lf 136352328261814) (lf 136352328261814)) (lf 14832803997) (lf 3424597)) (node (node (lf 10256777044238889312262) (lf 864793387331960884) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 55531042021381) (lf 936857579513495560) (lf 55531042021381) (lf 55531042021381)) (lf 131407411962059) (lf 426008)) (node (node (lf 1827007) (lf 1116992771199860790) (lf 1827007) (lf 1827007)) (node (lf 121510062301381) (lf 8191327227616722354196) (lf 121510062301381) (lf 121510062301381)) (lf 16577781975) (lf 136349911810076)) (node (node (lf 1062946280693907596) (lf 1053958868151468104) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 52232641372183) (lf 7305793449980110340134) (lf 52232641372183) (lf 52232641372183)) (lf 3195163) (lf 12885426228))) (node (node (node (lf 112711552966797) (lf 126459138850916) (lf 112711552966797) (lf 112711552966797)) (node (lf 34638576148527) (lf 1103500669920936016) (lf 34638576148527) (lf 34638576148527)) (lf 6510223393) (lf 3514795)) (node (node (lf 31338296188949) (lf 136347495497780) (lf 31338296188949) (lf 31338296188949)) (node (lf 1026937276964839556) (lf 7453151215494289850380) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 15906480301) (lf 4832264216)) (node (node (lf 11476983971) (lf 1053944574500405306) (lf 11476983971) (lf 11476983971)) (node (lf 6375989323) (lf 7969885235038023893014) (lf 6375989323) (lf 6375989323)) (lf 16510730462) (lf 819740900531290140)) (node (node (lf 12886352044) (lf 1117019159478976584) (lf 12886352044) (lf 12886352044)) (node (lf 1777753) (lf 7969885253729721565240) (lf 1777753) (lf 1777753)) (lf 3309867) (lf 117659958689846)))) (node (node (node (node (lf 286739) (lf 117660629778496) (lf 286739) (lf 286739)) (node (lf 34638307581975) (lf 9150611997831264501844) (lf 34638307581975) (lf 34638307581975)) (lf 66526426767385) (lf 3211583)) (node (node (lf 10134659219) (lf 9150449846254446313516) (lf 10134659219) (lf 10134659219)) (node (lf 106115624272048) (lf 738678302235164680) (lf 106115624272048) (lf 106115624272048)) (lf 15369789637) (lf 3506547)) (node (node (lf 981886983818403986) (lf 837769592691966006) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 48933703852041) (lf 7969822179145682452492) (lf 48933703852041) (lf 48933703852041)) (lf 1666396739890462770) (lf 136347495497752)) (node (node (lf 12215181474) (lf 9150539929242110165056) (lf 12215181474) (lf 12215181474)) (node (lf 14295916691) (lf 7969930276531855818784) (lf 14295916691) (lf 14295916691)) (lf 3260681) (lf 8412670146501176623132))) (node (node (node (lf 2483134469) (lf 116561923440716) (lf 2483134469) (lf 2483134469)) (node (lf 31339772813337) (lf 9150639022727563657306) (lf 31339772813337) (lf 31339772813337)) (lf 121510733439179) (lf 3195211)) (node (node (lf 117108525670533) (lf 8412670155297269645356) (lf 117108525670533) (lf 117108525670533)) (node (lf 14161600707) (lf 882802288551657480) (lf 14161600707) (lf 14161600707)) (lf 131407143297191) (lf 14227767307)) (node (node (lf 990879889489084556) (lf 9150503894947532996662) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 42336231399437) (lf 7674566191972782178324) (lf 42336231399437) (lf 42336231399437)) (lf 8121147479) (lf 10469408796)) (node (node (lf 1417261) (lf 9150639008433912496192) (lf 1417261) (lf 1417261)) (node (lf 121510599237829) (lf 7969930278730879074340) (lf 121510599237829) (lf 121510599237829)) (lf 3227925) (lf 102266124582956))) (node (node (node (lf 9740205138888510980100) (lf 125358687682646) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 34638576050203) (lf 1103483074781839396) (lf 34638576050203) (lf 34638576050203)) (lf 53332690034775) (lf 3359063)) (node (node (lf 117659959222418) (lf 918839882200645684) (lf 117659959222418) (lf 117659959222418)) (node (lf 117111747289283) (lf 1071975465952673800) (lf 117111747289283) (lf 117111747289283)) (lf 1071986469458690218) (lf 589848)) (node (node (lf 53330676293661) (lf 7896071256936496496698) (lf 53330676293661) (lf 53330676293661)) (node (lf 121509793800333) (lf 7969732112650693017622) (lf 121509793800333) (lf 121509793800333)) (lf 1693419988264353848) (lf 774704904257503260)) (node (node (lf 4228259887) (lf 1053959967663112264) (lf 4228259887) (lf 4228259887)) (node (lf 119311441748119) (lf 7969885243834116915238) (lf 119311441748119) (lf 119311441748119)) (lf 3375389) (lf 14362001460))) (node (node (node (lf 112161730035853) (lf 864785690750517292) (lf 112161730035853) (lf 112161730035853)) (node (lf 12953575611) (lf 675621309442588680) (lf 12953575611) (lf 12953575611)) (lf 7181475939) (lf 3457381)) (node (node (lf 48932092846101) (lf 116554675683380) (lf 48932092846101) (lf 48932092846101)) (node (lf 98531217785703672605851654) (lf 8781316788803793485836) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1958123) (lf 126450682724376)) (node (node (lf 15235113123) (lf 981890277923422272) (lf 15235113123) (lf 15235113123)) (node (lf 7449862223) (lf 7305631313796454940698) (lf 7449862223) (lf 7449862223)) (lf 135255903944894) (lf 837755297430192156)) (node (node (lf 3959873587) (lf 9150566957436944203852) (lf 3959873587) (lf 3959873587)) (node (lf 48934106603545) (lf 7969885260326791331908) (lf 48934106603545) (lf 48934106603545)) (lf 3178801) (lf 126456051843126)))) (node (node (node (node (lf 1204357) (lf 126456722931776) (lf 1204357) (lf 1204357)) (node (lf 105015777091735) (lf 981902372954128470) (lf 105015777091735) (lf 105015777091735)) (lf 136354006221012) (lf 3195205)) (node (node (lf 12013723795) (lf 94564443029548) (lf 12013723795) (lf 12013723795)) (node (lf 106115221553312) (lf 936836688792256520) (lf 106115221553312) (lf 106115221553312)) (lf 9003074083391570215076) (lf 3408249)) (node (node (lf 15944730714125) (lf 7896071254737473241142) (lf 15944730714125) (lf 15944730714125)) (node (lf 58829979623499) (lf 5903633724897170210836) (lf 58829979623499) (lf 58829979623499)) (lf 2023651) (lf 1026937269984591896)) (node (node (lf 1400875) (lf 8412697187890150195264) (lf 1400875) (lf 1400875)) (node (lf 14698569875) (lf 7231916400593078714404) (lf 14698569875) (lf 14698569875)) (lf 3195149) (lf 9150548916650155622428))) (node (node (node (lf 11074117765) (lf 125358016593996) (lf 11074117765) (lf 11074117765)) (node (lf 66524279136281) (lf 1053968763756265568) (lf 66524279136281) (lf 66524279136281)) (lf 999920078253867162) (lf 3457357)) (node (node (lf 116558232961156) (lf 963864884700430380) (lf 116558232961156) (lf 116558232961156)) (node (lf 8338874188302428700867) (lf 891813885987192840) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 2040039) (lf 774704900767711256)) (node (node (lf 1319063) (lf 9150539923744552026166) (lf 1319063) (lf 1319063)) (node (lf 1495239061920055308) (lf 7969741118750436147220) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 7986667575) (lf 10469572636)) (node (node (lf 26941055082509) (lf 112156629106760) (lf 26941055082509) (lf 26941055082509)) (node (lf 9003002018649834406084) (lf 7231952430489609371686) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3227927) (lf 116559775957036))) (node (node (node (lf 352267) (lf 14630518874) (lf 352267) (lf 352267)) (node (lf 105015911276715) (lf 1103483074916057126) (lf 105015911276715) (lf 105015911276715)) (lf 14967070935) (lf 3539287)) (node (node (lf 48929945346069) (lf 1026926274868150324) (lf 48929945346069) (lf 48929945346069)) (node (lf 117111747289221) (lf 6051198665889813790732) (lf 117111747289221) (lf 117111747289221)) (lf 15906726117) (lf 14630469656)) (node (node (lf 10625756967207516209168) (lf 102261024423994) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 8707800064226900869260) (lf 7305739397988488773654) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2007277) (lf 85768349843484)) (node (node (lf 4228243495) (lf 1117012562409111624) (lf 4228243495) (lf 4228243495)) (node (lf 135804250415255) (lf 7305793455477668479024) (lf 135804250415255) (lf 135804250415255)) (lf 3211553) (lf 15435874356))) (node (node (node (lf 2214731789) (lf 7896026213243641315372) (lf 2214731789) (lf 2214731789)) (node (lf 12819325111) (lf 855765297221763080) (lf 12819325111) (lf 12819325111)) (lf 15772459235) (lf 3359083)) (node (node (lf 84628054252200188107210772) (lf 117654187327540) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 126458200121538) (lf 7674539165976971395084) (lf 126458200121538) (lf 126458200121538)) (lf 1958097) (lf 1116992771199516696)) (node (node (lf 125905692565667) (lf 1053947873035092032) (lf 125905692565667) (lf 125905692565667)) (node (lf 12396644407632502292496) (lf 6789140497428692369440) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 3162371) (lf 8043645193033766928412)) (node (node (lf 12282388627) (lf 1117004865827766348) (lf 12282388627) (lf 12282388627)) (node (lf 66526426882121) (lf 7969930297422576746566) (lf 66526426882121) (lf 66526426882121)) (lf 3391797) (lf 12482838586)))) (node (node (node (node (lf 1597587) (lf 14227767368) (lf 1597587) (lf 1597587)) (node (lf 7010591510958326464662) (lf 1117010363385905238) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1794139) (lf 3227975)) (node (node (lf 29139004497941) (lf 7896125292435443646508) (lf 29139004497941) (lf 29139004497941)) (node (lf 5570601027) (lf 891802890870751240) (lf 5570601027) (lf 5570601027)) (lf 13208400242012121219142) (lf 3539321)) (node (node (lf 86322065875085) (lf 9150449851752004452406) (lf 86322065875085) (lf 86322065875085)) (node (lf 119860459299010) (lf 7969669061156398088212) (lf 119860459299010) (lf 119860459299010)) (lf 1859763) (lf 1117010363385823256)) (node (node (lf 102815948431523) (lf 1035933474257371200) (lf 102815948431523) (lf 102815948431523)) (node (lf 48933972369429) (lf 7453313358275015016484) (lf 48933972369429) (lf 48933972369429)) (lf 3162383) (lf 1035913683048071196))) (node (node (node (lf 13221798021) (lf 119860995244116) (lf 13221798021) (lf 13221798021)) (node (lf 66524816023577) (lf 9150639028225121796196) (lf 66524816023577) (lf 66524816023577)) (lf 14832853205) (lf 3260753)) (node (node (lf 47832447000599) (lf 1116987273641721900) (lf 47832447000599) (lf 47832447000599)) (node (lf 55530505183301) (lf 891820483057057800) (lf 55530505183301) (lf 55530505183301)) (lf 61030076604459) (lf 1026906483658555416)) (node (node (lf 1564827) (lf 9150566945342316298294) (lf 1564827) (lf 1564827)) (node (lf 121509793849541) (lf 7969849205141493235732) (lf 121509793849541) (lf 121509793849541)) (lf 16712130743) (lf 10469769244)) (node (node (lf 97318390292621) (lf 1117004865827602504) (lf 97318390292621) (lf 97318390292621)) (node (lf 9003002018649834291348) (lf 7969822193439333613606) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3408153) (lf 126455380754476))) (node (node (node (lf 80999653353768227677749252) (lf 15301640288) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 104466155389082) (lf 1103496271069052996) (lf 104466155389082) (lf 104466155389082)) (lf 53332690018337) (lf 3490139)) (node (node (lf 31337759301641) (lf 116553870278708) (lf 31337759301641) (lf 31337759301641)) (node (lf 954875284410613892) (lf 6789068428839538032652) (lf 954875284410613892) (lf 954875284410613892)) (lf 1941709) (lf 15704342552)) (node (node (lf 11208532131) (lf 7896161328929044070458) (lf 11208532131) (lf 11208532131)) (node (lf 5436465223) (lf 7305793441184017317910) (lf 5436465223) (lf 5436465223)) (lf 16577847519) (lf 1116978477548339228)) (node (node (lf 11215908654132681342992) (lf 136347495694408) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 9076798002144061571222) (lf 7305793459875714990136) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3227943) (lf 105565330604086))) (node (node (node (lf 3288473609) (lf 7822257251347178405932) (lf 3288473609) (lf 3288473609)) (node (lf 1581121) (lf 738672804676943880) (lf 1581121) (lf 1581121)) (lf 15772442819) (lf 3285391)) (node (node (lf 10404224881745549475850) (lf 125351037239348) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 48933166964805) (lf 7305631306099873546252) (lf 48933166964805) (lf 48933166964805)) (lf 1941681) (lf 105559559241752)) (node (node (lf 125355399856260) (lf 8412634137495366893632) (lf 125355399856260) (lf 125355399856260)) (node (lf 1728595) (lf 7305739403486046912544) (lf 1728595) (lf 1728595)) (lf 3318163) (lf 9150449837458353291292)) (node (node (lf 29140480991253) (lf 9150548947436481200212) (lf 29140480991253) (lf 29140480991253)) (lf 66526963769429) (lf 3522869) (lf 119859250413626))))) (node (node (node (node (node (lf 548869) (lf 12885491776) (lf 548869) (lf 548869)) (node (lf 1499191) (lf 1053958868151566420) (lf 1499191) (lf 1499191)) (lf 66526963769417) (lf 3473723)) (node (node (lf 1543675923) (lf 864785692898099244) (lf 1543675923) (lf 1543675923)) (node (lf 106115691389089) (lf 936831191234035720) (lf 106115691389089) (lf 106115691389089)) (lf 195719848542244) (lf 3391859)) (node (node (lf 120409073885339) (lf 1117018059967332404) (lf 120409073885339) (lf 120409073885339)) (node (lf 48933703852101) (lf 7969732107153134878732) (lf 48933703852101) (lf 48933703852101)) (lf 811091) (lf 117653516124184)) (node (node (lf 10846928735012479320070) (lf 8412670166292385923136) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14430150867) (lf 7969876233336327274528) (lf 14430150867) (lf 14430150867)) (lf 3178761) (lf 7896161312436369653788))) (node (node (node (lf 2483101701) (lf 15435874376) (lf 2483101701) (lf 2483101701)) (node (lf 9076653868811560468630) (lf 1117012562409160794) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1558297154224209946) (lf 3457353)) (node (node (lf 83417800140907063963435012) (lf 7896161321232462676012) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 14161584323) (lf 891803990382395400) (lf 14161584323) (lf 14161584323)) (lf 16577781959) (lf 10469212167)) (node (node (lf 121506572181645) (lf 1116992771199664182) (lf 121506572181645) (lf 121506572181645)) (node (lf 1679437) (lf 6789122476433113088020) (lf 1679437) (lf 1679437)) (lf 2007253) (lf 1117018059967332376)) (node (node (lf 128655344107691) (lf 9150611986836148224064) (lf 128655344107691) (lf 128655344107691)) (node (lf 1531272257522401300) (lf 7674737337554715590692) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3326223) (lf 8634112140179386712092))) (node (node (node (lf 40133852274697) (lf 136353669906516) (lf 40133852274697) (lf 40133852274697)) (node (lf 16644513974) (lf 1103500665357533196) (lf 16644513974) (lf 16644513974)) (lf 14832738461) (lf 3473749)) (node (node (lf 10256777044238822162438) (lf 102259413696564) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 97926090784102505085681668) (lf 972886377069330440) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 131407411962027) (lf 12214255640)) (node (node (lf 1318945) (lf 9150611981338590085174) (lf 1318945) (lf 1318945)) (node (lf 114912724033677) (lf 6051252714582900473878) (lf 114912724033677) (lf 114912724033677)) (lf 16577781943) (lf 7084324429206577840156)) (node (node (lf 1062944631225090188) (lf 1117009263874179144) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 103367511432038939215151174) (lf 7674728331454972461094) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3244315) (lf 589876))) (node (node (node (lf 94568470126724) (lf 136354743648356) (lf 94568470126724) (lf 94568470126724)) (node (lf 11732417495893935570990) (lf 666609712007053320) (lf 11732417495893935570990) (lf 11732417495893935570990)) (lf 12986944728738332016672) (lf 3375461)) (node (node (lf 48930482233365) (lf 112156629106740) (lf 48930482233365) (lf 48930482233365)) (node (lf 1630279) (lf 7674512144379207122956) (lf 1630279) (lf 1630279)) (lf 1957999) (lf 116553870114840)) (node (node (lf 12013854883) (lf 918839882200711232) (lf 12013854883) (lf 12013854883)) (node (lf 7449731147) (lf 7969903249436533407766) (lf 7449731147) (lf 7449731147)) (lf 16510730430) (lf 8486322014807327686684)) (node (node (lf 1466419) (lf 1117021358502264904) (lf 1466419) (lf 1466419)) (node (lf 53332287348821) (lf 7969930289725995352120) (lf 53332287348821) (lf 53332287348821)) (lf 3375405) (lf 119858981978166)))) (node (node (node (node (lf 548883) (lf 119859653066816) (lf 548883) (lf 548883)) (node (lf 93696104730989123407855638) (lf 8634112170965712289876) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 136903762043093) (lf 3277119)) (node (node (lf 10403094675) (lf 918828887084433452) (lf 10403094675) (lf 10403094675)) (node (lf 106115624272032) (lf 828750296124751880) (lf 106115624272032) (lf 106115624272032)) (lf 15369789605) (lf 3539315)) (node (node (lf 1286173) (lf 9150422830154240180278) (lf 1286173) (lf 1286173)) (node (lf 12101460473106039095364) (lf 8191183108030599725068) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 2023669) (lf 1117004865827602456)) (node (node (lf 15436406946) (lf 963875879816708160) (lf 15436406946) (lf 15436406946)) (node (lf 14698602707) (lf 6789149506826970382372) (lf 14698602707) (lf 14698602707)) (lf 3293449) (lf 8486457122796149047324))) (node (node (node (lf 4630618117) (lf 117661435084876) (lf 4630618117) (lf 4630618117)) (node (lf 66524279136309) (lf 1035953265466703968) (lf 66524279136309) (lf 66524279136309)) (lf 121510733373595) (lf 3244363)) (node (node (lf 85771907383428) (lf 8486457131592242069548) (lf 85771907383428) (lf 85771907383428)) (node (lf 15235342531) (lf 891809487940616200) (lf 15235342531) (lf 15235342531)) (lf 9076870067985174806694) (lf 136347495333895)) (node (node (lf 990878240020267148) (lf 7896161326730020814902) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 44535388872717) (lf 7969714097152671875092) (lf 44535388872717) (lf 44535388872717)) (lf 8121147447) (lf 100066027552796)) (node (node (lf 26941055131685) (lf 954875276826345544) (lf 26941055131685) (lf 26941055131685)) (node (lf 121510599237781) (lf 6789167522324991524902) (lf 121510599237781) (lf 121510599237781)) (lf 3277077) (lf 105564659515436))) (node (node (node (lf 9740205143287027277830) (lf 126458199326806) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1414164371814629418) (lf 1103489671851704356) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 52232909938767) (lf 3408215)) (node (node (lf 18143619768341) (lf 954868679756480564) (lf 18143619768341) (lf 18143619768341)) (node (lf 125907840311491) (lf 5534689831825006821388) (lf 125907840311491) (lf 125907840311491)) (lf 1071986469458493610) (lf 13690830872)) (node (node (lf 53330676293657) (lf 9150449853951027707962) (lf 53330676293657) (lf 53330676293657)) (node (lf 130305886822541) (lf 6789149499130388987926) (lf 130305886822541) (lf 130305886822541)) (lf 16712130745) (lf 8633850931400998748188)) (node (node (lf 7449485359) (lf 1117010363385823304) (lf 7449485359) (lf 7449485359)) (node (lf 122610110881991) (lf 7231916403891613597738) (lf 122610110881991) (lf 122610110881991)) (lf 3440925) (lf 14630469684))) (node (node (node (lf 918828892453707908) (lf 94564442865708) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12953575611) (lf 693635708220506120) (lf 12953575611) (lf 12953575611)) (lf 7181492323) (lf 3506533)) (node (node (lf 31338296188937) (lf 1026937269984591924) (lf 31338296188937) (lf 31338296188937)) (node (lf 98531217821735768159698950) (lf 7969669056758351577100) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1958119) (lf 136347495333912)) (node (node (lf 8338730055520019054755) (lf 105559559307328) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1712209) (lf 7674566195271317061658) (lf 1712209) (lf 1712209)) (lf 991329) (lf 837755299040804892)) (node (node (lf 3691405347) (lf 1026932871938179148) (lf 3691405347) (lf 3691405347)) (node (lf 53332287348809) (lf 8781541999571487998020) (lf 53332287348809) (lf 53332287348809)) (lf 3260721) (lf 128655075131446)))) (node (node (node (node (lf 1335429) (lf 128655746220096) (lf 1335429) (lf 1335429)) (node (lf 101717107859607) (lf 9150566962934502342742) (lf 101717107859607) (lf 101717107859607)) (lf 136354006221012) (lf 3342661)) (node (node (lf 14161207443) (lf 1053936877918814252) (lf 14161207443) (lf 14161207443)) (node (lf 1597507) (lf 972865486348091400) (lf 1597507) (lf 1597507)) (lf 1892455) (lf 3424633)) (node (node (lf 18143888187405) (lf 864791190456238134) (lf 18143888187405) (lf 18143888187405)) (node (lf 99739700883462732043010058) (lf 6789077440436839301140) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 2023635) (lf 1035944469373550616)) (node (node (lf 58827831877675) (lf 8486484164185122619456) (lf 58827831877675) (lf 58827831877675)) (node (lf 8043744303020015894674) (lf 7674638258362913259556) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3244301) (lf 981870487116922908))) (node (node (node (lf 13221601413) (lf 126457528238156) (lf 13221601413) (lf 13221601413)) (node (lf 35737953542169) (lf 1117019159478976608) (lf 35737953542169) (lf 35737953542169)) (lf 999920078253801626) (lf 3490125)) (node (node (lf 954848892909928580) (lf 9150548925446248644652) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1613893) (lf 936849882931986440) (lf 1613893) (lf 1613893)) (lf 2040037) (lf 819740897712504856)) (node (node (lf 1564833) (lf 963870382258569270) (lf 1564833) (lf 1564833)) (node (lf 114912724082885) (lf 7969786154746709934100) (lf 114912724082885) (lf 114912724082885)) (lf 2040055) (lf 116558702215196)) (node (node (lf 1351106279510458404) (lf 1026932871938015304) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 9003002018649834406036) (lf 7305739406784581795878) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3277079) (lf 117659287601196))) (node (node (node (lf 614411) (lf 125358956118106) (lf 614411) (lf 614411)) (node (lf 105015911211163) (lf 1103500667370799146) (lf 105015911211163) (lf 105015911211163)) (lf 1827035) (lf 3359067)) (node (node (lf 18143619768329) (lf 1035933474257109044) (lf 18143619768329) (lf 18143619768329)) (node (lf 125907840311429) (lf 6124985642184786214924) (lf 125907840311429) (lf 125907840311429)) (lf 15906726093) (lf 786456)) (node (node (lf 12953329821) (lf 1026922976333332538) (lf 12953329821) (lf 12953329821)) (node (lf 8707854107422429315212) (lf 7674674279463350894614) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2007261) (lf 1026906483658752028)) (node (node (lf 7449468967) (lf 125351037239368) (lf 7449468967) (lf 7449468967)) (node (lf 122609976533143) (lf 7674728336952530599984) (lf 122609976533143) (lf 122609976533143)) (lf 3244321) (lf 15704342580))) (node (node (node (lf 3288473613) (lf 8412535047308448284716) (lf 3288473613) (lf 3288473613)) (node (lf 12819325111) (lf 936830091722391560) (lf 12819325111) (lf 12819325111)) (lf 15369789635) (lf 3441003)) (node (node (lf 84628054252200188107194376) (lf 1117010363385823284) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 15436792007) (lf 7969687071156861091852) (lf 15436792007) (lf 15436792007)) (lf 1958065) (lf 102259413696536)) (node (node (lf 94569074278532) (lf 1116998268757803072) (lf 94569074278532) (lf 94569074278532)) (node (lf 12396644407632502259728) (lf 7969732118148251156512) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3187075) (lf 864776896805077020)) (node (node (lf 12550824099) (lf 9150621000632472748108) (lf 12550824099) (lf 12550824099)) (node (lf 48934106505241) (lf 8781623065464292442182) (lf 48934106505241) (lf 48934106505241)) (lf 3424565) (lf 112162668904506)))) (node (node (node (node (lf 1597603) (lf 14362001480) (lf 1597603) (lf 1597603)) (node (lf 9076653869361651925158) (lf 9150611998930776129622) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 52232909840411) (lf 3260743)) (node (node (lf 46731190542357) (lf 918828888426643500) (lf 46731190542357) (lf 46731190542357)) (node (lf 5033746499) (lf 936838887815544840) (lf 5033746499) (lf 5033746499)) (lf 13208400238163494748198) (lf 3187075)) (node (node (lf 121506572230805) (lf 918834384642572342) (lf 121506572230805) (lf 121506572230805)) (node (lf 128656552321218) (lf 7231817312605183361044) (lf 128656552321218) (lf 128656552321218)) (lf 1728691) (lf 119853210615832)) (node (node (lf 129204227498147) (lf 1053947873035288640) (lf 129204227498147) (lf 129204227498147)) (node (lf 48933972254741) (lf 7674674287159932289060) (lf 48933972254741) (lf 48933972254741)) (lf 3211535) (lf 1053928081825988636))) (node (node (node (lf 73735) (lf 14227865684) (lf 73735) (lf 73735)) (node (lf 136902151184567) (lf 134701180551176) (lf 136902151184567) (lf 136902151184567)) (lf 14832853197) (lf 3342673)) (node (node (lf 47832446984211) (lf 9150638997438796218412) (lf 47832446984211) (lf 47832446984211)) (node (lf 55531042054213) (lf 936856480001851400) (lf 55531042054213) (lf 55531042054213)) (lf 1630363545429098570) (lf 1035913683047514136)) (node (node (lf 1826971) (lf 1026920777310273590) (lf 1826971) (lf 1826971)) (node (lf 112713566560397) (lf 7969876226739257507860) (lf 112713566560397) (lf 112713566560397)) (lf 2023655) (lf 125354795368476)) (node (node (lf 95119232770189) (lf 963886874261880904) (lf 95119232770189) (lf 95119232770189)) (node (lf 1761367) (lf 8191183122324250886182) (lf 1761367) (lf 1761367)) (lf 3490073) (lf 128654404042796))) (node (node (node (lf 81000833945388945089052676) (lf 15435874400) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 102816283967642) (lf 1103500669115629636) (lf 102816283967642) (lf 102816283967642)) (lf 53332689952801) (lf 3318163)) (node (node (lf 48929945346057) (lf 119852807815220) (lf 48929945346057) (lf 48929945346057)) (node (lf 1026932878448541828) (lf 7010429357724455305228) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 1941677) (lf 16643981336)) (node (node (lf 11476967587) (lf 954865382027067450) (lf 11476967587) (lf 11476967587)) (node (lf 6376005711) (lf 7674728322658879438870) (lf 6376005711) (lf 6376005711)) (lf 16577847487) (lf 7084369465202851627036)) (node (node (lf 1369129474381430828) (lf 1035953265466703944) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 9076770979996205891734) (lf 7674728341350577111096) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3260711) (lf 12214403126))) (node (node (node (lf 5435957257) (lf 864785691287486508) (lf 5435957257) (lf 5435957257)) (node (lf 35738356228129) (lf 828744798566531080) (lf 35738356228129) (lf 35738356228129)) (lf 15772442787) (lf 3309935)) (node (node (lf 10404368996933625331722) (lf 126450683084852) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 40136939708425) (lf 7674566187574735667212) (lf 40136939708425) (lf 40136939708425)) (lf 1712305) (lf 1026926274868150296)) (node (node (lf 1026915284114751620) (lf 8633995066380284166208) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5839167571) (lf 7453313356075991760928) (lf 5839167571) (lf 5839167571)) (lf 3350935) (lf 85768350007324)) (node (node (lf 1387139475112869924) (lf 981901273442500692) (lf 1387139475112869924) (lf 1387139475112869924)) (lf 53332287332377) (lf 3359031) (lf 12483035194))))))
set_option maxRecDepth 524288 in
private def p19956 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4940344cc98cd619642114cc7888e13742ad852502f1331601180489987006c0574cc180460c24197804b197f320402f4377861a012c2c8863f06ed32f6269855a899f134c27684ce9977074c63d4cb989ba301265bc29905d532d626e855a8bab054c02f85950ba932ce15183cf05e132c62da80fe8553162c2d68c770552012a657c1eb049d32b6197805e82a315cc0a84cab88860eda654c46302a5329e27d855a994b007c16f4c938a46156a2d7c39f015115e62d78578991f006c00a8176990b110c2ad4c798af617ca31cc62b0c71307e2a085648ca7194c3454c178692156a352c34700d51a8615182e0855302a41f480c2854f0aa415385208d3f01246328ca0869f0d3c2ad4699877e1062348c0d7194108961e982f6843b087428c82248d1f0db42744577808a15da0ccc055033117861af85e083c307340f0468d83aa324a344c08919091a0e2238c1e8d0300e460b467f80a2323a33ec03902ed013601f804c809300fc024404b807e012a027c03f009d0186028806081ff014c07f42ed808a0bb202ec05100b90c6602b831885d7011417542ef808a0bba080c0530201062e021818a8313010c0c440c78082031a061c0410185031602080c4862f015c18b405f80a2017a335c6990d11194634c86508ccb1a6433545ad8d2216b2315c69f18f115d634f85748c271a7c31545fd8c2617f22f5c6130bd5174e30985d28b83184c2e0465d8cca1972329c6650ca5192633286488c6f199431b46298cca18a22e8c6650ba119e634186788c6b1a0c31a46278d06189a336c6830cd915ee352857a8ceb1a9433a46738d4a19ca308c6110d01198630886608c7f184431f46178c22185a32fc65f0cfd176633e85d88c2b1a8430a450d8d1e1432345c68d0a191a16345850c8af71a1428640138af6004a2bcc579002515d62ba8012994713b413781aa9943022c060c0410181315629d8c54983b00e460e43b78a4e0eda24ac52509290ef629383bc8773149c1dc43b58a4e0ed21ddc5270775154e2918552993f0aac17840fd80a6022408880fc993b11f401045e98d0617a264dc4e10ab532660e6808105020772351c4e506a118e631c8374889f113c351826899170ebc05c463189da15aa2efc5170ad1170e30886308b6b1a7c2e145a384161f72171c01d05c5066e2ef819a80e3168c03845af8cfa16ba2d0c03f00e200fc2d086910b6a322c0604c978502054264ac4a5031d31ae30c85868b3b01c4635859c8c37186c316c6a10c59060601f80710b3a1a7c2c3804d000a060263ac07118ea030a649c0531925061e10681869927022c106862099230c9c1b94c8f804601822d3c5a700e1323601f80d70185322e103818c98f31674038418183020622351cc8b00e11a1e35186870a19319e0f1829083c30a040f045e188be0dda0c3c03f18f2197c2f08187001a00146334c79807e163c2dc8c789917168c307c67d0c1d179632f85e487c3117c1f04c8982be0712311c6110c45314662885e28aff15fc0384c8782be05da2cfc59f00e131a6126807118d203f21f0c35f00e20ddc1f0859c990b009401f807b0222012c2d580a69907152c1234c818b16165a0ccc24d033131fe1c1844d084931f631f86110b351a5e34c86968b4b169403846438d46190a638c1eb040131860f582508bc707ac0ff45ab8b561a842c445df80e2177c2f145dd8d2217722c5c6910b151886020807118ea031a301c6a50c05165635085948bb7143463086668aff167434f85928afb188c038857f0b4d15de2ed85e10aee15f42c3862118e131ee2d0807098e331c4026461d8d22187263cc04900060302639cc7300e131de34885b498eb16d434885a098e7168c60880c08be315f42f84c71800e0bb262dc12118b516c634f85b098df0104013807b01ae31b60248c5d80e231742c345c98cfa17222e2c6a10b8931ae2bb863906e5186634f861898d317142efc6a10b3d16de2db867d0bbd319e060804918cb16c434f858698c7175435085aa98c31a943424c5f8afa17820c0c5e100e215f42d2417982f2005c0c04c5d8d3e167262dc03300cd31660ae818c98af006400f81768c0313bc2b345838b06180262ac527081e154a0b4c16702d21482629c0fb0231314634a85f58d4617d21e3c53105d20f1a627c53d0a4608fc2a94c4d806a05ea2ffc6a50bfd312e1c083a2989310fc2ad420f817a083a344c6890a19311e2e786458d32191232bc5370acd16fe27b828c8b0316042df45858b0a195c2114c458c82310e35286569883143c2ad4c3f884a30f628686590d321a22326c6410d4a193261dc25b04ba07dc0d24c398b9e17de34c85f6986f0e0c2124c3589e2156a619c4f7052130c600d801d090130be0b681a4985b14d41f980bd079130ae22184e105a60d42614c3e9184f0dfc1d04c2582c2057c12f4c2382be0692610c26f04b5307e0ac81370519307604880ae98370aac18e4c19811a02ba60bc0af003605f2305c69f0c153056179854505e1304e30f8c118cfa16da0b1c16102c61482607c541143930361ad83749817148c29b855287c31a7c31c43db87c2145c1ed4c07854a301a604c2a305e5301e19b831c980b111c2ad4c0382ca068a334c6a30cd1300618a8428871b0e2c1c6802097ff05940c94bfd889a2fee1c1842297f30fbc1b882e9061d) (ReplayFast.packedGroup 6 0xfec1f387069c7310fc09e8e2f9c5e156a71bc5250ab538be28785689b5f0ff41f388f69b3f0ff41ff86ee8bab01d42ea400780fe001a134c2bd1b3d01860e88268805b00b4030423d847a36ba656c0791959330603c8cc0833307440cc45e1810617820f0c08103c11a2607186889bf710f47174d3d805637ea67fc4411a7919fe039867e985f135467f44c7898e30ba67dc321063e007c1588cfb0351001624d80049c6b041c21a851f04bd38ce28c82589c6305cc0dc4e2f820e38726b8c0a31ae138b633284869c57139c714c2711b69389e00d801502f93896632804a8aef06bc64c4005800a15da711c541071e114c1ec4e2188a602e25b8c039016d2c061618d3a95ef2bdc5808b7081db03b45364e1f85860afc40d417b82be05ea70ec3890869386e25182f29c331cac39f81730e59385e0b4818e9c2b06f401b80669c2729e406e8b1c9c230fb41f983f91411383e2938e0d8a46106a705c443077538261c083a08bab00ac2ea4e0782ee125257bc11702222bda702c5170a3e089a701c33d0ab538061e280c29bff12dc2084dfd892605f26fdc11700ea017a6fcc5ad0b8d175608b85d49bef146c1dd4a9195222a5417d8a928cc30bec5434061836a0182228c4510cc216ea1a7c34d069d37d632585fd040937ce03e81cb0c5631d42c38003009137c61818b4297cf0c0c5f34def861a2f8a6f6c173040a2e166bd848a97032e041818b7c97072e0c1818b849bd702c46f4c52509c230126f3c54d0af61a4a6f2c51b0a2a0f7a0c3c1d5030d378e2fa820496db110c6814afd8672329a579c2ff17bd2a2e5458b6d022a2bf2545c11702222bca537c5251afd29ae14f831694d329a45388a67022629ba534ca6914d604545454a69822e04445344de182e6122a6efc4dd09a60c7a176cbdd15690016008800505d93776014804b059218542c44ddb88d612126ecc1e305292f76181830917b9375e271855a9bab028c1d34cdf8532337a6e9cc7903fd37466878d209b9f2d3455080d716ed373630a82c681b303645364b49819e29fa2dbc5b701de035c0718b168b6f16dc59380dd162916de06880e91691031e0c585b7018d372e13782909b9311042ad4dc7814631c42fd86491ae137166b28c709b8714c432983c69b8312dc0be464d86fe37043268c2c9b83028c68f40078b1a187c18182eb000e012a2bbc577031136fe22283b49b7b006400f838d077136ee2548d489b730a9418e4db78112045407f4db58a86159a6d9c169031936c615985209b5f08dc3ec48ef85b200e424a44c58a421314159831e8f1b19e425f47578cf2196a38ac6750be51a762fe869d0a991bae37587150d7a028c3c64715813a029438a46eb8dd61d5c04f88ee987f07b407d8c3e9b5b13c432b4dab89de14fc2b24da9857e369e23684848a07140c2828d689b4b150c13885689b470e3c2198d1707c5368615e848482571564096812b006601aa6cfc46b090a0cc46cec6370cdd366e2fb86651a16080268ac46d1a2a12fa6ccc46d1b2f199c33a84be9b2b139403281c485c700541714d93806e01ba6c8caa3176a0bfc5db4d8f88da36362438d0f9a1e19c26c5c4430a4e32d2300c53f0c01362613185669b0f0b0c6c2c68b1b0719241d04d818c921a2a6bfc4db0ab535f62438d7b8cda17e26bcc1e9013a08026bbc1e904011a6e324869b0a9935d62368197098135ce1ff8c4a9ac710f46b14b359ae6037c1068b349ae729d406f8b3c841f14d41074d7186fe0fb41d14d6f88da065c6b6c315098535ae1c083ff014635a61d18d67840235962fe864a9ac70e2421c4d618ab204b26afc6790c0d357633684849ab711b42434d598a76154a57ac11702222bd26abc4ed0a012c0608a8b008afb15f41754d5582ca063a6a9cc650181354601b806a9a9f210441682bd103935360b5816d0a41352e290816d04bd35260ae818e9a8f022c63a4d45863e0c946a1c43f0171031606f80c49a8306ec69fc15f034534f61c78cfa9a7711b42444d3986560ca45704d378c8a19da69ac2410aa5337666e82ea9a672ba406f8ace9a63008c195805e9a5f107c18b4d2d861a0c245b04d2b807202d2694c07f06b631d22d7c0310b5d16ae185839f0b56012a693c08701162b422d5c5ab01510d2e1a584df00d531d60208c749a4b00f40104d23879e0bda690c46b090d347e1bf83e707453476339866681730e3c21a40b3817200540594d1b87120ed268cc40f1a19345e15582f29a2b1214689c6650ced0b9626c855a85b70b6c00c82e49a2300dc19f82a505b9343e2fe81fe9a1b10f41c483b69a17142424245078c8619a42428507074134261c483ba9a0f041c0974d05870e0ee2681c387076d3406169849499ff11d42654cfd887e0c6c2194cfb820e10d267cc47908ee008267bc389086533d60d084cc99e7068412c4cf183c61402677c46d098533b626f855a99d70e042144ce98a8215b2673c2a305e1339601b806884d309341344c6b807205f2176c2ed18d60132671c5b10b25338623d84ca99bf00a417f82ed19bb31ac0254cdb8a82159a66cc20d01810f5e15183d705e1327623f8c9c99af12042904cd589e6156a669c44319a3149c2ad4ccf888a156a666c2af055a14820cdc05503a2066c2d380110c460baa634c05503a231a20cdc05503a209340cd4ccb8692)) (q (ReplayFast.packedGroup 6 0x1e361998e85038e0c44437878d1115227e2fc866d1a41222e21f8c931b351e3621f887509ce3a0c649878c911334dc25f487783d221ce299857a8f1b02946d588770f1a11b425f86770bee1994439888d1c962472439c0a51ca22204439478d934e268c48c846f0f1a394243bc0a51b5615c443b846d097e19dc2fb86651ca6221643c888182e6356a43bca3b1cf6251c237878d1aed21d6620856490df10fc649886e90e315cc3e8486f9d0a234a3c2c2350dc51e0e0f481fe8ee710041fe877e8e8f25143a388bc8ed7359c6b846b59a2612fa342c5370ac90cce0e38e850c660ccc7418dab0d0a1ad44588a0f1266282c4c5875f82e611ac3a5cd7d0ea11ad6742880b1d061ad42b988ab02e61d2c2fc89310ea307a411581fe8e9711b4745474783d208ac0b981fe8d6b15cc5014685838e3a143198333119e15cc47646339b820c7a199c1c70c663a147418dab06661d4434287830e9e1e9c3b487a30ef60b0c0b9846b03d208ac68784888d0b18cc7428e8306221d7c34287790efa1d1c3b9846d0a6e05cc2b28b0109ce365a342c3111d063a14319875f0ae61e14236874b10ea0b0c05188e90d6a05cc58086670cea12fc27385650a5214dc2a0876b0f2a07a41bf86848f0b18cc3cd474b88da1d2c3b1878502e607a41158537111207fa3afc5710ef21d1c3b98e8f0ebd1d463198e850ea215cc3aa4633888233ec71a43339d0a36ac0e3831110de21c4319897f111626944d482c302e6016c23583331b3a1222319c3111d0602942b98a3113e60b0c45d805b066618cc4a185f71ca521c60e3886f014a3a147418e7d062221c443b887511020b0c47485f90c8e0e9c1d283e50a160dfc711820302e62212440c46d13022444440853703d205cc2b2820309ce1e363c685f890eb3a0c73e889f058623a42fc8647074e0e941f2850b06fe388c1008203045605cc43a48e98cda369a44fc57308da3a14188889f02e63a242918537063e159415882b309ce148425f81e70cee17dc10148778622071c7418e8510de21c46d588d5134e268c29b846f0aca139c25f86770cf617dc31b887691ab15cc42e48899d2a17e243bc0a511aa21dc02d8333057625c4729892490ef21dc729888891ab24ac729897c90e336ac4ce486f9d0a36ac188886f11d221c448289090586016c2358e6e90df0c4446a8e97058621bc02d8e9090df21b42b9886e9d2f23342b988e691ab23542b988fc9d2b19e4749c56509ce12fa748c3331b3a369a747c17303d208bc6878b009c6b110471a4db1856236c2745c66d090d3a1e25a89de9cf7251c11589a69b83007c00c8dc09cdf0ccc74386329c9705cc0f482029c0f07c4135825a9b830acc1528e06885f0b7424a442d806a01a20e3c19d1cf610b47258c93085e097c0fb831f003201a46e081c69c9739bc7258e7b06223a0c74288d31d1e3a2c3bbc56f0ae21dda747cdab133a2064607c0a50ae628dc4a2846f0a6607a41158d770bf217cc33c857b097e0dfc2738c0f0ac92676052856f0ae2245c4ce81e90a5e394423785f90be619e42bd84bf06fe139c60f898e9d1b142c1d24cef8c920e9a216c19d19de10b4737ce851cdd39c6479856f11d933be0ce842d19de392e7428d9a99df33bc2588e7b06223a140ca88d31d06392c74580a5103215cc51b894508de07a41158e8d0985392e2b78571133a1ddc48b846f014a394438a84c299df06540ce8e7b06223a0c7428cef1b3739c42b78e4a99df234c6cd8e8919de0294745c7a10ae61df2677ce8b1342251451981e9045633bc746c71504013a2e2b989a719de0b0c33b867b0c8a18dc1d3846106613a264c0857313e9366e2b8856f11a6266c3bb891712f633bc16180a5045e366c33b4e878cca1212134c37104d13a161378e2f0ad210bc727c519184113160528e4e885b148c29b8e3f1926159412a842d09893a0e13b8e818a8615a273fc2c3184d39f6155831e9cf7110472bc1071cad06760ce82791c6738cc2b44e7987d6286a73ac13d04b138e60848434994713d42b2499f8a821482390c14d02921c8237fc6ff0ef1067671c819c84db111c136419d9cca267c0ce8ca31cdf390c4c2499f833a39bc0ca8311194636ac73985290a82150c73a856f0ae2245c4c7899f133a07a41bf8e7788de397273ace711cc615cc5138a37128a0e0423781e91cb9398e4cc89ab1342264448e83811cc539ce13c85689ce326b42b98a389cdf328c469ce6f0ade15c44694e6f920615cc46c4e6d803a006405a4e6b803205f2734c53b07b1399e324866e9ccb06ac00f83249cc72ff40f4846f1879398634a85f50c86080428583a29a6f34dc1d14e5f81f2096a71dc3ff1c75328e291832505620acc6514de39bc61a52622c38119d631141d04ca38a6e148412a856884db09e4717425788d628d20cec19d03c6095c13683390a02328c12d85190ad109b62ad826d0a26096a12bc25702660a4272ec66b0cee130a72cc15f092938e671c8e589cb70ba45a04e59887e395e21a8e558a22156a729c22b1aed39461178d769c9f17f46bb4985941215c44c24e4d93ba15c44b74e4b8ae2267a35dc0a3014a1aea689cd13090d39261fd83fd13c51bfe0a586fe9c8f08bc722c23b0d8d37d66fa83a69c8715cc2b7898c9c830fec1f3896a9c7f14dc2b44e3d87f60ff41f389ce9c77) (q (ReplayFast.packedGroup 6 0x1304236846f134516f62fa85bc9a2702f429a838319d7113463f890992120f22622cceb0eaf1d5c25f4c2d803e0e5a51bc3a51cce369a515c1e9045a35aa475c8eb1c71284e0b98782942314dc69a4989870611344c48c7e866312dc19849f99d1225ee2b8897a937f07a41c08d688e231c444df83f30e091c6e38d89c907da1c224fbc409138d27b620188e093d3139c2258684812f025c066493d92122ff238dc3e908061c6a388c3ef08121c42475c6590c8a38223c2c383089a30b23b5c44b097e139c342474f81461daa198c3310e1f1104537457988963a4a0f7c4e70ac9029e0f78579014d18d60518d72866337a44d583311b3e39c4469870f0ade23ac31a88e48e1f239c47088f912020aec1c08315142518d647d890b070218d234dc44b0a82283a214c4231a2610a2198ccfb1bd227a434d856f0662275449e8a2d123627b41fd82bb03d209bc3008a2b0a6611bc6c2837f1c7a285a198c56f13560e04387874f1c4607a41c085730ade21ac18a833112ee09bc30089e50a6611bc600474f870225244938dc10c691c3e2b78e8913f226f4496826f07f607a430089f70a6611bc2bd86410746028c387469b93d237a467d89ab0d3625144fa89dd1b52289c51c81e905761d3c7118e088e9f27d418a86411886108c2258dab0e9e28da34dc8550ae226ac1c08a11188a07a4297822f0f0a0e042b88d370d360aec4b78c01096211bc4ec4d3793b60aec34dc69b1c1131161c08d971286248c48b83150576284e1d08c450c8203e46218cef0896108a508c9f3136a25ec494840104de07a4297822f0c0227c42378de693d337a467d89ab1a6e15bc72189351402284c4f4826f03d21804508853308de30041c189fd1c7b150422c8a0e98030c543358659180134de4d5883e86630aec1b88330980334dc600463585760dc418a833187420cc431a86469c730e042124e37802e007c16e4cff88a633fa711ce230dc538d61fe87858802101438442338f8608cc3c24e2387fe100c4ee4dc1928a0fec4934da9944e0e045044d9f9b3e239448183fb11e5367e6d48d9f080e23726d4c8e1080223b26cbc9310802248a11cc2390d951b8e392870d07f61c62370cd830dc21b8c11986ee934b26946074d679ace38f438387191c2227f26b3cda91b2e359a6d4c9fb14120fd44e04d9787d610044e44d838de21bd637a88189acf27741f48a1c9a6f108c689c0f91a2534a620c83b49a27112c677470788160fc420387069a1f0e1c4cf43f99a1e0fe420689c89a1f1c241fa871a99f7040c4c648b9917231fc45b41f983ee07e40104cf180ae34a23eec6cb045a1f72677ce4f141d1bd611c86f499a309bc14746f5845608dc37a46f1845e08ec11c86f0990b0c941ab4c0f928a08ac4d0499d827e2672580c26f187528ee296852f126d131e12c84c70a41283e137856894170a9418f49ab888a29ba4d4c37d0769269e1c3840f076926961178239122d26760a28c3a82ef058c0bb498d83e209dc12d498b832a07c413b82588c9f17d432749898cb219446164947870e251a484c6510cb106760ce89090641261e0a5811892ff1374649419d833a10f41c48e3892fb05cc3dd4947881e39a23a3c747134124ce40c857310c524ae28482029237289c2b989989233007400c80ae922b069412f491382e61ee2488c5710ade2042484cd8b0339241626e8c8491d3147412c48898bee199410188890911233e01d82de8c67136c3194889856e02641dd47a5887a33423d1c43d071200f43cac03907751d7e26d8dc0833b1d7c3ca819c8f3322240d2426d8706229a0e3c4df19e1067613681c70f46233c4c6879904da3a0c6d581c7064206743d248cf84da233a3c6c1730f1a356a467c5710ae628223d1c7a304db1d7c136486f83d2374a136c26d1b361e560e3879510dd1e9e1bf82bf1b52360c337426d838e09b43ccc7770f2b0674190477789b61e9a136c26d0ebf09e471f475b82e61eba136c26d0a8239ca33dca330ae6269a136c905038e23a40ce886f1d0636ac188890909ce09b4467846d097e19ec32e87770eb61e543d08bfd0f311d6e0528c0f0eb61d7c4d54777933a1dda467c8b3119e28ec299894684db1374136490984f215aa482c8e9038e0674469886f84de38cc4378324833b13740ce48e9838e0c82467c8b3146615cc73148b38ade15c44cd48b1831a12ba445c0a30745222623c8e5891070fec15f83a0910300f417045078586141a43ac2c310e723a432383a090df007c0d247a79b820c923d2c5711106261c4c4891302e607a41178dd08f4723cc2b888ce8bbf1c540ff41c7838e15642ef478d9af61d423bdc5710ade221a3b4cd67074d1d2605186b599de19ba199c2c30909071e199843f1c6e0ccc21f87691d0a1d2443a84e7038e0c443bd898713161ad4441477b86661da43a481c7108a10fc43a84e719260c443c6877a8bbf042413c85df08691e3635a857114191ad623681730d691dee2b888b28ed31f2c3a4c333087e38dc3a4475f83d202942378533097e19dc2fb866b1ca20dfc4c8475b923a246c48a846f06fe0fac444474f88de21ca3a4c333087e395c7428e831b56071c3c687490eb61d3c3d1877b0f4e1d7c3b44749887e21d42738e571d0a0c4439687a508da12fc33b8665110236a43a447a59cae1de42b88c930f49) (ReplayFast.packedGroup 6 0x8f436f4231847a1b12115c22b0f861f1411886c48e4f024404985208e3b110421946f183d607a44864239847608e2370c09507bd1ac62a88bde8c6b0dc43584233846618d2358c2bb07f62fc2357c4ed099908ce37882328d3714946e4467b970a07fa32dcb5f15060c0c5ae464f845a1b7a1ecc3df02860f6215ac1730f8107e615a81f88bbf0a8c17a425984de09622a4c46d0bbd109e34a854c848b0b0c12243318cca356a136c37f10e9091615f89bc83ef0e041364103888a0eda053c0a70662040c3278a331cc622ca083c15f1899040e2b780a70c9e0cc4731867a814f193c32d8e63014e15c4083846d0a92040c0f8851303ce193c4d28887197205cc4fc81ff0bf219b46d08e4c820f193c73188d2814f398c2a4864f020e289c0818903117a05cc053844503e207dc289851f0662303c3a385f9197219b44fa8321048a34ec18a8b9d056e1e540bf41078c9e152448188bd020e2c0421345498a92193c32dce631b3515262b78e630c9e1abc2b9888d084f040c0f3817303e2193c6c18d8e82071a6c0814257848e0a32081c64f1b36029c12b854902061114293864f08da196c2b88887132632e40b989f9062a1ac41c3854119f624544d284268d6315c44c98cfb131e0e0c437465b88da029c12b854902061114293864f117a05cc5138cb913ea0c5432d83870a8233ec48a8c0f084f03e4213465b944e11b450e8cfb070631e22efc52f0d6115e615b89a88a93040c3e844c7859a0eea081c56f020510962858424858b0fc41fe88a68207029c29385df070e131c05385df070e149c162854902062452162c0a70bbe0e1c16284450a4e193c4698d831b3615cc23685411972223448a8e8902e603e418a84278cb6196433b8579084d07be22581ee8cb719942fb820503fe026428487dd0775177e67d86e1058a1074053864f184203e439385df117e21e445b88b908da0e0c68945df81f205cc32d8a21127211b413781e91b1609644f58195062a1c74261822d0bbd196e63f86590cb619e43c6894913121ca23c6c38308da395c1378d8b04b224b40ca8d6c8e4f230c47b89890ddd1b8667d864f058a366c35780a70a4e193c23685731972264448e8e8903d23962357c64f11a5131e1378541098e336a162c2c50d37040c61046359b061b8411e88d8858b029c327891b04af041c12d8527071237ec2b08914814f0cc40538257058a28c450188fd0c6a2c0407c810714461a6c67d893e8d370e04137852f03d21804517846f0cd6300432c89ef084a111c26e844b1c5d18d605383311166095a162c56f04af029c3278331146628344838257160203e40838a29058a196432286350e4d0b1663f8e390d36287a12bc3310c9e19ea053ce63058a095c3c682570d5e0b140538cff0c9e366c2b888d308da264c0b9838119f621be48b89a50a5e21ba3c6c571110d1abe73182570c9e2612162c0a719fe095c2a0864f144e36a41628e630c9e28e423689030ace15a4273844b187603e421286590cb617dc33c874713161302162c2570c9e28e445e826f04ee26844a2878d1205095e2b786af014e095c731857305891bd609c828e858b1bd41c0864f19fe150419889ad0ace15a430084e7089630ec07c8425058a196c289867904b206544d146f58c9e33fc731891a8d5f193c13782b90c9e15cc13b826f11b226b448e817303d2356c37a86708c27399c70445938c26164a162c46d133232e42b3898109ce311215cc5731119095e3278e631c85029e6758b01020e33ec05382b9058a28ec12b8a1b116a23d449b8a1508da05cc0f4822f0702374a12bcceb19f6029c1628a3b057209bc1f5837f0d5e21cc4a186b10c02095a439c0a705720b14357837f07d633ec51d846d0d6221cc15f89228d6307a41178de68d5f0dfc1f5890110e60afc47042c5857233ac5808107014e33ec3278a39143a36a44a2846d0a6a240c0f4868b0c9235c439242b999d62c0408380a719f6193c5038a09115627ec4ff893108da28ec1c188ed02e602fe0f4822f1ba5029e6758cfb1602041c07c864f021e15bc05f80a70572285c49c8a2b0e390ae6580810701f20ae4516894914561ca215cc37f08da216c63f86590cca395c44240bf8ade27f449a40a791ee23ec35886af1216230c6d7837f089a31fc2368535140223ac484865905720b1405f86450cd6029c68f4d139cae1962675c64f19d6366c4c288d308da33ec4d28d130ae228ec443898f122e05cc1bf886e9a2728741bf8c79928a31e43a34ceb8c9e33ac6cd856f0ae6234c2368991111a0dfc0b98cfb123a07a429a850d0deb17f437a81fe99d7193c7214a018a6a02f467549fd93fa280438c8e111a2539a66b283a49cc7040c5804e59862a26726f0c1e9045a1d3a6b4c0a3080635a23a8c173057a1d442fc866d1bc1393e1618e4e921324242124e4f857e26d26c6c5370aa608a46c6464f84f2193a4cec5350706393a2c2c5850ccd193e4ce8e3e8793080432783c8988b0c546224c798a6a07a463c488986fa222272bc1e90a6a19aa729c53b088a251e1c3840f134e0edc01d82df0546251c0a183de8c5318a43374e51881e340a727cc3d17f9392e22289a68fbb0adc244422b8fba08dc11586c69c7b11b42604d4b82e606e471e8d5a922b352c48a4e3d8bd619c26b9c523197134de0b98d8e9347)))) (q (q (ReplayFast.packedGroup 6 0x2b8a254c691007e04d40998139026e2b3c5688aeb15be12a456b860f03b2014c2d3868d0c220efc1e284e915c6125c17b469186da0dac57581431a650dae1b5836d06ce2b8c5758b3d15c912a606b8ad3008212a4307c07d00fe293c56d44a9826e2b7c0ec813915d60db40998ad100a601c42d3860f0c2213a424b81911aaa081c0308ad8894b081c5068ad903a601540c6815d15aa06445338c6f06d612a4571408b94ce01ec56f815d18b236ec6a48ae30a8e129457681d906d6022c568813f0ad916863488ad08117022c02985a0962b316413a8d40958312941df801f05f22b8c1e2856315d5293e27f8ae68c43063400d80cc86330d6c14d83188317333417940c789ee2b6a005c041041a002c63d86210bba00340c5400b8012002c06348bd80aa074463d42a7854e34920aacc9905020552095c4dd025521ce4398ac106062fc2439c2fb05fe2b2a3eec7dd10e638d420684070e250ae615c88bc948b037c07580f1162926065288a4f065e2912082c441020912b64c084ad003e0be252dc52303c6092c2918527194a101420d8a5a994b148c0f1823099030db43154c7d8ade217263cc63b0b16013a639c03b016d08ce29182430466296a626c6c50da20294359437780fe0dda5b5cc7d06e51e3e01b8b6a8eb3003c17546bf8d7e1e3c051875886930d241bd475b92161d6a623c52104aa1342485c90b029e052c399490b9022052439e475b8dae1b2c0a686b28b6f1f143ad881281b316dc48580d914e2034c53d433d867a10ac6dc40bf8a5e02fa57bc37f07d60e8a516caf714591d5e18a8757084531162728c049517016c19a4a2195162882610c11302a5303e3018c609803007c00e81fa97bf137c6494bdb88860b4c6fb807697b311e40ba807697af114c60f4bc3990219fa5d3c527082d25f62b788c08dc715bc36b450992fa2172205c50903fd10163718ba7080a1034205852713812e9e29185270fb91b8e5d385230a4e1b8a5d3cba70a4e15bc3894ba787fa1b5a2edc5db090900460088188973b2704052877e970b0d1c672493980fe24e25c0c0a50f012dae29285270d411e46502840b0e2d1c8e1fe84050e451d763c880a30eb924762b9891c96bf07ac0cb825296bb04e40998cee96b709bc71f813919a12d662938cce969307a46c74b3d879e327a59ac263049d2cae2738d88953f2a7c1828ba69653005c652406f806601ba592c033004202ac0374b2188860b4c1da4b1f8a8211642b44903827e240a57dc43f086515162a28af1879a36ca55dc685028a195a558c3871a060ed401d8c188b0b0e0423682c3090a0c542c24a83834204fc12e490788f6241a53ec445077528e62758ce0800b0dac002404d80e60132519c2730ad128c622183bc945f28bc08a811115f528be578811716d528865108ae2945b2ba45928113165d28a658f8113165128865958113164117be43382b50fb105560aa85d90bdd26a651080f11351288655080db14f9287e04580c2943b1c9c0574a179a9a068a072c0230095036607280d88c2f20dc02d87bc81b3051c2db80d9121505fe01e802105a205fa105c01f003a07ec153420984122edc1068bda8413082c1048bc28b37185c2cd4a15810632a2506c1650319282615582f893d713544f54a0389be070a500c08d019927fe0528d7693fb10f471049f983d208bc3a7417f807a05fa4fbc4411925252626b8c928e3b114c38e4085810a0dca279c4c9033a252427985110aae10d2279c4f3099225240d5801f18920c7a4fac0250112044403d80ff1172012a14fc363053e0baa4f7c08901fd05b60d381a302da132a2d5c0250b5527ae23a84cc935b10f470e46258c8618924d4c0d71699268e4d18c70934b35dc4d1cd651a3d26460518b1c931f07ac2bd498b89da30ba4c2c4d919e92606256818e800f0d7400340cf819e23aa483c4d3120d25262648e6480ef1384680402d80ee00b24a2c43d1a350aa606a82a88d1f0764347493f808231ca1aac0d116690d4e1aa855906a524e61848029009524d606b800706063044646800f00063372496c0531a8d24860528c70923700ec16e491798a630e463849158702027c1d18c4718a5243647d8b3b157203445ac48f9899a300c25748b98b8a1622443c38107491e36443878c885f00ec05a423d88f210ba11cc8ed1c1223e2118c23d117208e411841b7832e06da485c5b7151e2d2453947158e2a1302484c2d107160eea483c4eb099910be26d842e9207051412d4901832e093a47ec02f195906a60af81a891f7384c07480d3151123de26d847509ee1332217c017003e10ba461c8c3165e29e406b8b1c91d7021c06148d983c60722461c8bf1512038c5a548bf819e034454b42b183c606ac0e1422385620c7210fc2230282087a443cd97080e221a0fcc51f0a3a07e245cc2390f8922de12686c891672ac45eb82ff17b1229e5c08a8e911b0c7c21c4105820a10d2443c92112460ff449348859056218c1b888388e8f1d1c59e487983ea1482383c02500950fe638383f883eb07cc0fa46a5806e1a9238ec38f0e3907d60fa802090e721cc382840b138121ce20283fd0e1121be0218df28fbb388c37189f714111e5634a8643074238241bf8a14876f11141c6802101560eda3c6cdc112691d1e5ad80d115751c4671d87108e5307ec290423d9032) (ReplayFast.packedGroup 6 0x15cc44a45ad88d60cca2d5c6f50ad116861c38d03076a00ec16f82a307b1135e26b8c048b3b09bc37a8a0e81871354061459b83da1a1a173c2e707bd00be01782c70b36017a2c7c92b090d102e0b986690bea102c243457787ce39fa0bec17902fa137c644454581c627d2286c46b0a621432274c1eb0cf513061398b1e821b043409f8432895b12b4260883489a300ec73682e08983353c25682bb104912b670f8d4e89571afc255809f014a1bb2255c717013a23c2254c0a51be90d661ac843f064a0d4a252c4ed1c51128e0738a1518c616ba22ac0890b550f861b28d2e878313046af824e86f31364649436d89be1e921b5c03300d10be604e822d01ea16f46bb42ef896a1062153c31b099d04ae26f812a84ff05143004261888625fa112c6b117e1086e2768566842f0b54705420d89ca07220d9c7230f2103a607481b103662e541978b9681d303a40da8bcf065e2f42074cb91065e2e4a069c0d316362d5c0748a8681a7034c53b80dd1671034e06980d1156d038648680e1041a2c5c0758a7e841b037c06a8a7283c314946eb41cb83c60a320e0c87306122b1a0d7c53d031b04ec110418783d605cc5af81971c6204541014181814a37141d341678b5a02a20b2c3eb1cfd03be2228d2881db13640d084d081c323ec07080f301d90326193837a818f0f3c25182f6818b00f46fe40c388ea1252027c2a31c35010e26481aa804f096c0d540118aca1454265400b88b60d7c1bb400986c2076463d400380f603c4025400194ce00040628ae7008603bc571800315ae0c341848ae915c230246738cb3092e128c1df83d315d62bb456780c90022075c005892d15be04f45684001818a2b9c000835b15ca0d7c57580ef15c6002459e8ae88013000c56b80c515ce00041af8aeb028a2b7c0a18acf02722b4c09f8d2701de2b8c1ad8ae505560d84576804308c6036c66c85bb0c7e0de41938e7d183613ac22a82f88003299c0278ad3018a2b9c021800315ae009c029800100122b4409d813d159e2b7c06b8e2519b1009e0018ad701862bb401381cb018d009e0628ae70086009c001818115ad030e0628ae70086009c0018ad703ae0602027c0c515ce010c013800315ae04cc09b8a6715a22b7c02981d50301010e03f8a66804f299c24b80ef15c60314573800315ae010c01382f31a2e0a8c57280571a721672013c00315ae07540c28adf0186013c01340ef818a2b9c0018ad7008603bc56781410276050c09a8adf15a22bac56981d500a6020c533830307c1057617d8cb681df0314573835d00062b5c0778ad3010605741e28aeb028a04fc56f8ad11a4e07541068053127e035c533415d818a2b9c0778ad306ba020c49a8a6681df0314573835d00062b5c0998139026e299c5688aeb15be01fc1e2868c81930da40778ae2818b299c0018ad70086032456f8137028204f40a280c315a62b3c5688d2715d601ec029815d15c603bc0628c11191a0efc27f8ce715b62b840e5802918d903160648adf028a2bac09e813715a601ec0ae8ae301de2b44029800315ae010c062807081df0db41b28aed01de2b92062c00315ae072c062415d81922b7c09e8ad100a605145758141159e030c0018ad706d20f1443780c48193032406240ef8556386a064c0c9159e04d4569807b02762b44029814315d6000c56b81d5008613d40f08aed190217b2064c0c9002213d457640c980062b5c0c3807d018b13fc56d404f98ca013a061c13702822b4c06b8ace811735340d54027826e050409e8ad30b422b3a001ca67000604d45698a43004e004411280ef15da2b7410b81910c4212ac5784027804e000c09a8ad300f600fc0a18aeb02822b7c024858f0b1617c4045818d141a057456c8ad50aee22f456d836d06be2bb427c8ae68117000c09a8ad30286050456f821715ba09fc6d286ca804f000c521802700522b54570815d031e06342a3821b01920a9a001cacf01862bb4533800300221294045400381862bb45678a670022022c03d800315d20f040628c110b1a013c0248305004e2b8c6dd8ad4818732540618a67159e035c00184a915d1030e0ae816515b2059c5698133026e2b441308adf049a13dc56c8ad515b607040d787ac81172b4c09b8adf02722bac0998ad10116063c0c68c95092e081c5768ca10b72197c347408b95a604dc56f813315a2059c0b284e915b1000e533807b01ae000c5768c9502ba059456a8ad9004e01242c3858f0b6217c404582ef15bd022e09e8ac11a4e030a001ca6701ae01ec1b584a5095a00040018027127e2b540e781d301162b6c58a8ad8895b035c252807b095a01240048d52895b004401f807b094a1a7c6368ad103b204f456f43c194ce0efc574822507820f0c5758ae3027e04e42568ad115a62bb403d8dbb094a1a7c0138ad48953299c0ae8ad5004e12a456f8137028204f40a28ad3159e349c575807b0782012463280c28953059456c816704c612a4569813315a213a613088b68953059456c8a6702ba2b54013807b0092163c2f882ef8aee031a008c011044b2ba469980f1026a2b4a008c01109522b4a008ca4301ae03bc5678add00222b5c10b81910a8a1882008c69101ae2b3c0778add0aa213a4571807b007e050456f81d902762b440298c7b0bba1874112869900220bba274c3d30831089624b849b044a)) (q (ReplayFast.packedGroup 6 0x16f44918dd104e208a42d5461b8a5e08bc45b45bd93b21afc491437982e602941bc8c4a849f12fc0ca8a730a921734511824f14cd15262608d66849f093c3c080fb11ca0294625875d0c8208a430181cb04c63182127ca4f07020ce430780fb0ade276c4708549014a248c3ae85430452093a19cc1e309ba13b42de85010ab60ce41398a750995183e2b7877e8b9b311452d892b1b2a057c0d58c450b7b143c2d0c4ed043605142b2458f888e25222c2c6450c1d12f6051822d0eb90de6323864b0cda17f42c7424f91c22e7462587190b5507be64f88f8836f08dc0a485cc833f06dc6ad419583de14dc0ca819f06f226ec4d98951135e26dc12785bd123d093e1c0866b14da11b41a48533138e139c32b8263049d0de640e81ef032a067c25e89d312ae27841c0831506f2112c743846f06921d5c715892486f336ac6d289df124a0d262378584833f14dc29184ed09a6086c342842304460de40f1819f038e112409c8687069231ac30d4195832a16820dbc1b70ce11bde6e388da8cd712d44dc45a192ce15cc4da422382da088c50b4195832a133a2c2c1ed0a6619ac66486770ed5133e4b48573138106560f7847d032a12f6410858510510656161853704fe086c1318423032a12f42d08667099e180c65788de8b430b0c6ed8826899f0654333866f0c06192465785a11c1112f64a989590702376c3378649074a231c05186f688fb25c42b989d68847133c23e86ae83df07bc211424f88da19ac30289c7097a093a536c1eb11b5271e335857b0cee199c71e8d5b032a065c0b8887f111d108e4de856f136909fe13f8daa83df288c5398423097214fc2778e29116207bc53346978ade27420f7c1ef097f12fc4e341ef8d2e14fc0f7856f13b51a5e4f3846d07020b0c6d381ef0cce14a42a1857b03da249a25fc56f1381108e4e989c313c60e0453f89e1062a12fc4ef84ef1b5638a4536844b124a108c32c86970a5e2a1a25fc38113c611bc29584bf09ce38a453689250b361a54543c54d046a1c2a25fc3150eae12fc22586771b4a19ac0f6892494ff13b425284b90a7e22c623d8791063a306c00f88b094ef0c5468a4a7394e625dc2b7896e94eb145410d4a738ae615c44ee4a6d9c92275a511ca2312b527a613985aa8b0b0b0c18a858513d234520f7c315058616140f78d1491c708a46e388e294d7006c6164a6793a215bc4ea4a4f93c6290e2b789d6944715bc4aa4437814610da50ac14519f923a60d088e901d909164e3824513c5280e64e852093f72e044e3447d88fa0c72098c1330261075e17f8bc6800b075c00249f589362fa24f7ccbd014d27b617f8b88879302f40f483c8934f10f4684493f80d604a249ac4e316b124b674682009257019410645eb8cce19c430185eb0bfa061a48ac52b0a5e1fb2486c56f10a923060f681eb118123ee0a188b9828238fa1dec445077918362a1860c916b09ec58f460d814e09dc10d42c5858a22d41f588aa8b8b0cac33f44d98ade208a266c5090fa10e561ca811502262cb21cac00102222bfa0dbc5eb036d04061c683ba80c30184126860d0b8a04021c9c3950726008223fc873117201220cfc4d908fe067c266400580e6001245bcc510a991db63dd856f0f811ad609c85688c3704f40944049804a01ec0718048837f06fc30d829e8c4b0b0c35a833287d30fa46148625061d1ba62358da08dcf2c8428d80768d1f0fbc1c1844d1b85197635c876d03d608dc6b546459aca312a304c14b07fe24522d0c6090b4227b447646098dca1ba41fd86e6859b12dc16645a188120ffc46e42cd8a760e1c20789a7116e168416682f288bb181430486450ba21974625868f08ba38e2479c8e10ae6232a478c57313a123662b98a22917f15cc38f45f794ea037c58c40db81b629b205bc01d003202da2e7c2f31bc9173607d892118721a3a212c0731989046608c85cf0b9a17dc621842504011d766e28c4a8e3319041318c0e8ddf1bbc3ae809f013a23ca377c7190d82029437746ed8dda204a1eec38f08a638842a0813b07b922de29d8ab107bd07460ea81d1175d080e6b28202817302e46d146ed8fa608dc36c40b987a204ec05c44d789da2f5a086c10d08710d8626b86ec810b0d8404241bf86c629aa0aec35d02b9041e0df8106898f110c26340e580e6039243fc1e314050136011804c90e704444f746af89a61aba437c4df11b11eb621e8cf686d704841b5479189a628e2158c4df05610aa604382a8833701140cd472381aa22fa327c22f0c9d114622888ea8e3701d46104717815e02cc01d89448e2700dc152833f05bd1c462648c2283830704439830506020bf455f41c183821c44185830715891c465f5830d157907060e08bec85db0bb45f1469f88d60fac34f46298c522fe237ac4df16b11bb662280a68d7f13bc714417d89be078c0be88d88d3f1a7c61346b1896e0b6a2e0c5c10ca91a7e6ae86468d330a946ef41c183822fd2348c0a5074d1a3e05281188adb05cc6904437890e35ec307401188ae004421b8433027a145c2b640118ab20042346c543043d1a1e2ad8349039119ee388871b13821c4c1fb89fa876b110c1da44d18762134232fcc8f16e118866008ccc8c2302f417c460f83d6080a2eec53d0b7b08fc6d28271096a050c110821d03e6063a06bcb79169e035c55145b990fe) (q (ReplayFast.packedGroup 6 0x2c639380b08b7f15bc42f45bd8a9608c21e0c13b078116e62b7873c885b25741f8895e838b10b40e2458588ee173a283cc310e4d04362b98814811f0434047843889af15bc26644cf92261f3a261c09d02922c9a0c6c1f1031a096a244c1710bc50f060468a2c8693098c1e0410588860d42077c3811cd231c2074c0ef020a1774077810501d214dc129c26f0436283c09c813f18ce2c02074c4cf04a603bc074848906923152244c4890985133e12980ef01d214dc29384d3097e1e9411144c38986208a25fc4d319a5094e08284c101d203bc0828489096a0db43fa84bf04c2094c261c7350fbe1f1c3668427103d12fe29b8506891303a429384450dea32f405380e901de093c07480ef0a6e35cc2938445197a251c2448824869308a41a444898dea11143d887c702e61fd43ef8821103e20a440d81eb0a6a133a0cac1f10329108e29b83e389da086c0a2868486930f8c3d8422389da134c1114253936a27644e889231392276c18a83830691093e22b8e3f027a26b2122c13f1b4906e610d86310a32065609f825a81df29cc12284d901de1e040ca889913ba256c4f18a7301d2362c4de88e5049e06e44f384a50846249a0dcc1eb00b611b40cb81b90912179c129867501f203ec26189d50622358a211cd8b12b6134c3d289d504fe108c4f289cf08d614cc2268383187d03be26c81951132256c4f18a7301d2149c2228b591b1632f44de89e711ca093c07784bf124d03be0cb8489195e098c30089e5088a07b412980f90a66133c4ea838913fa10e434c80ee899f065c2368d6f062a19dc4448e5c891311b430286070cca17a433c84891c620cb4261419589b227744ad89e314e603a41b6819513aa362c49389bd04fe27942358273099e279c18a84d70982273a26bc1ed1339133e63381390c6112fe71480e909e22d6223ec56f0e11108e2938541070e285c211447b8ade27220f7c4d309da14fc23d81ef0f2111960cb8e5c88a707a46e8419584e2065221bc6f50a4e11144f742238446108a213c14b07e6184205cc45301710f9e4d483e716ee037c5a343e793522a321f1c8250f8e1fd441481eb1a6d06fe20f81be87932da45b0832916cd04c629a822d079104be098812e877704f458f42a787760ef41c38418849f093c472426d82820f8a127c173113103a608280e904de093c71f8537043609b409f8b0084db09bc71f825f8272319a127c0e9020a091613781958c0212e20c3c26f02ae0a420b6c5670a3209620b2c4ed130a068428e851504be04fc2b240e9820a130440e816d02ca041407484b51046061c40f882708d60dfc39a87df0f8e21dc05286411a3d061e2098c4e82db061c0b24105904615cc40340e9832a059429187f508822f7c08288911386133c6b9854905b605b44d78c93138a104c0cb8c0b1b5a0a1465381a711ba05e40748d4a820b05940ca844117be1fd40828d730a920b6c0b68245104609b4209867b18160a9c12781a7139a0b0c0cb8bd2854f0f9c6498523181636b41278287194e0b0c5c3846517e109b66b98823111e225c449837f07ce21d2122c19502ca04140b68187884e1fd20b6c453086d04160b2819508fa05b46b98823020a15cc4b3896b12ea3904136416d832a1fd40b2844108fa208c5ef84d702da12d42b98967119625ac4b98e41058607ac1bf853108d636120b2c4bf032a059421f8245032a0594153801114e61fd45278585139e27744f3878111ca0dfc23681eb014a268c68f82290c8e190432585e90c0615ec2fe81870a6a22644938271039516162b789c913b623841bf852d08da07ac5ce868b07bb192457b42a794e613040ca8165087e29cc26e855b0a9217343fa8d670822293c1ee856f13ce2394153889887bb276c44a88e1054f065c0b98a570352294a122c4531b5602e2008c4ed063600420b6c4dd09da0c6c0b682a682cb12fc0ca8a7302ca15042298a3282cb091453987f51ace293c0b289bd139e09b44f341658ade26d472789c913b61a7c1bf81650a5a11b42de864103da15ea122c3dd14e60b6c0ca84d71ace1044527858500da16fc2b789bd048a22642dc87808b7f26d4727877f112a16e602d8b108b0b13b42bbc37b038d12be51c847b193e12ba1eec19507ba04161c7845302090f760ca8a730a921fd46b38a4f07ba115c6d243dd8aee273c4f383dd124e0dfc236864903da14d434545778ade393c4e489db124628ec1bf846d03da36122a4c441197a143c283c27304350f764de89cf0aee277205cc54101720f7221bc2731c7d093e4d8824f0e05109e4e584130e16238c605424f84521bda101c507084d06de2728c92832b20743fa8195049e06dc2ee820286f309c42df8e288407208410187c7104628ac36642039ae6248c3b086090de506de40e820306f210dc2a485850ae623840db87088b0b1d4c32e877e8a9325bc3b886090df1080e1278523032a31141bc847d040610de478896c840723cc2dc8173096a07ac21b85730df20ffc101443793b21c24235843686f3252c2b9895484070e0405182031115093e25f8a730a92299c30d824f14461614127861b104a183c2b7889506f223822c2c9e3113223944fd81730b09186e0ca8a7309ba111c2ad824f1446186c4f1889911ca05cc20d817914a5186e26e84470ab6143c521856f112a23840b981eb0c36) (ReplayFast.packedGroup 6 0x14bc2b7878b0ee6080a348c7830bf219b4245c69109151c3e2b787548cd719ac476422d84ee08b226ac5f90cda135424545eb89a6241c50684ae8a5714ac48845db83d2176a295c1c718fa14ac35f870e8a5715dc114852b0aee071c38788290ade08a42a1859d0ec61cf43dd87ff0bd612944304763899a1d86690885e8e4305cc02d8b048e1f18442bb42cd896a0b32348c48309a90e4e22083928c17149c68745ed89d622c20e2c1e303891176052845c84cf17b430582668aef15dc34882719c5209c4379c15718651a462a5869104af078c13982568803100428245f583422a0c719425f84e2097c6d245778bea21fc43786990aee13b40d5801700d11a661378b5d18cd17d62fa8691094a1afc11a88290e4205cc2b787ff03d634dc6e88a348d2317d4343c6871052190c39081730ade374413f885e8d0f09bc0dc860110521c840b9856f08a62d243f444539286114c51a464383d207ac3ed41ed83da11ac1f545f5838e31f22f3c5410bcd0fae1f5837f1bcd14ae6ec81370395138e2a584b889ab0af407442b195320bfc5cd4291980236c20e3c1c7122109162b7897a821710f4085868684730dfc4c7422d8a86086a055c51b015629f20e3c1c7045a13dc7144235848a381a116c1c704e2369409c8290843b063c0a1821c838f071c1168e4512f908b611a81c78ed608b44d584d5038e244411c823d056113561168239030e244211cc22d135608e40f484d5045a071c053852f096215bc486883f10c220cc3dd87ff10be0e043d044d58e1e08b20e3c1c7122108e611689ab0a96367c11684db0a4a3724297854d0d2a190c2b788ed11ce238415d8238838f08b423a80c309aa14946e484ed104a132c0e384078ebe0c72116c611045908d61178234845b101c11686f2880f138c11684070a961e32282c0a50a55138e27184070962141429580a50ec60aec3b0452b8a0639842a645058bea1a542a685050a5617a43b345f58c861a4439744e392fa101e414852f1c6a153434a85f513fe16e214ac0a51cd227fa116c611080e138c488854b10de078c11683e50d32091c14a422d8ade1fa42b784b110ea153434a85f50fa208b439e469999ca0dac34c488989da27aa203c611080d21d6295852f1281208e13781b8880f12c448a854b105215bc3dd88230e7a1fa4419805b10ea091c203806d161921d61f2854d0d2a17d4116c22d0dad20a62b787d0884b2f0c21246458a821912413c4d509da1e946dc8c2e904b13d46038c2e9043068c47b481f922224ca40ec4f5038105a65358168903715cc3dd416f82de14821c6c43f196905be0b7838c8feb1d1441c805b0f811f7e27b856a895f13b429f84ae8f8f10fc64d46f98df215c438647898ade1d32329c16319ad166e29a865283ef22b445488af03ee166a3c3c4d31aad10b6216855a8d171a2c3c383830f111ec60a0813518cd1e4e2b789308ed715bc3f447258ade27c2379c56f107d1a2e1c0837f0f25194e329878482031a2c08046c19cf2281a097c725025d0a0e37986c105060bb2379c8b30ed61bca047c31f011d1276174849c8443150c11081430ad100065178a2900011e860cb83151ced1df61bf8d868abb157418e84ca885b10ac2b243fd885a0fac1fe89628e4b00dc3e340b9887a02e22cdc46b0b351c063d88701029e1e82380c7010f621df2360ca9117060c244f644358e4a1b021c9c39308691f1e035812e8f4f2a3c3d38b7a893b11ac24e8d1d090d1ec60a5814913411c96392814d0e011e9e17f8b7c8f37124c25c477f8ade24a23bcc56f11751af635e886a8ee315bc36f476b86120c0c5ea440d803a0b82203c40d0dbe101c36b475d89b61252206c40d0812218a3abcb691a5a2a22370c6e30dbd1a7e092829087670ecc537447989b611e424a46618dc21d7232dc757154503ce32d869f0cc22a1206fc44306ad037606e8bbd01be2d3a06ec0f301ba2d423b2caa705fa2a923aecbe517ce2ae23abcbb706062eea3a9caa1175a0c0c5d4473580760b82390c56f0f751c665cd8303173d1bfe38c8aaa83af075c37f471997920bfc5e646ff8dfe2aa2385cd991ab51bfe55282fb154d075e0eb830906062f120ebc1d717951bde012802300011bce55682fb155d1a7e18482ff16c50bb6176869f15e62ada370c6e1156e0c0455a46e1860a37ba270c4e119a51af641c831510b51a7e5ee82fb15650fa615d83e882032f6c169844309c22424642803502022f64033468787121a1c15284388d3711bc4c74699892a146c1dc457989c61a6a242c46d090a15e42bd468b85a6269a1fac3f50f4d1a1e1c4888c87370e6c6d340ab815a02ac67c45858276280409a893e898f1a1c39086ff133509d62398584832b09d40ca422d845a35e21c5c4411a0d08fe1c584c68247048c1d780b2835f08fc0d742a9804a0aa222ac0eb08a9055604081548d0f1de435e814f0f351a160a08135051d1916370852087e30fc4322893087e30ff41f8892e8cd70fac47a4665828605042b4465d88b2307a322c3eb126d04260848438838b137c0e2887e8c8309e458f461b940a0f7450c46119c8e1f0c11ac2350d89183e1c883d88c1315bc3b2460784de1802232c1ed08c9061e0f18186838707140e145e9814a1da22f3c2470b39173e2728cd28b9b065c02d8b0a87bb248405283dd0bf5))))) (q (q (q (ReplayFast.packedGroup 6 0xfc52a8033028204ec5b980cb140206a40b58069183a02c403b83b11b2203a20b5c45d176e0efc0298bb3006629540878127001a05ac010829703320bac30e8c7b039a07645d88cd51781066632d8d9102ab0d1c1bd400d976e014c5d781d118d222f42d2800f001a18742f2819905d606b432d86a51b21032e09d8b7300a605045d98033177e023410381f103e607d406580af016a0a5c0878393076205545d781d1049a01844b0841f17720aac5db845d1b2215f2030c24d00a6113c03041559766051c0d181ad037a2ec4149828102aa203c226880c8c0329542ad42c9877a0b222fbc547176901362c5804c8beb327c5dc45ed86160c145da804f176d076e0a180d6833f07ac0b98d5b032e067c6c7866703b608a43018b35051917ae39b87cb013a1b42212c0d10849179e28e81b904aa1aba2dcc13507b515ee218831c8af30a6c19683e10b26017a2a3c3b1085d14be10380bd0aa20bdc297813514022b1c5c580e3168114be2a88b648a17005c661405580aa32ea275c4eb0a162a541808a968a170c0c1828b8c89d72e24549830d1715135620d87dd167511ee15a886688570e1c207853b1c960b4417983d8880f0ef44e584b708f6273a1f8c1970e2a31c21dec48301d10e2e18181aa85670fc42db41c38ea62a7c1868301153906ee6f88b4083571bdc025417582ea222431884ed09b606ac1bd85010376315c22b831c835705d423a863109b6125422b8db882eb0c7c15282b302ea0c842158a6e82eb136c24a863302ea15ac0ce81ab09ee0c842bc84db038507de022805706c631ea0a7c4cd029e16da0d4c3d3019904be222812f077904b637a854b1b1604b40c6848302f215dc12584450a4e15c40fb8ca701d22e7c54c830d06060c245d08b9b173232cc6d5417b835213b4203844114de101c0af817b007200d41c581a2880f06a46638179080e30ba261ca6f02f106a605381a8895f09bc2fa40c59652031224ec4b701d10da62d88619078a0da43ac8e0087e729ac0b140e7826e04e471f40db9186291406d872301ce29ea06dca4501b629c21f6c3ed07e620fa075c4f9157503563a385f701d60354540440d802a1032243c7e9017a212a1caca69072a0c0c510446992ee1e0438684c311c90ac61588b9888bb2edc1b48bbe88a70ba402d8b12872b0e545b7839515ea2c8a0dbc43f036d102e2918c4485af1f4411dc23b0dad080e2a1827b043506362058203031902ae24680aa831b063425b86ec831f063c5358e16859f0b3c16b81f4843f151c10f4429814a211a0c6c18d0817080c11842378daa203c11b87ce831b0634101840b08ba08a429e84b50aa60f942298429057e15cc3658379102910a6214880688a7202c11b86d086f31d246ed418d84520de40c6840b08a611762b987c488a708a462a84b50816120c074845308ba08dc40a87f308d607ac347824f101d1176291890507d5114e3698237101910b62b98816885308dc366440b8dae1f4411b881087fb15cc36543f18ae613321f5c6d70da61b6c36682c50d9d0f763eb81730f7d0e6e341855a84d71b3c16186d0845f08bc361422183e608820d7c1f104d606bc703423f923208fa191cdb106450db60b9849c8673100c6ea42c5857a18a43744257993e339c1ab425180ce037a117c1730d89080e1148378831b150c13b818c83ef120c2db41ef8db608ec3ea417d9c4e2dc20abc2bf057a25e2096c91100cb1844008817d0d0e055c22384e500ca04b409e8c41027e15a20f6c2470395007e00f8e6a82fb152c241825702f215da0b2c45d04a100463088010820f13b432e4011922200446c581068023004434c8164802300440f6817d0f2607a42b78d37115505f60fb81ef02f907de2a5842d0c1107b60b280110a9625f4297856f03da179c33541ed8906153434a8669099a356a0b2c01102ca07b42dc856f107e07be0f4852f08da27fc28285f90be619b41cd857a83db059430487930a9610b20bec60903d234dc3c44165802211b44be852f0ade23b446488c107d6130447a4011820e00442728cd3002205f40b281ed0ade281c3cf85050c821b020f6c01102fa05942b78a070f3e25941ee84c1143505f600887d702cb0ce40834011820e362c008816510461de40b9856f0c0e114a0b2c8230fad00460b2817d0022120c2b78a07080203a2008c107090607b42978011040613040f782c50a0a153443e81f70d29080e0f4852f09ba102c50981730ade1a542fc8dd10a9a19b424384690d5e300c26084af0c360ff2008c011020d07b626083f10a0a1e4a0bec7d712fa14bc26081ef0ade23b446488f503da23fa0b2c70f0c1214bc2b7878b0e9a1dbc0b98773116d03b618d80ed11d2146c50a410789060594122820302ca14ac0b8836d03d208bc6e88725020e15bc6c789f2820f241c3c884eb02f2041c0be8019063a2f5c2f5436d82ca1dfa101c1650ade239a0b2c9110c22080c295882902f205c42b7869106da059421484d50f0510a64a0853f0c0209bc2f686f11b1e250a0b2c4971ba2348428581e90de2199c49d8165188610a418a84528d2315bc348854b126210b63c6850484071c3c35b870f0a5605c430481e90406363c2b7879e840714ac0b8870f040618240f48dd10a4e15bc3ce84d309da14fc3c8842d0bd9080e10186b7845e08ec35b42038c12) (ReplayFast.packedGroup 6 0xcac5dc82a5026e15ec6dc8b73083a2a8c091838a826f2eec5db835d177a00345df845b023f0ddc5514093812618f208dcbbb005a2ccc015800d154633045da811b01ca01842c38591064e0cac31f8bb9000e327c5db811f177e04fc6dc812b96e61074091411f801a17841b4804316f1046e5dd800d154633045da80790cb600ec5dc8d310b2e31dc04882ef0bbd02460168b33001a0efc1e988eb169d001e1df802d16660034003803b07a62d3c4758c110b1a0394551400782562a8c03c8091176e00b4599802b077e0034003804b0b9216242ca811b16e604546db805f083a0c9c6dc411b877e0a945db809100f200340168b330056012c2c8863f06ba161c30c82eb001e03c4006800718220d7450f8e0116e62efc648857a81230dbc32d403b807604dc551403b977e00ec64f816b1836107408f83bf005a2ccc006836f06be02445a7845108be0dc40a88b791612046c672416b993e0efc1938337067e2c240a88091169d05460168b33001a23ac2d981330b2a34f45bc403b954604dc64f83bf005a2ccc012800d16e605441938337067e2eec0488b0900f22d3c08a803b00bd054668b8c1b135a12c416d4137967a2ef4186812b9776049e19b837a824700b45998115011232c42c34121805a2ccc5b98115154600345da8cc1023f0dec5dd4113805a2ccc19d811f1612165c2cc8c770bb204845b981130276327c5a783bf019d048603a802d1666045c00681510e35044e09f8bb7005a2ccc0068bbf022623ac078411f805a2ccc193833b1a7a2c2208ec02d166602245a78aa300f60aa422a85c7176a03fc20e8c068103020464b4113878a03c609d8b4e81c70c9c19582dd006e2c2206ec02d1666003409c813f16f22dcc0888152805300a400140938bb2054a048cbbb15460c3432d83d3177902365e081cf176101860728073197d0136041800d18f100ee6718a1e805b00b4019c00d0d9900b60168b7900662ed452a804d177613ec27f839b06f500b601d802d016500ee551803b00662ed4006810f00c22eec0468cc1161102360a3811d024e0232030c147154601ec0308127005d02360958c9280c301840198bb5154600a4087803b001a2c246b080c900be165c2c580e51b2212d41bd8d17088e0d5a030ca55023e329a01dc03b005a106a01dcbbd005a1f746ac8bbd005a19ea019c033007600b452a8093011a1034030809104ea1912048c061005a103420d8a550a7612343934061805a02345a7803b176e01842098bbc80c30f0c2038305154500ee019802d00761a84246809301220a8c52a8727094e267c17a4033885e00b6006802d177600cc5de80cb00c21c2206bc3bf05e101860168bbb006601845de40cb861a2a8a058c13316e50186231845b004e2de2019c02d177602c41938061081e00ca058c02d17760ec45da804d0732003455180291272162430a83bd059500ce1d88bb5001a0cbc584836b006601ac5518dd906121be2030c3b1176a00b45dd8399001a01845db8c9f15462ee4184802912720ca414d80b080c30ec45da83af005a2eec17d8060816337342c44061801a1c0c20c832f161200cc5ef806a805b0dec221802e801b00345bc8aa300c200345bc802d177629545518135169e03445998123194d021620d8445054d00be52a8ca6805b00b41b7800d16f22954551802f010a2ccc1b58c5b09ca032c06e80b10682156a065c03302423062058cc5b006604841b58c8b0d450216551800d010a2de2017c02d001a2de452a802f166602160688042805f0d3c1b5402d94aa00b45da8085169e2a8c06e80d116660ec401782a30e6a305417984730e4e151a017c02d176a02145a7800d16f204cc5b98137176604e45df802f161201e41b78bb70cb60f140588bb9054a101c6a284bb03362ebc2648ce881630cac0df4085801a04d45bc4061826a0372028c07916d6017a016c02d009b0c24551402d961200b40068b79005e0cbc03c83730c7e00345bc813717662a8c01f80510b4e076427b8bc0805b2a8c5d88b09009a0cbc2cb862f0c7619fc0168085035a06c45c78bc1175e057c38881a5177212ec18c404d809a2a8a021c135169d00be1af802782722efa011c32f005d0036551814701c603c406b8b33177a0234011800d07a606a410f82f6801b008c0a380f1177a076c5df80e31666035c046807b176e010c5b9800d01660e641d889ad176a36440148299015e24640198b09022615e40178bb9064e0c72006c141021e023403d8547001a1a34066400d9b222ed45d98b7308ba2edc046803f14aa0efc1e683d501962c24019800d140635340134043828e04ec06b4023828e03c45de81db177e038c59980d7011a01ec0588b0900460664103821903e207cc2a38bb503ea09345db845d0086017609d8b728087008c5df807b022615e45dc80f91766008c5df803f02d6010c5d781d100c1010e02881a3008606b45e0805d03b215fa126c3d302762dcc08985790be907d60468547176a008c6c883d3193e0bc409d8bb912322dcc0878578833302c4584814701e22ef40ed80e31666035c046807b028204ec50081a916e60efc5db845d022605ac2a38d9082d717dc065cb731766008c0288bbf007e15e465b8bb90c3a22f463d8baf039a07645d884f3178102c628e8519028e03c45de81db01c62ccc06b808d00f6)) (q (ReplayFast.packedGroup 6 0x1040148bbb001e2c240158bb500620c9c672803700d6001c5dc82a301c624d416f4031806200fc5514031800600a45dd845f0106001c5dc836500ae18e4014800f161200ac5da80031776117c041800717720d9400680310082013c5e081cf03a62ec45d78e15021e024c1ba40418052196c2c580291776020c0168b33001a1c1c55140318052000c5dd845f0106001c5dc863b181900ae0148003009a2eea014c02b176a000c0038bb9005a2ccc0068053008a00a4584832d1a7a01742cb844d18ee033c0784029805600a45db8d91006100a60148043000e2ee4001836500ae295402f83d301222d3c608804100a201c2018c043005a2ccc0158bb50062001c5dc800d00a207dc2c5804a808b01240148043000e2ee40158bb5053600b4599803100060d940068061161201cc5db805103ee01142c5862d062e0aec025c04b154501ce0038bb906ca295402f80910b6618b4064831680c30a6c1968d3d0b260c5a02fc2f100320d2c60b837a808b010c0038bb900060d9402b804500a2167a029c049000e2ee40158bb50536000c0168b3316e6107c43985cb0b860f8415d8545154501260168b3300562ed40188003000e2ee4006805316e60224088841f009202a202ec32d0ba9014e09d8b4f00a200b459980870086001c5dc800306ca112c02b800d18ea0efc1e28bb71b560bda014c043000e2ee40158bb500060d9402b8029177901266fc8872808713fc27a808c8057000c0168b3300862d3c01580cf182216340248aa280570efc1e2802a80870174551802d1666001c5dc8003083e11fa015cce7176d000e0038bb9005a2ccc5df8043177a00ac1b18367176e2f040298aa3004a000c2c385b100be2ed41eb82a3169e035c067405f977e010c0038bb900560d9c5e08053177a00b45998aa3004a000c2c48615073e0a6c16383130a8a032a029c05f177900ae0218bbd00562f04029805f8bda2a8a029c02b1782014c5d98043177a2efc0038bb900ae00b45998aa3004a01ec00180610b1a07340e885d91762017c06e813f1612118c5b981bd1776044422a86a51769017e0168b33001a045c007808109f22ec2015c0531766010c5de80071772015c0168b3303b201cc584802b00ea017c5518061807e018202fc02d166601cc584811700ea017c5da8053176607640218bbd177e001c5dc8057154600fc1828c7b176e0aa41eb8b4e80e7017c5da8043177a01cc551830d02aa2eea039c053176607640218bbd000e2ee402b802d16662a8c01f802500f6018662e800280bf014c5d981d900862ef40038bb900ae00a6551803f061601ec62e802880a705145df4043977e010c029865b00a62efc0218d91005f0dec1a2802e80a700340168b33177e2a8c012807b0096161c2da85b1000e2ee40218bb706c6011402b8053169e021c060862b027e05145b98bb304ca03f2029c143177d003e0168b33022e003a028c07b1545010e69184b5079e1062005c4b50821001e0038b0900862de40168b33022e003c089837a800f046c1bd8bbb00862de40038bb5001600b4599806100a20efc1e783d1176e2d3c1ae82fb196e304c067405180a22a8c1bd8bbb06ba001c5da8299008a017c030844b00862de4041802d166600c4188800d1272337c2c386190b6a0574298813f16e6014c04481110d1203fc07e857517f60e0c0f58471187901860218b7906f62eec0038bb5177e01365518309009a178202fc007176a0bec028404380be2c24021833b06f5010e5dd806100a2010c039800d000e2ed455189390b0e16c4700802680e700b45998087008501860038bb5001a01842c38939154501861df8007176a002c30c85b102ba02445db405f805a2ccc02f81150161017e5518073005a2ccc0038bb500620034007805f1b220324030405f801e01e40168b33000e2ed4018800b06f60c9c02f8ce3012101e60038079193e364203cc02d000e2ccc0998b73022a2a8c5da8031001a0184193812080a3327c5db403b9c020f142dd8623196d001e005802d1666003401d8b09000e327c5db81271776003c03c811716f22a8c32d81ab0b0e04d45a78369004d00ee01b833f00d2354415282dd126a1c4a005c00b00762efa005c05100162c2408dc34306821802028c02d1666046c5b9808900162c245de800d023a2ed4028806d00d6043c00c85af063a16a420e8cb080a300b4599811d176a046c5b98bbd00a2006418e8aa3083a0c2c2a2811f82722de2028c11d176a00b4599811b16e602240058b09177a0034034810f0b5e16a42da805116f2049408f8321083a03fa028c02d16662ef408d8b730112128c0288bba823f2954172411d80162c2452a8d51067a0b94505411b807604fc5df400b80762efc00580cb827e2dca005c00b16f200ec5df802d1666045c0078bbd00a3050c08e400b8622002c013403b8622002e5de8bb9005a2ccc5518025001a00ec0058bba80770dec52a8afc80470d141bd400f977601e40168b330056003408d8bbd00762ed4183839f11fa008c2cb800f02cd00ee08d8bbd177600b4599802b00762ee4195835b0196014201dc11b177a2eec0168b330056003401d8bbf08b60d7c08f403b824600ec1518aa3005a2ccc015800d01ca01841938c1b0af604aa091c11b177a2eec03c802d166600ac02c800d176e0c041ae8051064e) (q (ReplayFast.packedGroup 6 0x2ee0f485330bfe19cc43b8211093e0df405d82e68193061c04940c58a7612dc62785230722183c00f82af199a30040608559018a029c0f1887f10de095434f40c59a2e148c2658c470de503062918cbd17be029a058c0bd05d20fdc17b8b6514022d02054cd7b1bb5027e37f876506160c145e24095812a2fdc5f982ff1599025604a8bef060a2b0a04ac2fd06162b22048c98900aa10842cd408d870e0f62044c4f71575021e2b987fe810b15bc3ff4083857e13a2037c0e9096e11f438640598812100c41f40578bd6027c051872c80972b2c5b480d100ad0046370809500220f9403785530452012c04286d900b209ac36886cf0d8a11ac2d686670cde19c432485fd125a0e7443b86c7189e0242037c04b010a1b6402c826b0da21b1429485390a7614f436d86d30d8e11ac1bf85da80b31b8404286d9096a012c1f580850db2004425a86db00961b3c03b86e90cde18dc15e8e530d66016436186d708c22a2a008c6e10022026402580850db2021c626806f0d9e02142078d190106341402c86d50dba0c84062802f062a2eaa043c6e1010a012c36780870da601dc72986d70da2025404286d9057a1ba4134866f0622192438e8e090da9021e04486e080df12d41f54011810a1b6402586c500221b4413583a70c9617f403786df005215c46fa8c710d9600bc34c86c880df012c043804b010a1b64008826b0da20e9c323866d0d8a342c3b4401180de021402586cf002208a405486d30dae15bc36f8e51088a023402c802e81530044114804b0d8a022436f824b0a5a15dc2a681711bc5022602586cf0dae021436c8077058a0252008c08900221b4a044c6d718aa1dc2008c0850db2012c04484b50dbe15c409686cb0d7e0042044c3bf010a0fac36c406f80de00a40258087896a00a411486cf010a1b6436d846b0c4a1b4462a83ea80df021c36f804b0d9e0224059806f00b3021436c8059012b12d436d408d8d8a08146bd808509161b62037c0b3010a1a0435986cf0d8a1b64361802f00de016c58383b100ee0af43904089810e1b7c02586c5010a022401782050bf217cc33c8603011a1b2c36185230d8a021436c85370bba1b1c0f480930d92017c36e85490445024e41180a681130224048c6cb011b15cc36b4089810e1b7c02586c5010a1b6404486d104d61da40f581e90d9206bc3634089888a2f7a043c085009615c4365857702f2389c69586f50d01012e36b83fd0d8a012c35986e30dbe14dc04386c30bba06dc2e786c70daa1b4462686d703d20224362859d0b561b2413180fb02c902263628229137e0fec03b40878dc61b7c29b80870d9206b41378a0f037204fc61d40878d8a021436c81730dc61b7c29b81eb096a1b6c2358e2d1b1a181433b805f0dba12fc26084128097021436c80870b1e012c36f4087810a1b6404380a70d921b0c36e819f0d89021e36b856f08161b7a042c4b70dc1020e04184bf0d9d020e25b86d9096a1b6c03b8327057a1ba4729866f0d6618dc36b837115161b0c02cc6c501061b4c62a82cd00ee08a421e82bd0dd21b5c36a866f0ce209a41b886370bfa0c5419a85730dba016436584af10de12243644083864e125c1df83ea80a3014418f4081848a3a22021c095008501fe28a855c80fb02744c3407b87fe0ccc161861280f30e046c0888680ef127403ac4d9105501ce200883e80e30eb416d406b8e322a62030c88902f6009a02fcd751656240202ec08502b1015e59c85511685015649e878480a701dc0e3405180560c92027c20b119d013673386e880971294032404986e20cd46ce86e8808b35d43eb404384260332020c6b90e0a1414372403f831a184201dc477092900ce0c685a2805b21a442982e9105500ae015843f098610fc537802c80631f0c3d581730fd500be11786d8805b00b418d843f09ba00c4015897f0ab62c044c68231048600bc526403188620672016c4dd087e00b42ad402f8bde15c42db402d887e1444084402b8056137421f855b0a26240a015c02b087e137472a8432805703b40ce4029831a18443ec864f0fe1009e6f481c6804b13d413d8db4801f15cc41f400d8c860802005c1910a7e36ca004c4d70bdd001e43481ef095606cc59d40039546009c0038bb900ae00b4599800d00122ed400183bf00562efc1b2803306160c245de8bbb07a62d3c043804309fe31d403e8bb08007000c0148bbb004e0bc415682f700122ed4551802d06162ef41bd8e0b0015000e0148bbb004e0bc400c8aa300062de40068a55001e03945848ccb194d003e0038bb9001e00245da829b005a2ccc55180250b121854164400f801e00a60038bb900122ed414d8aa3001a01fc1848329077a3772004c0270546035c0168b33154600fc013800316f2001c5dc8057001a013c5e08367005e2eec03f802900620f4c5a78091010e16cc63b8cf1001201542ca81cf17662ebc5d8828903ca06b40de85c5161100c60178bbb154600345de830d00562efc22d87088053339c013c00316f204d45a78bb7000e2ee40168b33001a00c40138029053d009e013802f0cb500c65a78bb7078a2efc015c003023d009e0168b33169e021c0038bb9176e0d8c0018b79001a2ed46c8803b004d00a630f8c1111d5003e0648bba8007003400180291776003c041845f161200ac5da8031064e339408781530bae) (ReplayFast.packedGroup 6 0xee46558d9280af00443d484270f7500c6009804f003a004400583bf189e280428589190cfa015c01880bd169a01643d484270a1101666278c0b001600440278013077e280400e850b123219f402b8031017a2d3402c8b4b0296133202cc28b18b62bbc0da8b528063302c62787c301320074114800b0022013c00983bf1402142c48c867d00ae00c410285f90cda1eac3f58dcf18b62c1c02d87e11ab612fc3f7405781320efc25986e700ee0bd459280570fc21eac22987ec80af0efc05e80b10c2e2bba009c01d0022002c1df8c4f0e5e02f400980991402142c02b867d169a3864259807b0e81015e00e873d00160044627872f00260264396804f0b9e015439d8383089a04c202ac01d1232013c291843d0e2e0e244a282e50216023a009cc0b003a1cb4627872f03d2002c008804f1a1a1cec02b80a101361cf405e85350d521a9c1df82290f0a024402a86550542160c107821103aa056c0098c5f0312125c24c852e80af343439d80110e5e02f458e8143168a113439e404f803a00440058c4f0166015c1f6804f0e5e1cb439e8737017a193458e844b1171013e0058c0b00220fb400e8057016608a4627804f00b21f8c3f48d711b8e1d3c0a5864b0fb6079c59785d3050e397c03e4059884e378441f404f80221f0c3e880bd02962c7409a8b2e8097002c1df8c4f019a04d403483c0803b002c008801d00870fdc03b401d896e35cc605801100160efc1148c4f009e1f2400e8097028204ec500804304b6040c3fb8dc7105900766b98059009e023400e804b0dea01e2046c8350f9205e43d98173169901e63e48011016a2644416404b9ae6013c25a88370f92012c008800b077e313c03c882d014601ee058807680f31bd4056812e809f35cc03c82db1ae61bd42918445025e302c627854f0182013a03cc059189e002c1df8d7300f2148c5b084ad088a36fc4a28cbd0a2e147c1918ca707910076627800b077e35cc03c80590036005400e83b705c612b45b04079819a1ec403c404b989e35cc3f0804b0fd501e600a85848097012c3f440598016004405e8c4f0fd635cc3f083bf090e012e627800b096a1fb41628076801b05e458e8b31017a00c2005c00d00b2002c0258de91099012e008800d009620ec02c800b00f2163c42887cd189e1f940f4852306c211b43fd84bd109206dc3db81731b1901e620184068017302c114800d0f9a0044025883b0146313c3f287391aee17ec32480b30a46212c1ff807907460df40054059981600343e68011009620ec62787e50452016441740798452028c6bb85fb0b020ffc0a58b2f05f203dc143835480b307a420380a30576100c3b4404b80961114605800d0f9a313c3f281e90452148c65e885117be29bc3db8d371099012e00684071816003425b884d189e1f9425a884f0a6608a400887cd0e7202746bb85f90cda17cc0f486e9105e110c24284bf10a10036025807b096e302c008808d189e03145b680570452003425a807910861f8c4208d770bf217cc33680590ada1ed202ccb6d1816313c3f18841108611ac35686ab0a760044114827d035a06dc41e887701760a741c28183030a01dc16081e3002617c402c81df166d01e60068011011a03145b68057181600441148c4f0a4601dc20182bf09ba1fac4df8c4910ad00360068011011a03145b68057167e016403b400d981600440468c4f018a2db402b8229056e12d4006807901ae032442187e301522102064c0110452032406840d78276050c6a140d18fce07a42f483ff10a9032609d8229070203bc14a87eb0fb637b451b80e30f5606843f740798e5e1cdc39f874103d214cc2358ded0e5606dc03c873a801b12d4605853b056e00440468c4f018a2db402b822901b6051c1438c0901ca0f7c006851f071e1cdc39d825b01de1cc2006c0e507be0df428f838f04b600342fd85d10c920e9441e8c530ff1031629d8523016603441c383b505aa03242508a1c811b0044062808d081201da046c4b5096e14ec064853b0022023402b82db095a2cfa046c0c91a0a302404640c981ae0342062cc0b002208a4627873d0fd220cc04e8d770bf219b406240a9815235da062c4b5096e217c42e86e900ed01ee0258c0b002208a4627807b1ae6031406e80a3096e03243218077095a01643b440dd907e031672984b3085501ee03d8d73096e302c0088077081208a46278e5305b612b44168371044a13d425a80c517e6064442182f31792126c5f6407b809635cc03d8c0b0022028c1cc8077081208a462787e103d212dc256876880f7302c00880a3073201dc2048229064e0dc415d8dd50c8e192c31385fd061e31c43588077057600442048c4f0c6a13d425a80c917e60644400849b1791012e0088523009603743e487d1096a12dc3ea8e530fa601dc3e582db08d601ec31a87cf0882329a06ecd73009714ec02580d1096a035a025cc0b00ee1cb400880f101ba012c3e58057080629e407d81ba809701dc1148b6d0f921f441b8814b0812012c09a8b8c81bb03c45c280770e5a14ec00880fb01ca02343e5840301ba28b207dc4b5181103c603b80111a0a1f2c02b8403167e0afc25b87d281db0b6c1708037041901a6066801500d1039609d813f07b5038e0a0825c81bb04e42dc40d792320bca068c08d0165033e17a85df1b79032e09f813d1c7d)))) (q (q (ReplayFast.packedGroup 6 0x14319853f0a82150c29b82f7048608c448886bd005a2f82002c00505b2000c29284b1096e12343cd8053003600e428b851f075201f40d3816f0322369409c8143016900e625b8005091a12c43cd80530dbe006c16882d90a4a29bc1d680390a8621e201cc2470d0a038200dc3b3000b12c400280b9128a12dc20c4007807205da002c273000e001435a8c32800b136c0018799000e006c25885150a5214dc2a0875d05ee05c4002882b007f106440e401b84b2146412940078006136c3cc800704de05b2002c3f90009001e26d803f0eba12dc00d84c100aa145c5ac8c8f015e001a01fc01b096e000c26d879916b2149428d851502ee1ddc1288067007d006e00d851500ab09cc2b3403f838e022a00dce29002e00540fd8019096e136c5ac84b1000623bc30582f50202006c0a0805506f61402002c03f0009015627f8289050a029401f80548037136c4778e29096e005c00a81fb0c16159c28b800788320ee2002c829116e0212001c003000a0b4c41340058006262c3af888908ea1d7464380390f460c7410b85170b41000e444847500061d740bd865f020e001a001c4ed0cba006c27684b713161d7c2588889040628246ff800717fe08c41218d111ace02840018ab9161a2fa45f286610009006e4c58889104601ec06180610f0e20842608017003608f46f5800680f722240bd84c10cbe001e6ff888908ea001c411807b1a7e1d7203dc4b71bfe262c0038823111212c426d85250f3601843c388211c0608f2030c3371c6e068a003c20309da12dc121888909622ffc11880031316282400388691ace01ea003c4b700c2359c44484b104062ffc4c58a0909da152c2de824300062f945f4849b000d02de62b8c8f072d02d606d86de814b036436f409d84be07b2000c7cf013a000426780a5016a348433885fd004608dc50987e6813b000426780a51a4219c42fe818d040a178c3fe86d5045a029c04e873a816b00043dc40a98a6e148c0c540a5896a2162034c53106d900c60b9874a8047039c139865709ee002c2a8829280030004007c0e704e6319a000c53707c602a420580b50152000420580e7096a02940078c09170a01a401188a70aa213aa011c023029605244c940238df6053438f400f815209840738069001e215405282bf07f6008c0a6880e80472dec2a88b86800302a420580cb01ce137c0528483004600c405a80b700020afc00740b789be102c01880b706b203ac0be81c8806300c406f40238152102c06580e7096a02942418c0917be362c011840d18e60e5405ac7970ae61dd2056c55105d902a605484b5014a212442a8831058a2162054c059116a130400780a9096a28942b98996815302a405687d08153029405482bf0a6e02c41f283788163002c69a40a58d2e029407440ad8ae62342054c8bf0df5029625b89d4814714dc2b482210439028619b891a8137214c3a28847014a268c68f890f098a192a036c5430a6e091c036409988521f62036c50f0a2e0a3c146807f00da026c21f8175027204cc21d406d80fe01bc14685370a1e0264050855b087e072c03681790aee17bc3fa8b02814313f4146409b99aa04e42b540998a1e13f46e4409780ca31f203fc07f051a112c3ef409190b6218c226885280ff150c29b807f10b6218c3f887d90122211c51586de812314dc03f806f0fb2150c3f8828f03961f04046809110b6218c04b8a1310ce13844d587f500da04e458740978a6e1f642a187f103d20e0c2f985fd188621dc2868bfd08de219c188898b10d501fe2a1856f0fd21f442a181cb0a6e0234032856f10aa0e0c42e809100fe20fc4fc801080ff1454270805302e2315c05f846f10c2134c03f8630812314dc29f808f8b7e21a2046c8530ade212a045c7450f8220e435e886b0b9a2012007c00f130501f64818a0e809702cc0ac8047009501ee4fa8be480f308a45ad802880df00a4114853713d201a60c6822a80b3041c45a8059081e002c5084059916a0e1c2a080591222173c37a8527048e01a202cc6f5116a091c02c85cf0a820e1c29380698b3a022c0e240598776149c4fe88b5120a011c0ac824904620c8435e8b7e80af11a402387a680ab0bb406c806e809f14ac0ac824b008e2dec5bf8af9065a20e2025c6ef164d011e380843480871f442f187fe806f124c0e384b7126500c611f8324803b12445ac401382c2057c73a8c24801b1334017814b1c31002e0058011008600740068c0b009e173c02a8099002600440058229189e01dc01887e90fce1f840a58371089a0e0c23386630ca212d41e387ec806300c40f484271aee21542f983830bfe04c4107844b04c638fa018c0bd0f9e1f440a587850b8203d200ec013009e007400583bf189e00c404b8cab009500c60278d0d001a004c00e8011001600c405e8b1d013a173c3e78077006e04545778ce506f61d5a01bc9890fa100c66278c0b009e004400987c3013a003468687e7035a08a413e807701b629e40a382870516011c48b80d5166e073413381dc801b004c027801d0022002c1df8c4f0062016401b87c3013a003425987ed00ee033c72d4037989e302c00583bf003a013c009803100b2004405e8057163a0274034828b16a601e4577806d00ce00dc518407980b606d43e48b4d09c205e2034cb1d013a2d2c0a587d080b3025c06681350782) (ReplayFast.packedGroup 6 0xbca01ac003096e0b6c03b8017802e00d2016c1730bc617e42f986790c0607ac02f4003817200b4001805184fe12e2016c0ab04fe023c02e846f005a00dc01f80bb1afa0142016c27f011e11bc016801d016a02bc321876d032e15cc0528005016e0264043805500de019c2b340558ac60152043c5650ad2139c1a4402d903e09fc0438057006e13040164087810e002405cc041103d021e01f827f011e227c0558051815e01bc2f1403d8ae602d2010c0870171004e02b8e27003e004c028802100c600f41a940bd8e160c54040403f807e219a01cc03f007100b601f802c813300fc04c4091807e0242023c03f008d02ee01f847a817300fc4a740b7807e1d1205ac03f10c502be01f8804815700fc3ec40a5807e206203ac05b00ee0af40244073870630dc2988c3c804b2a6c5d183051749006654e82fd1541005e03780ac802b005c00a801900e607ec1cb80748037009400d40a1804a0e3204ec0250a0d026e0128620812f009461a408b804a194a042c0251b9101fe012820a80f700946764079804a058a03ac0250a4101ce00b8019090101b60128c4480cb1f441fd83a0800b009465c4001800a019425b88d900020192002c065096e0014000899480cb001403289930ade2662032c5730ae2289a002c00500c9019e27383f080cb216c00084b710ad009620280251c1e2902012c06500ce14942938073004a01d452c8a5f05b61e3c15183d7064e291c39a8881149629240368a5280eb01e4032402580e601dc184807509ea019401280798a46149c1e7841080eb019403385550a02031c532407380e6383c53140738a4e01dc1818e0d14ca13d4012c50f00aa009411940658a1e328c032406d836a1092032c0670aaa1404277806480cf296c292817900f213fc0338075193e155c29285230a4e155425c8a5b0f2205e4039825705b601b4004898080db01b403b80670a4a148c293889b114a228445183f5113901d603b80670a46149c27f807b14c20c3403a407b89fe01dc29285230606296c0bc800914a101b629281ad02f201b203cc523001228fa039c52500ce155c293855500e601e464f878f06a212b452e407980ee019c291852714c20c1420b8a6480e701dc03385230a4e0c0c184830d00e601d620b8a6280e7019c29185270f1e105c52f406d80da06b403385250a46149c6b3800914a501b62918ba700cf130452d81e480cb149429184b880c301bc0298845090603a402e800b07ca0afc3a187d7030212a4401869907b9017601f886a80a710b4430401d803a00fe00289108053145428c8028807311ac2378a3c803b007429b87d8805333cc2af8984804f01e4118401d803a14dc423401d804e14dc29f8869003a150c2a085290a2e00a401c80570fe207a443188530f8221ac0168075100a0dfc23784650d1e370c188885b08962bea01cc057000500a601380570006029c2a0802904de01b2014c5370071009e013853710cd009e29b8027005207a429b853f10d211ac00e85430a8214a4287886310a6211c1bf803f0136201402e8d850be60b0c0ff8839188a0ad201fc537108e1504429886303d20074287803f10720d8437789a4807f14dc29f886908d614a43be40278a6e150c3f8401d8a6e15046b3401b82d2064a002c00500a6019a002c067000e006c00284f500a900160338005004e00746f48061003614940328c2b0a9600fc11480750ade1f44039873c807f019c0028027003a37a4030801b0a4a0194615854b00f600a405984d4803b000c033400580ce00740308525000a11246bf4005800a019a00ec067007e019c0e3848f00ce071c00e806100ce071c0138c8f0036149426083f3016e1ca2013c01b0b3a08d4641401b80ce000c29f85410a52019c03083f9003615bc3e8807f0ffe0b5c45b808502e2009a042c83f07f2153428286930d161e7434d879e80ff019c00d856f107e018426d854107f214a428c807f04b208a43cc854d056e1e52033c067012d010e266804280ff09bc03f859c80fb220407640678d7e138a032c2910649018622b8da500ca31f4292806700c212446e4406180c201ec030854b0fba019c0b8856f0fa220fc11d82050a061a7203dc56f0fa21aec41f40678a4a1f1c0e34061887a0784002405d8a6208e202bc4b7103e014e25b804184e6027201fc25f000d00ee22c826d163d001e25b803f000d00d60e08076800f150c45a84b105ee00dc6b3818d0a4a09ec6da8e8109ea115c09c813f0286063c1138e0500a6124c0bb8007038200ec01a80db02520102029c51d0eba01dc16781c700a5013e3bd82b880970654741403f806e22d420a403b903a20aa01cc2310496012a016c077108e214c41c8885005a0fa201bc4db007200dc168803a806f006c01b8387096200e425b80031b1618cc00282f3007e0f6425b823109b60ec424a847901562c94027403f806e22d400282431222362c00d86df0cca0dec44280d2807312c40028037116a24441c3801b0a4a058c647800718ae05fc6828a7d05e6103c02e82310492015a01bc039096e362c00284db09620bdc01b837b0a0200fc5394037800a362c01b405390a6218c016888507de2fd201cc00503c9006e6c5853f000a150417b80030a86244429b85170c66006c21e84390f5a04ec2b08191048608c4431802d16aa082448e401b8006)) (q (ReplayFast.packedGroup 5 0x5425b88130f5e1ccc40880751011005600580a4801b0034009800700060024015800f096e01dc00b872f0f561fac3f480150fc1005e46a846b0062206a009c00700060024015800b001e09fc04784b7106e1ef43f68865102a1f543a880768013001c0018279001100461588551012a009400c809f09360c2c5d4400d8016207a004c001001e002c0038003001a18c42b48e3f033a15ac00e805d09ce13d42788037007e004415b8105001202f2008c00f006e00fc0058a771b160202006c007000606e409f80070006003c61d400b800e000c007882304de2c045ae8dcb09ee04fc2b540078016025c1018e2900a6150c0078007040636d413b8e29031a00340bc80130566056400884c716ea154410a83e6802b0af402d8048802736d413b818d0a8638a4007801e801b017400d803e8017003c005827f000e12e42a8827b0145002e13f88b505ee003c003801309ea01dc25c800b02b205e400684ea802722d42ac8203001e001c6da8e2904ee004c221837b03ca1402009c67b002a004c03040158166056426386eb165d004e2a1818d003d003600681c2801f003c2d085430052000a007c05709be09fc00785190a86150400e8537000609e4047805d008200fc01c825b0f4a03e40008027011a02dc05a80ab0122011c63f8073023219640fe8330801f0084001800f04f2159a007c0210006003c03d827f09ea13dc0098641041a0d340318341002a0bdc0fc400f80f6003c224801708ae15a200bc02104f2000a007c0b9001e008402c80b906f601dc13f82f700f6015c00b80711a69008602b8051116a004403b827f031a097c17b8023081205643ad8021021a0ba4019402382b2217c3ad884b07ee0ba4010cb7d0aa22e2a00fc01f0ae61ebc3e2802d0fe5007e3e887ff005a1eea00dc021009e00b44694015920639ca001c0030a6e00bc011803515761994073827f096e007c03f80150036021c03b82f709ea019c02f881c806715cc406402f800614dc13f80b111f6015401983cb0aca039c01d8077096e154427a806f005e0bb201dc0030a6e008c058827f00aa00cc1e58565072201dc00f84b7048201bc04384f500fa0bb2019c0030a6e00ea00fc023000614dc00f840f1a69007e00180e70006008c03f827f0a6e0bdc03b84b700d6302c0c8806f11f6021c00880d9075602742a3801f056200cc3d3837b121601b40a7401f803e389c045807903f5021e044800280ff108c001406b8482008e0118002805f05e4037807709a20364017806a80cf01fc170405f8aa200ce07980ad03ae0a0c019403581420dec02f80030a6e09fc02a803480bf093c00140558136) (q (ReplayFast.packedGroup 3 0x2940038041012609c40014005800e001400581870bba000a005c007000a1bd403680770016055c26f80850002202c1c0827f001a235c466804d00c90036006888306721bf2006c6470cda20542d68808801712dc4094005800a09ec00285dd096e204c00280090bba12dc29b821b1b6a139c00585b71a42199c33a800d118a0114436400d800a00240c684b70bba16dc0058d210ce217f46da84e71d0201dc2f1887b00d211644a6400b84fe2052004c60d000d001625b817900ee001c13f80030322001404980a7086e179c2db84ed05b602a403780111029001e003800d10e1001e009800700060024015800b001e) (ReplayFast.packedGroup 2 0x2c29b80070002000c21b80b10c82104a000c00b096e001c13f818d0002001441f84370dea133402185f90cda1d8442e40058ae60012000c00b000a001c00484df13ee00041c0804b00ee15cc3ff87d1031a07ac6b486d6801306340058077096e001400485730fa21ffc266808310b9002e01e8005800a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19956 : (runProg 6 (evenMask 217) (s19956,get4 s19956 0) p19956).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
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
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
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
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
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
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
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
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  intro h20 h64 h76 h79 h84 h90 h94 h100 h112 h116 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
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
  have u68 := (R (R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84) u100 100)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s19956 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5110 u20 20) u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5766,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,Z2256,Z3579⟩,⟨⟨(R u7 Z342 7),Z5236,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1614,(R Z6755 u68 68),Z1614,Z1614⟩,Z2556,Z3825⟩,⟨⟨(R Z623 u15 15),(R (R Z5399 u90 90) u112 112),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨Z1823,Z6942,Z1823,Z1823⟩,(R (R u120 Z2928 120) u128 128),(R Z4836 u76 76)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5606,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u57 Z2089 57),Z7448,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3337,(R Z5000 u100 100)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R Z5130 u20 20) u84 84) u100 100),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1390,Z5812,Z1390,Z1390⟩,Z2313,Z3649⟩,⟨⟨Z454,Z5262,Z454,Z454⟩,⟨(R u1 Z1678 1),(R Z6802 u68 68),(R u1 Z1678 1),(R u1 Z1678 1)⟩,(R u116 Z2642 116),Z3868⟩,⟨⟨Z689,(R Z5444 u100 100),Z689,Z689⟩,⟨(R (R Z1921 u69 69) u103 103),Z7061,(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,(R (R u121 Z2964 121) u125 125),(R (R Z4883 u76 76) u112 112)⟩,⟨⟨Z1058,(R Z5636 u112 112),Z1058,Z1058⟩,⟨(R (R Z2157 u46 46) u58 58),Z7527,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3385,(R Z5040 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5151 u20 20) u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z6014 u68 68),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,(R u126 Z2384 126),Z3707⟩,⟨⟨(R Z514 u15 15),(R (R Z5320 u90 90) u112 112),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1728,(R Z6859 u68 68),Z1728,Z1728⟩,(R (R Z2741 u54 54) u61 61),(R Z4749 u76 76)⟩,⟨⟨(R u79 (R u71 Z748 71) 79),(R Z5489 u112 112),(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨Z1959,Z7154,Z1959,Z1959⟩,(R u127 (R u121 Z3056 121) 127),(R (R Z4916 u20 20) u84 84)⟩,⟨⟨(R Z1123 u94 94),(R (R Z5665 u100 100) u112 112),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2196,Z7596,Z2196,Z2196⟩,Z3439,(R (R Z5071 u20 20) u84 84)⟩⟩,⟨⟨⟨Z270,(R (R (R Z5174 u20 20) u84 84) u112 112),Z270,Z270⟩,⟨(R Z1499 u125 125),Z6634,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u64 Z2471 64),Z3757⟩,⟨⟨Z556,(R (R (R Z5356 u90 90) u100 100) u112 112),Z556,Z556⟩,⟨(R Z1762 u100 100),Z6893,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u126 Z2815 126),(R (R Z4784 u76 76) u90 90)⟩,⟨⟨(R u65 Z845 65),Z5551,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1987 7),Z7268,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u127 Z3256 127),(R Z4954 u100 100)⟩,⟨⟨(R (R Z1207 u20 20) u56 56),(R Z5694 u100 100),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z2240,Z7748,Z2240,Z2240⟩,Z3505,(R (R Z5091 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5116 u20 20) u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1347,(R Z5772 u112 112),Z1347,Z1347⟩,Z2260,Z3595⟩,⟨⟨(R u1 Z392 1),Z5241,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1640,(R Z6760 u68 68),Z1640,Z1640⟩,(R (R Z2585 u54 54) u58 58),Z3837⟩,⟨⟨(R u79 Z641 79),(R Z5408 u90 90),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1831,Z6961,Z1831,Z1831⟩,(R u57 Z2946 57),(R (R (R Z4842 u76 76) u100 100) u112 112)⟩,⟨⟨(R Z940 u20 20),Z5612,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u121 Z2115 121),Z7469,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3352,Z5013⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5134 u20 20) u84 84) u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1394,Z5826,Z1394,Z1394⟩,(R (R Z2320 u46 46) u61 61),Z3658⟩,⟨⟨Z462,Z5269,Z462,Z462⟩,⟨(R u65 Z1695 65),(R Z6813 u68 68),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u116 Z2649 116),(R (R Z4051 u20 20) u84 84)⟩,⟨⟨(R Z699 u94 94),(R Z5457 u112 112),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1925,Z7074,Z1925,Z1925⟩,Z3018,(R Z4899 u76 76)⟩,⟨⟨(R Z1074 u69 69),Z5643,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z2164,Z7548,Z2164,Z2164⟩,Z3412,(R (R (R Z5057 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z5157 u20 20) u84 84),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R Z1445 u76 76) u84 84),Z6154,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,(R Z2396 u112 112),Z3713⟩,⟨⟨(R u79 Z531 79),(R (R Z5333 u90 90) u112 112),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1735,(R Z6868 u68 68),Z1735,Z1735⟩,Z2761,(R (R (R Z4754 u20 20) u76 76) u84 84)⟩,⟨⟨Z770,Z5504,Z770,Z770⟩,⟨Z1965,Z7192,Z1965,Z1965⟩,(R u121 Z3060 121),(R Z4925 u100 100)⟩,⟨⟨(R Z1128 u94 94),(R (R Z5673 u100 100) u112 112),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2212,Z7608,Z2212,Z2212⟩,Z3446,(R (R (R Z5077 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R (R Z5185 u20 20) u84 84),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R (R Z1579 u15 15) u63 63),(R Z6715 u68 68),(R (R Z1579 u15 15) u63 63),(R (R Z1579 u15 15) u63 63)⟩,Z2507,Z3776⟩,⟨⟨Z560,(R Z5369 u90 90),Z560,Z560⟩,⟨Z1773,Z6897,Z1773,Z1773⟩,(R (R Z2850 u56 56) u63 63),(R (R (R Z4792 u76 76) u90 90) u112 112)⟩,⟨⟨(R u65 Z853 65),(R Z5588 u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1995 7),Z7283,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128),Z4962⟩,⟨⟨(R u57 Z1239 57),Z5715,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2244,Z7765,Z2244,Z2244⟩,Z3531,(R (R (R Z5095 u20 20) u84 84) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z5120 u20 20) u84 84) u112 112),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1365,Z5781,Z1365,Z1365⟩,(R (R Z2289 u100 100) u112 112),Z3613⟩,⟨⟨(R u65 Z421 65),(R Z5248 u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z6785 u68 68),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,(R u116 Z2599 116),Z3854⟩,⟨⟨Z653,Z5432,Z653,Z653⟩,⟨Z1871,Z7012,Z1871,Z1871⟩,(R u121 Z2952 121),(R Z4859 u76 76)⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),Z5623,(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨(R u121 Z2123 121),Z7504,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3359,Z5019⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5140 u20 20) u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1400,(R Z5839 u112 112),Z1400,Z1400⟩,Z2336,Z3670⟩,⟨⟨(R Z488 u76 76),Z5273,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u65 Z1703 65),(R Z6834 u68 68),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u120 (R u116 Z2693 116) 120),(R Z4307 u90 90)⟩,⟨⟨(R Z704 u94 94),(R Z5466 u112 112),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R (R Z1945 u46 46) u54 54),Z7091,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u57 Z3032 57),(R (R Z4907 u20 20) u84 84)⟩,⟨⟨Z1079,(R Z5654 u100 100),Z1079,Z1079⟩,⟨Z2177,Z7578,Z2177,Z2177⟩,Z3422,(R (R (R Z5061 u20 20) u84 84) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5161 u20 20) u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6382,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R Z2423 u15 15),Z3719⟩,⟨⟨Z548,(R Z5344 u90 90),Z548,Z548⟩,⟨Z1746,Z6885,Z1746,Z1746⟩,(R Z2770 u125 125),(R (R (R Z4758 u20 20) u76 76) u84 84)⟩,⟨⟨(R Z779 u15 15),(R Z5521 u100 100),(R Z779 u15 15),(R Z779 u15 15)⟩,⟨Z1971,Z7223,Z1971,Z1971⟩,(R u116 Z3117 116),(R Z4939 u90 90)⟩,⟨⟨(R u7 Z1143 7),(R (R Z5680 u100 100) u112 112),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2222,Z7638,Z2222,Z2222⟩,Z3456,(R (R (R (R Z5081 u20 20) u84 84) u90 90) u112 112)⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u15 15),(R Z5204 u90 90),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R u127 Z1586 127),(R Z6733 u68 68),(R u127 Z1586 127),(R u127 Z1586 127)⟩,(R u57 Z2522 57),Z3783⟩,⟨⟨Z564,(R Z5377 u90 90),Z564,Z564⟩,⟨(R (R (R Z1813 u67 67) u100 100) u103 103),Z6924,(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R (R Z1813 u67 67) u100 100) u103 103)⟩,(R u120 (R u116 Z2905 116) 120),(R Z4800 u76 76)⟩,⟨⟨Z864,(R Z5592 u100 100),Z864,Z864⟩,⟨Z2041,Z7303,Z2041,Z2041⟩,(R u64 (R u62 Z3277 62) 64),(R Z4979 u100 100)⟩,⟨⟨(R u121 Z1274 121),(R Z5733 u112 112),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2248,Z7808,Z2248,Z2248⟩,Z3550,(R (R Z5100 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5125 u20 20) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1379,(R Z5797 u112 112),Z1379,Z1379⟩,(R (R (R Z2293 u76 76) u100 100) u112 112),Z3642⟩,⟨⟨Z440,(R Z5256 u100 100),Z440,Z440⟩,⟨(R u1 Z1663 1),(R Z6796 u68 68),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2629,Z3861⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5437,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1894,Z7044,Z1894,Z1894⟩,(R u121 Z2957 121),(R Z4866 u76 76)⟩,⟨⟨Z1044,Z5630,Z1044,Z1044⟩,⟨Z2136,Z7523,Z2136,Z2136⟩,Z3376,Z5034⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5146 u20 20) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1407,(R Z5848 u112 112),Z1407,Z1407⟩,(R Z2346 u125 125),Z3689⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z5290,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1720,(R Z6844 u68 68),Z1720,Z1720⟩,(R u116 (R (R Z2716 u84 84) u100 100) 116),(R (R Z4739 u76 76) u100 100)⟩,⟨⟨(R u79 (R u71 Z740 71) 79),Z5479,(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨Z1952,Z7132,Z1952,Z1952⟩,(R u121 Z3046 121),(R (R Z4912 u20 20) u84 84)⟩,⟨⟨(R (R Z1101 u30 30) u54 54),(R Z5658 u100 100),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2186,Z7591,Z2186,Z2186⟩,Z3428,(R (R Z5065 u20 20) u84 84)⟩⟩,⟨⟨⟨Z247,(R (R Z5167 u20 20) u84 84),Z247,Z247⟩,⟨(R (R Z1495 u94 94) u125 125),Z6518,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R u127 (R u79 Z2446 79) 127),Z3737⟩,⟨⟨Z552,(R Z5350 u90 90),Z552,Z552⟩,⟨Z1758,Z6889,Z1758,Z1758⟩,(R u126 Z2807 126),(R (R (R Z4762 u20 20) u76 76) u84 84)⟩,⟨⟨(R (R (R Z810 u72 72) u76 76) u112 112),(R Z5527 u100 100),(R (R (R Z810 u72 72) u76 76) u112 112),(R (R (R Z810 u72 72) u76 76) u112 112)⟩,⟨Z1976,Z7253,Z1976,Z1976⟩,(R u126 Z3207 126),(R Z4947 u90 90)⟩,⟨⟨(R u7 Z1149 7),(R (R Z5688 u100 100) u112 112),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2236,Z7713,Z2236,Z2236⟩,Z3472,(R (R (R Z5086 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u7 Z338 7),Z5220,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6744 u68 68),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u121 Z2542 121),Z3806⟩,⟨⟨Z599,(R (R Z5390 u90 90) u112 112),Z599,Z599⟩,⟨(R (R Z1817 u67 67) u103 103),Z6936,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,(R u120 Z2914 120),(R (R Z4826 u76 76) u100 100)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5598,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z2056 u56 56),Z7413,(R Z2056 u56 56),(R Z2056 u56 56)⟩,Z3323,Z4985⟩,⟨⟨(R u121 Z1280 121),Z5748,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2252,Z3568,(R (R Z5105 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5111 u20 20) u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5768 u112 112),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,Z2257,Z3589⟩,⟨⟨(R u7 Z343 7),Z5237,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1623,(R Z6756 u68 68),Z1623,Z1623⟩,Z2560,Z3830⟩,⟨⟨(R u79 Z628 79),(R (R Z5401 u90 90) u112 112),(R u79 Z628 79),(R u79 Z628 79)⟩,⟨Z1825,Z6949,Z1825,Z1825⟩,(R u57 Z2940 57),(R (R Z4838 u76 76) u100 100)⟩,⟨⟨Z932,Z5609,Z932,Z932⟩,⟨(R u57 Z2095 57),Z7461,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3339,Z5008⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R (R Z5131 u20 20) u84 84) u100 100) u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1391,(R Z5817 u112 112),Z1391,Z1391⟩,(R (R Z2316 u46 46) u61 61),Z3651⟩,⟨⟨Z456,Z5264,Z456,Z456⟩,⟨(R u65 Z1689 65),(R Z6808 u68 68),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u116 Z2645 116),Z3875⟩,⟨⟨Z691,(R (R Z5447 u100 100) u112 112),Z691,Z691⟩,⟨(R Z1922 u69 69),Z7063,(R Z1922 u69 69),(R Z1922 u69 69)⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z4884 u76 76) u112 112)⟩,⟨⟨(R (R Z1070 u69 69) u87 87),Z5638,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R (R Z2159 u46 46) u58 58),Z7539,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3386,Z5043⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5152 u20 20) u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1442 u84 84) u90 90),Z6030,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,(R u126 Z2391 126),Z3708⟩,⟨⟨(R Z515 u15 15),(R Z5325 u90 90),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1729,(R Z6862 u68 68),Z1729,Z1729⟩,(R (R Z2744 u54 54) u61 61),(R (R (R Z4751 u20 20) u76 76) u84 84)⟩,⟨⟨(R u79 (R u71 Z749 71) 79),(R Z5490 u112 112),(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨Z1960,Z7163,Z1960,Z1960⟩,(R u127 (R u121 Z3057 121) 127),(R (R Z4917 u20 20) u84 84)⟩,⟨⟨(R Z1124 u94 94),(R Z5666 u100 100),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2198,Z7598,Z2198,Z2198⟩,Z3441,(R (R (R Z5073 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨Z292,(R (R (R Z5176 u20 20) u84 84) u112 112),Z292,Z292⟩,⟨Z1553,Z6638,Z1553,Z1553⟩,Z2472,Z3760⟩,⟨⟨Z557,(R (R Z5357 u90 90) u100 100),Z557,Z557⟩,⟨Z1763,Z6894,Z1763,Z1763⟩,(R u126 Z2816 126),(R (R Z4786 u76 76) u90 90)⟩,⟨⟨(R u65 Z847 65),(R Z5552 u112 112),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1990 7),Z7273,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u127 Z3257 127),Z4955⟩,⟨⟨(R u120 Z1223 120),(R Z5696 u100 100),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2241,Z7749,Z2241,Z2241⟩,Z3519,(R (R Z5092 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5117 u20 20) u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1349,Z5775,Z1349,Z1349⟩,Z2261,Z3606⟩,⟨⟨(R u1 Z398 1),Z5243,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1649,(R Z6764 u68 68),Z1649,Z1649⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),Z3839⟩,⟨⟨Z644,(R Z5413 u90 90),Z644,Z644⟩,⟨Z1833,Z6976,Z1833,Z1833⟩,(R u57 Z2947 57),(R (R Z4843 u76 76) u100 100)⟩,⟨⟨Z943,Z5613,Z943,Z943⟩,⟨(R u121 Z2117 121),Z7470,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3353,(R Z5014 u112 112)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5136 u20 20) u84 84) u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1395,Z5830,Z1395,Z1395⟩,Z2323,Z3661⟩,⟨⟨Z473,(R Z5270 u112 112),Z473,Z473⟩,⟨(R u65 Z1698 65),(R Z6814 u68 68),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2657,(R (R Z4149 u20 20) u84 84)⟩,⟨⟨(R Z701 u94 94),Z5458,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1928,Z7075,Z1928,Z1928⟩,(R u57 Z3020 57),(R (R Z4904 u20 20) u84 84)⟩,⟨⟨(R (R Z1075 u69 69) u87 87),Z5645,(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨Z2166,Z7553,Z2166,Z2166⟩,Z3413,(R (R Z5058 u20 20) u84 84)⟩⟩,⟨⟨⟨Z163,(R (R (R Z5158 u20 20) u84 84) u112 112),Z163,Z163⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z6218,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,Z2401,Z3715⟩,⟨⟨(R u79 Z538 79),(R (R Z5340 u90 90) u100 100),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1738,(R Z6874 u68 68),Z1738,Z1738⟩,(R Z2766 u125 125),(R (R (R Z4755 u20 20) u76 76) u84 84)⟩,⟨⟨Z771,(R Z5509 u100 100),Z771,Z771⟩,⟨Z1966,Z7198,Z1966,Z1966⟩,Z3071,Z4926⟩,⟨⟨(R u7 Z1135 7),(R Z5674 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2216,Z7613,Z2216,Z2216⟩,Z3449,(R (R (R Z5078 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R (R Z5188 u20 20) u84 84),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1580,(R Z6716 u68 68),Z1580,Z1580⟩,(R u57 Z2509 57),Z3778⟩,⟨⟨Z561,(R Z5371 u90 90),Z561,Z561⟩,⟨Z1787,Z6898,Z1787,Z1787⟩,(R u120 Z2852 120),(R (R Z4793 u76 76) u90 90)⟩,⟨⟨(R u65 Z854 65),(R Z5589 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1996 7),Z7299,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128),Z4964⟩,⟨⟨(R u57 Z1242 57),Z5723,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2245,Z7798,Z2245,Z2245⟩,Z3534,(R (R Z5096 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5121 u20 20) u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1370,Z5784,Z1370,Z1370⟩,(R (R (R Z2290 u76 76) u100 100) u112 112),Z3620⟩,⟨⟨(R u65 Z422 65),(R Z5249 u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1657 u128 128),(R Z6786 u68 68),(R Z1657 u128 128),(R Z1657 u128 128)⟩,(R u116 Z2602 116),Z3858⟩,⟨⟨Z654,Z5433,Z654,Z654⟩,⟨Z1873,Z7018,Z1873,Z1873⟩,(R u121 Z2953 121),(R (R Z4861 u76 76) u112 112)⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R Z5625 u112 112),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R u121 Z2126 121),Z7507,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3372,Z5021⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5141 u20 20) u84 84) u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1401,(R Z5841 u112 112),Z1401,Z1401⟩,(R Z2342 u125 125),Z3674⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z5275,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u65 Z1704 65),(R Z6840 u68 68),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u116 Z2694 116),(R (R (R Z4733 u20 20) u76 76) u84 84)⟩,⟨⟨(R u79 (R u71 Z733 71) 79),Z5469,(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨(R (R Z1949 u46 46) u54 54),Z7097,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u57 Z3033 57),(R (R Z4908 u20 20) u84 84)⟩,⟨⟨Z1082,(R Z5655 u100 100),Z1082,Z1082⟩,⟨Z2180,Z7588,Z2180,Z2180⟩,Z3424,(R (R Z5062 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5163 u20 20) u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6386,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R u127 Z2439 127),Z3722⟩,⟨⟨Z549,(R (R Z5345 u90 90) u112 112),Z549,Z549⟩,⟨Z1755,Z6886,Z1755,Z1755⟩,(R u126 (R u120 Z2800 120) 126),(R (R (R Z4759 u20 20) u76 76) u84 84)⟩,⟨⟨(R Z780 u15 15),(R Z5524 u100 100),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1972,Z7244,Z1972,Z1972⟩,(R Z3120 u128 128),(R (R Z4940 u90 90) u100 100)⟩,⟨⟨(R u7 Z1145 7),(R Z5681 u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2224,Z7663,Z2224,Z2224⟩,Z3458,(R (R (R Z5082 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z5209,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6738 u68 68),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u121 Z2535 121),Z3784⟩,⟨⟨Z566,(R Z5380 u90 90),Z566,Z566⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),Z6925,(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,(R u120 Z2908 120),(R (R Z4801 u76 76) u100 100)⟩,⟨⟨Z882,(R Z5593 u100 100),Z882,Z882⟩,⟨(R Z2053 u56 56),Z7322,(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u64 (R u62 Z3280 62) 64),Z4980⟩,⟨⟨(R u121 Z1276 121),(R Z5734 u112 112),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2249,Z7814,Z2249,Z2249⟩,Z3563,(R (R Z5102 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z5127 u20 20) u84 84) u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1381,(R Z5798 u112 112),Z1381,Z1381⟩,(R (R (R Z2294 u76 76) u100 100) u112 112),Z3644⟩,⟨⟨Z443,Z5258,Z443,Z443⟩,⟨(R u1 Z1666 1),(R Z6798 u68 68),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2632,Z3863⟩,⟨⟨Z680,Z5438,Z680,Z680⟩,⟨Z1905,Z7048,Z1905,Z1905⟩,(R u121 Z2961 121),(R (R Z4869 u76 76) u112 112)⟩,⟨⟨Z1049,(R Z5632 u112 112),Z1049,Z1049⟩,⟨Z2138,Z7524,Z2138,Z2138⟩,Z3380,(R Z5036 u112 112)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5148 u20 20) u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1410,Z5855,Z1410,Z1410⟩,(R Z2347 u125 125),Z3691⟩,⟨⟨Z493,(R Z5294 u112 112),Z493,Z493⟩,⟨Z1723,(R Z6852 u68 68),Z1723,Z1723⟩,Z2719,(R (R Z4744 u76 76) u112 112)⟩,⟨⟨(R u79 (R u71 Z742 71) 79),(R Z5481 u112 112),(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨Z1954,Z7133,Z1954,Z1954⟩,(R u121 Z3047 121),(R (R Z4913 u20 20) u84 84)⟩,⟨⟨Z1103,(R Z5659 u100 100),Z1103,Z1103⟩,⟨Z2187,Z7592,Z2187,Z2187⟩,Z3430,(R (R (R Z5066 u20 20) u84 84) u112 112)⟩⟩,⟨⟨⟨Z267,(R (R Z5170 u20 20) u84 84),Z267,Z267⟩,⟨(R (R Z1496 u94 94) u125 125),Z6554,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,Z2459,Z3738⟩,⟨⟨Z553,(R (R Z5352 u90 90) u100 100),Z553,Z553⟩,⟨(R Z1759 u100 100),Z6890,(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R u126 (R u120 Z2809 120) 126),(R (R (R Z4763 u20 20) u76 76) u84 84)⟩,⟨⟨(R u1 Z827 1),(R Z5530 u100 100),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u7 Z1981 7),Z7261,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z4948 u90 90)⟩,⟨⟨Z1182,(R (R Z5689 u100 100) u112 112),Z1182,Z1182⟩,⟨Z2237,Z7734,Z2237,Z2237⟩,Z3498,(R (R Z5088 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 Z339 7),Z5222,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6749 u68 68),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u121 Z2544 121),Z3808⟩,⟨⟨Z609,(R Z5395 u90 90),Z609,Z609⟩,⟨Z1819,Z6938,Z1819,Z1819⟩,(R u120 (R u116 Z2916 116) 120),(R Z4830 u76 76)⟩,⟨⟨(R Z913 u84 84),(R Z5601 u112 112),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R (R (R Z2078 u72 72) u100 100) u103 103) u112 112),Z7445,(R (R (R (R Z2078 u72 72) u100 100) u103 103) u112 112),(R (R (R (R Z2078 u72 72) u100 100) u103 103) u112 112)⟩,Z3325,Z4987⟩,⟨⟨(R Z1282 u90 90),(R Z5754 u112 112),(R Z1282 u90 90),(R Z1282 u90 90)⟩,Z2253,Z3569,(R (R Z5106 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5113 u20 20) u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5769 u112 112),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,Z2258,Z3593⟩,⟨⟨(R u7 Z344 7),Z5238,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1637,(R Z6757 u68 68),Z1637,Z1637⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),Z3833⟩,⟨⟨(R u79 Z629 79),(R Z5404 u90 90),(R u79 Z629 79),(R u79 Z629 79)⟩,⟨Z1827,Z6951,Z1827,Z1827⟩,(R u57 Z2941 57),(R (R Z4839 u76 76) u100 100)⟩,⟨⟨Z935,(R Z5610 u112 112),Z935,Z935⟩,⟨(R u57 Z2102 57),Z7463,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3341,Z5010⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5132 u20 20) u84 84) u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1392,(R Z5818 u112 112),Z1392,Z1392⟩,(R (R Z2318 u46 46) u61 61),Z3653⟩,⟨⟨Z459,Z5266,Z459,Z459⟩,⟨(R u65 Z1692 65),(R Z6810 u68 68),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u116 Z2646 116),Z3881⟩,⟨⟨Z693,(R Z5448 u100 100),Z693,Z693⟩,⟨(R (R Z1923 u69 69) u103 103),Z7064,(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,(R u126 (R u121 Z2996 121) 126),(R (R Z4887 u76 76) u112 112)⟩,⟨⟨(R (R Z1072 u69 69) u87 87),Z5639,(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨(R (R Z2161 u46 46) u58 58),Z7542,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3388,Z5045⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5153 u20 20) u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1443 u76 76) u90 90),Z6046,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,(R u126 Z2393 126),Z3710⟩,⟨⟨(R Z518 u15 15),(R Z5327 u90 90),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1732,(R Z6864 u68 68),Z1732,Z1732⟩,Z2757,(R (R (R (R Z4752 u20 20) u76 76) u84 84) u90 90)⟩,⟨⟨(R u79 (R u71 Z751 71) 79),(R Z5492 u112 112),(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨Z1961,Z7167,Z1961,Z1961⟩,(R u121 Z3058 121),(R (R Z4919 u20 20) u84 84)⟩,⟨⟨(R Z1126 u94 94),(R Z5668 u100 100),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2207,Z7605,Z2207,Z2207⟩,Z3443,(R (R (R Z5075 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨Z293,(R (R Z5178 u20 20) u84 84),Z293,Z293⟩,⟨Z1564,Z6674,Z1564,Z1564⟩,(R u64 Z2474 64),Z3763⟩,⟨⟨Z558,(R (R Z5361 u90 90) u100 100),Z558,Z558⟩,⟨(R Z1764 u100 100),Z6895,(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R u126 Z2818 126),(R (R (R Z4787 u76 76) u90 90) u100 100)⟩,⟨⟨(R u65 Z849 65),(R Z5568 u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1992 7),Z7274,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R Z4959 u112 112)⟩,⟨⟨(R (R (R Z1229 u72 72) u84 84) u87 87),(R Z5700 u100 100),(R (R (R Z1229 u72 72) u84 84) u87 87),(R (R (R Z1229 u72 72) u84 84) u87 87)⟩,⟨Z2242,Z7750,Z2242,Z2242⟩,Z3524,(R (R Z5093 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5118 u20 20) u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1358,Z5777,Z1358,Z1358⟩,Z2262,Z3608⟩,⟨⟨(R u65 Z415 65),Z5245,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z6779 u68 68),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,(R u116 Z2589 116),Z3840⟩,⟨⟨(R Z650 u69 69),(R Z5424 u112 112),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1836,Z6997,Z1836,Z1836⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z4847 u76 76) u100 100)⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),Z5615,(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨(R u121 Z2119 121),Z7479,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3355,Z5015⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5138 u20 20) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1397,Z5833,Z1397,Z1397⟩,Z2326,Z3663⟩,⟨⟨Z484,Z5271,Z484,Z484⟩,⟨(R u65 Z1700 65),(R Z6831 u68 68),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2658,(R (R Z4151 u20 20) u84 84)⟩,⟨⟨(R Z702 u94 94),Z5462,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1931,Z7077,Z1931,Z1931⟩,(R u57 Z3021 57),(R (R (R Z4905 u20 20) u84 84) u90 90)⟩,⟨⟨Z1076,Z5648,Z1076,Z1076⟩,⟨Z2173,Z7557,Z2173,Z2173⟩,Z3415,(R (R Z5059 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5159 u20 20) u84 84),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1461,Z6362,Z1461,Z1461⟩,Z2402,Z3716⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R Z5341 u90 90),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨Z1743,(R Z6880 u68 68),Z1743,Z1743⟩,(R Z2767 u125 125),(R (R (R (R Z4756 u20 20) u76 76) u84 84) u100 100)⟩,⟨⟨Z774,Z5512,Z774,Z774⟩,⟨Z1968,Z7211,Z1968,Z1968⟩,(R (R Z3095 u52 52) u58 58),(R Z4930 u112 112)⟩,⟨⟨(R u7 Z1137 7),(R Z5676 u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2219,Z7614,Z2219,Z2219⟩,Z3451,(R (R (R Z5079 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),(R Z5195 u90 90),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u79 Z1582 79),(R Z6731 u68 68),(R u79 Z1582 79),(R u79 Z1582 79)⟩,(R u57 Z2512 57),Z3780⟩,⟨⟨Z562,(R (R Z5375 u90 90) u112 112),Z562,Z562⟩,⟨Z1788,Z6900,Z1788,Z1788⟩,(R u127 (R u120 Z2853 120) 127),(R (R Z4794 u76 76) u90 90)⟩,⟨⟨(R u65 Z856 65),(R Z5590 u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1997 7),Z7300,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u127 (R Z3263 u125 125) 127),(R Z4967 u100 100)⟩,⟨⟨(R u57 Z1248 57),Z5730,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2246,Z7799,Z2246,Z2246⟩,Z3545,(R (R Z5097 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5122 u20 20) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1373,(R Z5789 u112 112),Z1373,Z1373⟩,(R (R Z2291 u76 76) u112 112),Z3633⟩,⟨⟨(R u65 Z427 65),(R (R Z5251 u100 100) u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z6788 u68 68),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,Z2611,Z3859⟩,⟨⟨Z657,Z5434,Z657,Z657⟩,⟨Z1879,Z7038,Z1879,Z1879⟩,(R u121 Z2955 121),(R Z4862 u76 76)⟩,⟨⟨Z1023,Z5626,Z1023,Z1023⟩,⟨(R u121 Z2128 121),Z7514,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3373,Z5027⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5142 u20 20) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1404,(R Z5843 u112 112),Z1404,Z1404⟩,(R Z2344 u125 125),Z3675⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z5278 u112 112),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1706,(R Z6841 u68 68),Z1706,Z1706⟩,(R u120 (R u116 Z2697 116) 120),(R Z4734 u76 76)⟩,⟨⟨(R u79 (R u71 Z736 71) 79),Z5471,(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨(R (R Z1950 u46 46) u54 54),Z7103,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u57 Z3034 57),(R (R (R Z4909 u20 20) u84 84) u100 100)⟩,⟨⟨Z1088,(R (R Z5656 u100 100) u112 112),Z1088,Z1088⟩,⟨Z2183,Z7589,Z2183,Z2183⟩,Z3425,(R (R Z5063 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z5165 u20 20) u84 84) u112 112),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1484,Z6410,Z1484,Z1484⟩,(R u79 Z2440 79),Z3724⟩,⟨⟨Z550,(R Z5346 u90 90),Z550,Z550⟩,⟨Z1756,Z6887,Z1756,Z1756⟩,(R u126 Z2803 126),(R (R (R Z4760 u20 20) u76 76) u84 84)⟩,⟨⟨(R Z782 u15 15),(R (R Z5525 u100 100) u112 112),(R Z782 u15 15),(R Z782 u15 15)⟩,⟨Z1973,Z7250,Z1973,Z1973⟩,(R u126 Z3204 126),(R (R Z4945 u90 90) u112 112)⟩,⟨⟨(R u7 Z1146 7),(R Z5685 u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2225,Z7705,Z2225,Z2225⟩,Z3470,(R (R (R Z5083 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u7 Z336 7),Z5213,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u79 Z1591 79),(R Z6739 u68 68),(R u79 Z1591 79),(R u79 Z1591 79)⟩,(R u121 Z2538 121),Z3801⟩,⟨⟨Z569,(R (R Z5383 u90 90) u112 112),Z569,Z569⟩,⟨(R (R Z1815 u67 67) u100 100),Z6927,(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,(R u120 (R u116 Z2910 116) 120),(R Z4811 u76 76)⟩,⟨⟨Z897,(R Z5594 u100 100),Z897,Z897⟩,⟨(R Z2054 u56 56),Z7401,(R Z2054 u56 56),(R Z2054 u56 56)⟩,Z3317,Z4983⟩,⟨⟨(R u121 Z1277 121),(R Z5736 u112 112),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2250,Z7823,Z2250,Z2250⟩,Z3564,(R (R (R Z5103 u20 20) u84 84) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z5128 u20 20) u84 84) u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1388,(R Z5800 u112 112),Z1388,Z1388⟩,Z2295,Z3645⟩,⟨⟨Z452,Z5259,Z452,Z452⟩,⟨(R u1 Z1668 1),(R Z6799 u68 68),(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R Z2634 u52 52),Z3864⟩,⟨⟨Z683,Z5441,Z683,Z683⟩,⟨(R (R Z1919 u69 69) u103 103),Z7049,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,(R u121 Z2962 121),(R Z4874 u76 76)⟩,⟨⟨Z1054,(R Z5633 u112 112),Z1054,Z1054⟩,⟨Z2140,Z7525,Z2140,Z2140⟩,Z3382,(R Z5037 u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5149 u20 20) u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1413,Z5858,Z1413,Z1413⟩,(R u126 Z2380 126),Z3692⟩,⟨⟨Z503,(R Z5296 u112 112),Z503,Z503⟩,⟨Z1724,(R Z6856 u68 68),Z1724,Z1724⟩,Z2735,(R Z4745 u76 76)⟩,⟨⟨(R u79 (R u71 Z745 71) 79),Z5486,(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨Z1955,Z7141,Z1955,Z1955⟩,(R u121 Z3048 121),(R (R (R Z4914 u20 20) u84 84) u112 112)⟩,⟨⟨Z1105,(R Z5661 u100 100),Z1105,Z1105⟩,⟨Z2188,Z7593,Z2188,Z2188⟩,Z3433,(R (R Z5068 u20 20) u84 84)⟩⟩,⟨⟨⟨Z268,(R (R (R Z5172 u20 20) u84 84) u112 112),Z268,Z268⟩,⟨(R (R Z1497 u94 94) u125 125),Z6610,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,Z2461,Z3739⟩,⟨⟨Z554,(R (R Z5353 u90 90) u100 100),Z554,Z554⟩,⟨(R Z1760 u100 100),Z6891,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u126 (R u120 Z2812 120) 126),(R (R (R Z4764 u20 20) u76 76) u84 84)⟩,⟨⟨(R u65 Z840 65),Z5542,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1984 7),Z7265,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u127 Z3254 127),(R Z4950 u90 90)⟩,⟨⟨(R Z1203 u20 20),(R (R Z5691 u100 100) u112 112),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2238,Z7741,Z2238,Z2238⟩,Z3501,(R (R Z5089 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 Z340 7),Z5225,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1606,(R Z6750 u68 68),Z1606,Z1606⟩,(R u121 Z2550 121),Z3823⟩,⟨⟨(R Z620 u15 15),(R (R Z5397 u90 90) u112 112),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1820,Z6939,Z1820,Z1820⟩,(R u120 (R u116 Z2917 116) 120),(R (R Z4831 u76 76) u112 112)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5602,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2083,Z7446,Z2083,Z2083⟩,Z3326,Z4989⟩,⟨⟨Z1296,Z5759,Z1296,Z1296⟩,Z2254,Z3570,(R (R Z5107 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z5115 u20 20) u84 84) u100 100),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1341,(R Z5770 u112 112),Z1341,Z1341⟩,Z2259,Z3594⟩,⟨⟨(R u1 Z389 1),(R Z5240 u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1638,(R Z6759 u68 68),Z1638,Z1638⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),Z3835⟩,⟨⟨Z635,(R Z5406 u90 90),Z635,Z635⟩,⟨Z1829,Z6955,Z1829,Z1829⟩,(R u57 Z2945 57),(R (R Z4840 u76 76) u100 100)⟩,⟨⟨(R Z938 u20 20),Z5611,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u121 Z2112 121),Z7464,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3351,Z5012⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5133 u20 20) u84 84) u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1393,(R Z5821 u112 112),Z1393,Z1393⟩,(R (R Z2319 u46 46) u61 61),Z3656⟩,⟨⟨Z461,Z5268,Z461,Z461⟩,⟨(R u65 Z1694 65),(R Z6811 u68 68),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u116 Z2647 116),(R (R Z4049 u20 20) u84 84)⟩,⟨⟨Z696,(R Z5452 u100 100),Z696,Z696⟩,⟨Z1924,Z7072,Z1924,Z1924⟩,(R u126 (R u121 Z2997 121) 126),(R Z4892 u76 76)⟩,⟨⟨(R (R Z1073 u69 69) u87 87),Z5641,(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨(R (R Z2162 u46 46) u58 58),Z7547,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3390,Z5047⟩⟩,⟨⟨⟨Z159,(R (R Z5155 u20 20) u84 84),Z159,Z159⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z6086,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,(R u126 Z2394 126),Z3712⟩,⟨⟨(R Z519 u15 15),(R (R Z5328 u90 90) u100 100),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1734,(R Z6865 u68 68),Z1734,Z1734⟩,Z2758,(R (R (R Z4753 u20 20) u76 76) u84 84)⟩,⟨⟨Z758,Z5497,Z758,Z758⟩,⟨Z1963,Z7188,Z1963,Z1963⟩,(R u121 Z3059 121),Z4924⟩,⟨⟨(R Z1127 u94 94),(R Z5670 u100 100),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2210,Z7607,Z2210,Z2210⟩,Z3445,(R (R (R (R Z5076 u20 20) u84 84) u90 90) u100 100)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z5181 u20 20) u84 84),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R Z1574 u15 15),(R Z6713 u68 68),(R Z1574 u15 15),(R Z1574 u15 15)⟩,(R Z2476 u46 46),Z3775⟩,⟨⟨Z559,(R (R Z5366 u90 90) u112 112),Z559,Z559⟩,⟨Z1765,Z6896,Z1765,Z1765⟩,Z2825,(R (R Z4789 u76 76) u90 90)⟩,⟨⟨(R u65 Z851 65),(R Z5587 u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1993 7),Z7279,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128),Z4961⟩,⟨⟨Z1235,(R Z5703 u100 100),Z1235,Z1235⟩,⟨Z2243,Z7759,Z2243,Z2243⟩,Z3527,(R (R Z5094 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5119 u20 20) u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1364,Z5779,Z1364,Z1364⟩,Z2271,Z3610⟩,⟨⟨(R u65 Z418 65),(R Z5247 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z6783 u68 68),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,(R u116 Z2590 116),Z3841⟩,⟨⟨Z652,Z5429,Z652,Z652⟩,⟨(R Z1839 u52 52),Z6998,(R Z1839 u52 52),(R Z1839 u52 52)⟩,(R u121 Z2949 121),(R Z4857 u76 76)⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R Z5618 u112 112),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨(R u121 Z2121 121),Z7491,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3357,Z5016⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5139 u20 20) u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1398,(R Z5838 u112 112),Z1398,Z1398⟩,Z2330,Z3665⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z5272,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u65 Z1701 65),(R Z6832 u68 68),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2665,(R Z4305 u90 90)⟩,⟨⟨(R Z703 u94 94),Z5464,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1937,Z7078,Z1937,Z1937⟩,(R u57 Z3022 57),(R (R Z4906 u20 20) u84 84)⟩,⟨⟨Z1077,(R Z5653 u100 100),Z1077,Z1077⟩,⟨Z2175,Z7568,Z2175,Z2175⟩,Z3417,(R (R Z5060 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z5160 u20 20) u84 84),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6370,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2412,Z3718⟩,⟨⟨Z547,(R Z5342 u90 90),Z547,Z547⟩,⟨Z1744,Z6884,Z1744,Z1744⟩,(R Z2769 u125 125),(R (R (R Z4757 u20 20) u76 76) u84 84)⟩,⟨⟨Z777,Z5519,Z777,Z777⟩,⟨Z1969,Z7217,Z1969,Z1969⟩,(R u116 Z3106 116),Z4933⟩,⟨⟨(R u7 Z1139 7),(R Z5678 u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2220,Z7635,Z2220,Z2220⟩,Z3454,(R (R (R Z5080 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R Z5201 u90 90) u112 112),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u127 Z1583 127),(R Z6732 u68 68),(R u127 Z1583 127),(R u127 Z1583 127)⟩,(R u57 Z2518 57),Z3782⟩,⟨⟨Z563,(R Z5376 u90 90),Z563,Z563⟩,⟨Z1791,Z6913,Z1791,Z1791⟩,(R u127 (R u120 Z2856 120) 127),(R (R Z4797 u76 76) u90 90)⟩,⟨⟨Z859,(R (R Z5591 u100 100) u112 112),Z859,Z859⟩,⟨Z2030,Z7302,Z2030,Z2030⟩,(R u64 (R u62 Z3276 62) 64),(R Z4972 u112 112)⟩,⟨⟨(R u57 Z1250 57),(R Z5732 u112 112),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2247,Z7802,Z2247,Z2247⟩,Z3548,(R (R Z5098 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5123 u20 20) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1375,Z5794,Z1375,Z1375⟩,(R (R Z2292 u76 76) u100 100),Z3641⟩,⟨⟨(R u65 Z428 65),(R Z5254 u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1659,(R Z6789 u68 68),Z1659,Z1659⟩,Z2613,Z3860⟩,⟨⟨Z663,(R Z5436 u112 112),Z663,Z663⟩,⟨Z1893,Z7043,Z1893,Z1893⟩,(R u121 Z2956 121),(R Z4863 u76 76)⟩,⟨⟨Z1032,Z5627,Z1032,Z1032⟩,⟨Z2131,Z7517,Z2131,Z2131⟩,Z3375,(R Z5029 u112 112)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5143 u20 20) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1406,(R Z5845 u112 112),Z1406,Z1406⟩,(R Z2345 u125 125),Z3677⟩,⟨⟨(R Z491 u90 90),Z5283,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1712,(R Z6843 u68 68),Z1712,Z1712⟩,(R u120 (R u116 Z2703 116) 120),(R Z4736 u76 76)⟩,⟨⟨(R u79 (R u71 Z739 71) 79),(R Z5474 u112 112),(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨Z1951,Z7124,Z1951,Z1951⟩,(R u127 (R u121 Z3045 121) 127),(R (R Z4911 u20 20) u84 84)⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R Z5657 u100 100),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2185,Z7590,Z2185,Z2185⟩,Z3427,(R (R Z5064 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5166 u20 20) u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1487,Z6478,Z1487,Z1487⟩,(R u127 (R u79 Z2443 79) 127),Z3733⟩,⟨⟨Z551,(R Z5347 u90 90),Z551,Z551⟩,⟨Z1757,Z6888,Z1757,Z1757⟩,(R u126 Z2806 126),(R (R (R (R Z4761 u20 20) u76 76) u84 84) u112 112)⟩,⟨⟨(R u79 Z787 79),(R Z5526 u100 100),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1975,Z7252,Z1975,Z1975⟩,(R u126 Z3205 126),(R Z4946 u90 90)⟩,⟨⟨(R u7 Z1148 7),(R (R Z5687 u100 100) u112 112),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2233,Z7707,Z2233,Z2233⟩,Z3471,(R (R (R Z5084 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u7 Z337 7),Z5216,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u127 Z1592 127),(R Z6743 u68 68),(R u127 Z1592 127),(R u127 Z1592 127)⟩,(R u121 Z2541 121),Z3805⟩,⟨⟨Z572,(R Z5388 u90 90),Z572,Z572⟩,⟨(R (R (R Z1816 u67 67) u100 100) u103 103),Z6928,(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R (R Z1816 u67 67) u100 100) u103 103)⟩,(R u120 (R u116 Z2911 116) 120),(R (R Z4814 u76 76) u100 100)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5596 u100 100),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z2055 u56 56),Z7407,(R Z2055 u56 56),(R Z2055 u56 56)⟩,Z3318,(R Z4984 u112 112)⟩,⟨⟨(R u121 Z1279 121),Z5745,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2251,Z7829,Z2251,Z2251⟩,Z3566,(R (R Z5104 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R Z5129 u20 20) u84 84) u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1389,Z5805,Z1389,Z1389⟩,Z2310,Z3647⟩,⟨⟨Z453,(R Z5261 u112 112),Z453,Z453⟩,⟨(R u1 Z1672 1),(R Z6801 u68 68),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R Z2637 u52 52),Z3866⟩,⟨⟨Z685,(R Z5443 u100 100),Z685,Z685⟩,⟨(R (R Z1920 u69 69) u103 103),Z7060,(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,(R u121 Z2963 121),(R (R Z4876 u76 76) u112 112)⟩,⟨⟨Z1056,(R Z5634 u112 112),Z1056,Z1056⟩,⟨Z2151,Z7526,Z2151,Z2151⟩,Z3384,(R Z5038 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z5150 u20 20) u84 84) u112 112),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1427,(R Z5974 u68 68),Z1427,Z1427⟩,(R u126 Z2382 126),Z3696⟩,⟨⟨Z509,Z5308,Z509,Z509⟩,⟨Z1726,(R Z6858 u68 68),Z1726,Z1726⟩,(R (R Z2740 u54 54) u61 61),(R Z4746 u76 76)⟩,⟨⟨(R u79 (R u71 Z746 71) 79),(R Z5488 u112 112),(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨Z1957,Z7148,Z1957,Z1957⟩,(R u127 (R u121 Z3055 121) 127),(R (R Z4915 u20 20) u84 84)⟩,⟨⟨Z1108,(R Z5663 u100 100),Z1108,Z1108⟩,⟨Z2189,Z7594,Z2189,Z2189⟩,Z3437,(R (R Z5069 u20 20) u84 84)⟩⟩,⟨⟨⟨Z269,(R (R (R Z5173 u20 20) u84 84) u112 112),Z269,Z269⟩,⟨(R (R Z1498 u94 94) u125 125),Z6614,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,Z2463,Z3756⟩,⟨⟨Z555,(R (R Z5355 u90 90) u100 100),Z555,Z555⟩,⟨(R Z1761 u100 100),Z6892,(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u126 (R u120 Z2813 120) 126),(R (R (R Z4766 u20 20) u76 76) u84 84)⟩,⟨⟨(R u65 Z843 65),(R Z5544 u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1986 7),Z7267,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u127 Z3255 127),Z4953⟩,⟨⟨(R (R Z1204 u20 20) u56 56),(R Z5693 u100 100),(R (R Z1204 u20 20) u56 56),(R (R Z1204 u20 20) u56 56)⟩,⟨Z2239,Z7743,Z2239,Z2239⟩,Z3503,(R (R (R Z5090 u20 20) u84 84) u100 100)⟩⟩,⟨⟨⟨(R u7 Z341 7),(R Z5235 u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1612,(R Z6754 u68 68),Z1612,Z1612⟩,(R u121 Z2551 121),Z3824⟩,⟨⟨(R Z621 u15 15),(R (R Z5398 u90 90) u112 112),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1822,Z6941,Z1822,Z1822⟩,(R u120 (R u116 Z2923 116) 120),(R Z4832 u76 76)⟩,⟨⟨(R Z915 u90 90),Z5604,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u57 Z2086 57),Z7447,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3328,(R (R Z4995 u100 100) u112 112)⟩,⟨⟨(R (R Z1310 u30 30) u58 58),(R Z5761 u112 112),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,Z2255,Z3572,(R (R (R Z5108 u20 20) u84 84) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19956 ok19956)
