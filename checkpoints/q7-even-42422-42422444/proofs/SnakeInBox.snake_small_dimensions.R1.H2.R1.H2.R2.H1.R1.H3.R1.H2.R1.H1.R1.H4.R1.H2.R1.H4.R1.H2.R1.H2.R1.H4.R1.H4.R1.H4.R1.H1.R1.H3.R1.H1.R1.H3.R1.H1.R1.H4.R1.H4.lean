import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s30425 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375437) (lf 90117) (lf 90117)) (node (lf 15369281699) (lf 102263037575208) (lf 15369281699) (lf 15369281699)) (node (lf 55531042086981) (lf 1117024657439916144) (lf 55531042086981) (lf 55531042086981)) (node (lf 14899970264) (lf 8781505944386189901844) (lf 14899970264) (lf 14899970264))) (node (node (lf 221195) (lf 1116978478823964700) (lf 221195) (lf 221195)) (node (lf 1351104630041640972) (lf 918828890439909420) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14564270217) (lf 891787497707929608) (lf 14564270217) (lf 14564270217)) (node (lf 62129453998121) (lf 738675003700281370) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 10403111059) (lf 981894679258415176) (lf 10403111059) (lf 10403111059)) (node (lf 1532083) (lf 9150449853951027707962) (lf 1532083) (lf 1532083)) (node (lf 1646737) (lf 8191327221019652587528) (lf 1646737) (lf 1646737)) (node (lf 8121147495) (lf 747687705076613156) (lf 8121147495) (lf 8121147495))) (node (node (lf 8043492070650799079562) (lf 7895981168451274506268) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 34638576050203) (lf 8486529204579442917448) (lf 34638576050203) (lf 34638576050203)) (node (lf 9076798001593970114710) (lf 7453277316283856453644) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3244315) (lf 7969876242132420296752) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1204359) (lf 3162463) (lf 1204359) (lf 1204359)) (node (lf 819750800901554310) (lf 1080973869248479272) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7822338331541218279556) (lf 5682263782215928414216) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13134550210374361710628) (lf 8191048005539336503318) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 112711552835717) (lf 126453166161960) (lf 112711552835717) (lf 112711552835717)) (node (lf 1433647) (lf 7527109351664846848054) (lf 1433647) (lf 1433647)) (node (lf 42336231399437) (lf 6494001586253917896712) (lf 42336231399437) (lf 42336231399437)) (node (lf 129757540335786) (lf 7010510430214329516058) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 954848892909928580) (lf 1117009263874179083) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12349374612) (lf 1080966173606936634) (lf 12349374612) (lf 12349374612)) (node (lf 14698569875) (lf 7969660049559096819724) (lf 14698569875) (lf 14698569875)) (node (lf 13872496543862660726840) (lf 972867686445547556) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 86321998758028) (lf 7896107269240841109532) (lf 86321998758028) (lf 86321998758028)) (node (lf 69823350956087) (lf 9150611993433217990732) (lf 69823350956087) (lf 69823350956087)) (node (lf 136903762043081) (lf 675621310113693716) (lf 136903762043081) (lf 136903762043081)) (node (lf 3227943) (lf 1071957873766760504) (lf 3227943) (lf 3227943)))) (node (node (node (lf 9463472261) (lf 3260783) (lf 9463472261) (lf 9463472261)) (node (lf 57727649128485) (lf 117656200593448) (lf 57727649128485) (lf 57727649128485)) (node (lf 127007486189767) (lf 675614713043927048) (lf 127007486189767) (lf 127007486189767)) (node (lf 108203214755541699262988326) (lf 7969732112650693017622) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1433745) (lf 900819990092513334) (lf 1433745) (lf 1433745)) (node (lf 12819226795) (lf 864791192469504054) (lf 12819226795) (lf 12819226795)) (node (lf 130305886822541) (lf 6789194527430081380360) (lf 130305886822541) (lf 130305886822541)) (node (lf 110621361578709332299202606) (lf 90166933094432) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 2214780937) (lf 1080989263955099748) (lf 2214780937) (lf 2214780937)) (node (lf 135802102669463) (lf 8486457142587358347328) (lf 135802102669463) (lf 135802102669463)) (node (lf 990910679573217428) (lf 6272586616372495335436) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 925761) (lf 7453313359374526644262) (lf 925761) (lf 925761))) (node (node (lf 10671579287) (lf 981870489130188828) (lf 10671579287) (lf 10671579287)) (node (lf 864796144299327646) (lf 1026937271729553492) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 999920078253867162) (lf 7231817312605183361044) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3522861) (lf 972886378143219782) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1237127) (lf 3187075) (lf 1237127) (lf 1237127)) (node (lf 102816082665643) (lf 9150404810258172526636) (lf 102816082665643) (lf 102816082665643)) (node (lf 57730333745221) (lf 6125012661583527231496) (lf 57730333745221) (lf 57730333745221)) (node (lf 57731273498697) (lf 7231952421693516349462) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 2214731785) (lf 918839882200645643) (lf 2214731785) (lf 2214731785)) (node (lf 132503030849709) (lf 8855464076158700388406) (lf 132503030849709) (lf 132503030849709)) (node (lf 14966972615) (lf 7969849198544423469064) (lf 14966972615) (lf 14966972615)) (node (lf 132507124990128) (lf 104460584468512) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 10330573028832359645192) (lf 1117024658043895920) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 4362543159) (lf 1026926276613275712) (lf 4362543159) (lf 4362543159)) (node (lf 122610110881943) (lf 972854491231813644) (lf 122610110881943) (lf 122610110881943)) (node (lf 3244301) (lf 1071947978162110502) (lf 3244301) (lf 3244301))) (node (node (lf 11208532131) (lf 94566456066088) (lf 11208532131) (lf 11208532131)) (node (lf 5033746499) (lf 8855464095949909688410) (lf 5033746499) (lf 5033746499)) (node (lf 12913148743045081579550) (lf 6494001592850987663380) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3350935)))) (node (node (node (node (lf 286731) (lf 3539277) (lf 286731) (lf 286731)) (node (lf 1026915284114751620) (lf 963875879145439272) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 117111747289283) (lf 630578716770140168) (lf 117111747289283) (lf 117111747289283)) (node (lf 1876195) (lf 7453376399873705295892) (lf 1876195) (lf 1876195))) (node (node (lf 1269899) (lf 100064886702120) (lf 1269899) (lf 1269899)) (node (lf 130304007577771) (lf 8855401020266358947884) (lf 130304007577771) (lf 130304007577771)) (node (lf 99739700883462732043010058) (lf 6125057697579801018376) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 108807751488355205353373736) (lf 828746997589868570) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 14161240211) (lf 1035937874786959432) (lf 14161240211) (lf 14161240211)) (node (lf 12282388643) (lf 918836587021303866) (lf 12282388643) (lf 12282388643)) (node (lf 1728595) (lf 5534689831825006821388) (lf 1728595) (lf 1728595)) (node (lf 8523800631) (lf 7969759141945038684196) (lf 8523800631) (lf 8523800631))) (node (node (lf 1286173) (lf 7379517370382741323804) (lf 1286173) (lf 1286173)) (node (lf 1414162721943142426) (lf 9150620998433449492552) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 5973401685) (lf 8191183108030599725068) (lf 5973401685) (lf 5973401685)) (node (lf 3391773) (lf 972874283515314224) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1335435) (lf 3514795) (lf 1335435) (lf 1335435)) (node (lf 8486322024707295297670) (lf 963882476215304232) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8412670172896167501956) (lf 6272559592575707807752) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 130307497435301) (lf 792716001010778134) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 7527046280383705464964) (lf 136347495235595) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449485359) (lf 8486340043499488362550) (lf 7449485359) (lf 7449485359)) (node (lf 182524098150412) (lf 7305658325498614562824) (lf 182524098150412) (lf 182524098150412)) (node (lf 1941709) (lf 6789167515727921758234) (lf 1941709) (lf 1941709))) (node (node (lf 100615985488019) (lf 1035945568885194763) (lf 100615985488019) (lf 100615985488019)) (node (lf 34638307581975) (lf 7896107289032050409536) (lf 34638307581975) (lf 34638307581975)) (node (lf 1531272257522516036) (lf 5682272791614206427148) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 136905708208312) (lf 7453250308979743342630) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 120956816359564) (lf 8855337961075482624028) (lf 120956816359564) (lf 120956816359564)) (node (lf 69823216705583) (lf 9150666036628746534988) (lf 69823216705583) (lf 69823216705583)) (node (lf 16711885001) (lf 6789077440436839301140) (lf 16711885001) (lf 16711885001)) (node (lf 3408169) (lf 891817186803892286) (lf 3408169) (lf 3408169)))) (node (node (node (lf 10000375941) (lf 3457393) (lf 10000375941) (lf 10000375941)) (node (lf 31339370061833) (lf 1035953265466703912) (lf 31339370061833) (lf 31339370061833)) (node (lf 7896134315035445444742) (lf 6493929528659879837704) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 135805726941383) (lf 6789149499130388987926) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1695883) (lf 1116992772206690358) (lf 1695883) (lf 1695883)) (node (lf 16040583343) (lf 9150503894947532996662) (lf 16040583343) (lf 16040583343)) (node (lf 6375989323) (lf 8191147077034557440008) (lf 6375989323) (lf 6375989323)) (node (lf 16175194287) (lf 91266444738592) (lf 16175194287) (lf 16175194287))) (node (node (lf 5972877321) (lf 1117018061242564708) (lf 5972877321) (lf 5972877321)) (node (lf 105015642742935) (lf 8043744292016778559552) (lf 105015642742935) (lf 105015642742935)) (node (lf 1761367) (lf 7305604284502109274124) (lf 1761367) (lf 1761367)) (node (lf 3318163) (lf 8781478932684030279718) (lf 3318163) (lf 3318163))) (node (node (lf 14966579351) (lf 9150666010240467468316) (lf 14966579351) (lf 14966579351)) (node (lf 1581121) (lf 1080980467258097748) (lf 1581121) (lf 1581121)) (node (lf 1810651) (lf 693635713455046676) (lf 1810651) (lf 1810651)) (lf 3309873))) (node (node (node (lf 2751537157) (lf 109960223064075) (lf 2751537157) (lf 2751537157)) (node (lf 11745452195) (lf 837764097147093036) (lf 11745452195) (lf 11745452195)) (node (lf 12101532535098123534404) (lf 7010456377123196321800) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 62129454243881) (lf 7231979443291280621590) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 11879456909) (lf 981890281211904064) (lf 11879456909) (lf 11879456909)) (node (lf 132503030833297) (lf 9150620988537844842550) (lf 132503030833297) (lf 132503030833297)) (node (lf 1695949) (lf 7453367386077380771848) (lf 1695949) (lf 1695949)) (node (lf 811059) (lf 107759119400992) (lf 811059) (lf 811059))) (node (node (lf 50031738724379) (lf 131949851967499) (lf 50031738724379) (lf 50031738724379)) (node (lf 8120639543) (lf 9150666030031676768320) (lf 8120639543) (lf 8120639543)) (node (lf 122609976631495) (lf 7969732107153134878732) (lf 122609976631495) (lf 122609976631495)) (node (lf 3244303) (lf 7010591503803715354666) (lf 3244303) (lf 3244303))) (node (node (lf 11476983971) (lf 918834384642424872) (lf 11476983971) (lf 11476983971)) (node (lf 14161584323) (lf 9150666044325327929434) (lf 14161584323) (lf 14161584323)) (node (lf 14967070935) (lf 7010555462912068419604) (lf 14967070935) (lf 14967070935)) (lf 3211591)))) (node (node (node (node (lf 548899) (lf 3473749) (lf 548899) (lf 548899)) (node (lf 88859811084653856798556166) (lf 1080969471201902632) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 125908377215173) (lf 6493884492663606050824) (lf 125908377215173) (lf 125908377215173)) (node (lf 15504007363) (lf 8191264177221939052564) (lf 15504007363) (lf 15504007363))) (node (node (lf 24740957921293) (lf 109960223064104) (lf 24740957921293) (lf 24740957921293)) (node (lf 130304007577765) (lf 8855464070661142249516) (lf 130304007577765) (lf 130304007577765)) (node (lf 13893214411) (lf 7010501413119470108680) (lf 13893214411) (lf 13893214411)) (node (lf 15906463915) (lf 972862187813208090) (lf 15906463915) (lf 15906463915))) (node (node (lf 10182981046450943836164) (lf 109960223506504) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12416606373) (lf 963872583295090746) (lf 12416606373) (lf 12416606373)) (node (lf 14430150867) (lf 6124985642184786214924) (lf 14430150867) (lf 14430150867)) (node (lf 16712130791) (lf 7969786163542802956324) (lf 16712130791) (lf 16712130791))) (node (node (lf 18143888187405) (lf 9150422815860589019164) (lf 18143888187405) (lf 18143888187405)) (node (lf 104466155454634) (lf 1117002667207360584) (lf 104466155454634) (lf 104466155454634)) (node (lf 5973385289) (lf 855760901994168332) (lf 5973385289) (lf 5973385289)) (node (lf 3522845) (lf 7305793459875714990136) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1597603) (lf 3457381) (lf 1597603) (lf 1597603)) (node (lf 57727112241189) (lf 1117004865827602472) (lf 57727112241189) (lf 57727112241189)) (node (lf 56630687899719) (lf 7231790284410349322248) (lf 56630687899719) (lf 56630687899719)) (node (lf 1062975421309026468) (lf 891795194289324054) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 647185) (lf 837764098019508268) (lf 647185) (lf 647185)) (node (lf 4228243495) (lf 7527136373262611120182) (lf 4228243495) (lf 4228243495)) (node (lf 121509793849541) (lf 8781397851398063046664) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175177901) (lf 8191210137324945391642) (lf 16175177901) (lf 16175177901))) (node (node (lf 963857191810515078) (lf 117656200593419) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 105015777091763) (lf 8855337980866691924032) (lf 105015777091763) (lf 105015777091763)) (node (lf 119311307530437) (lf 6493929530858903093260) (lf 119311307530437) (lf 119311307530437)) (node (lf 8523735135) (lf 7010555472807673069606) (lf 8523735135) (lf 8523735135))) (node (node (lf 4228128799) (lf 918820094346887196) (lf 4228128799) (lf 4228128799)) (node (lf 106115691405487) (lf 8855401042256591503444) (lf 106115691405487) (lf 106115691405487)) (node (lf 1558297154224275530) (lf 7969669061156398088212) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3195179) (lf 7969885260326791331908) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13221666949) (lf 3506547) (lf 13221666949) (lf 13221666949)) (node (lf 89464347826477860678582308) (lf 1080990361923141672) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 8486466157489704943750) (lf 7305586267904576503816) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1108016365720846534) (lf 747680008495218710) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1433759) (lf 864793392365174842) (lf 1433759) (lf 1433759)) (node (lf 35737416605737) (lf 9150539923744552026166) (lf 35737416605737) (lf 35737416605737)) (node (lf 7449862223) (lf 7305739390291907379208) (lf 7449862223) (lf 7449862223)) (node (lf 1080995317645164718) (lf 855785088431357984) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 5972959253) (lf 1080990363466727526) (lf 5972959253) (lf 5972959253)) (node (lf 7010591510958326464662) (lf 963875881829974080) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65427317907527) (lf 738667307118886924) (lf 65427317907527) (lf 65427317907527)) (node (lf 3178761) (lf 8191210143922015158310) (lf 3178761) (lf 3178761))) (node (node (lf 4362346525) (lf 864785690750451752) (lf 4362346525) (lf 4362346525)) (node (lf 106115624272048) (lf 981902374967394390) (lf 106115624272048) (lf 106115624272048)) (node (lf 1810645) (lf 792714901499150356) (lf 1810645) (lf 1810645)) (lf 3359035))) (node (node (node (lf 79791760605864921497911300) (lf 819740903416971292) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1417261) (lf 8412580083304722071596) (lf 1417261) (lf 1417261)) (node (lf 119310502125765) (lf 8191047997842755108872) (lf 119310502125765) (lf 119310502125765)) (node (lf 66528037642341) (lf 7969876227838769135638) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1450129) (lf 1080969472745799744) (lf 1450129) (lf 1450129)) (node (lf 1080961229026328720) (lf 1116992771602710582) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1974479) (lf 7453376393276635529224) (lf 1974479) (lf 1974479)) (node (lf 2023635) (lf 122052770775072) (lf 2023635) (lf 2023635))) (node (node (lf 85232590957989897410068490) (lf 136347898544139) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8120639529) (lf 918844283602698312) (lf 8120639529) (lf 8120639529)) (node (lf 122609976533143) (lf 7969741114352389636108) (lf 122609976533143) (lf 122609976533143)) (node (lf 3227925) (lf 882798992432857130) (lf 3227925) (lf 3227925))) (node (node (lf 15235113123) (lf 1026920777309929512) (lf 15235113123) (lf 15235113123)) (node (lf 15235342531) (lf 9150621013826612281444) (lf 15235342531) (lf 15235342531)) (node (lf 14967038111) (lf 7010591491709087449108) (lf 14967038111) (lf 14967038111)) (lf 3342663)))) (node (node (node (node (lf 1204357) (lf 3359067) (lf 1204357) (lf 1204357)) (node (lf 100617059360931) (lf 954873077803057192) (lf 100617059360931) (lf 100617059360931)) (node (lf 117111747289221) (lf 7969624018563054534664) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876069) (lf 6051225692985136201750) (lf 1876069) (lf 1876069))) (node (node (lf 81000833945388945089052676) (lf 119856096297000) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1062946280693907620) (lf 9150666019036560490540) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14698537163) (lf 8191093033839028895752) (lf 14698537163) (lf 14698537163)) (node (lf 15235375275) (lf 7010501423015074758682) (lf 15235375275) (lf 15235375275))) (node (node (lf 10537312389) (lf 1117004867103031372) (lf 10537312389) (lf 10537312389)) (node (lf 12349489316) (lf 1026922978078392378) (lf 12349489316) (lf 12349489316)) (node (lf 14698602707) (lf 7010429357724455305228) (lf 14698602707) (lf 14698602707)) (node (lf 16577781943) (lf 7231979450987862016036) (lf 16577781943) (lf 16577781943))) (node (node (lf 1279039888305586188) (lf 9150449837458353291292) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 855786745484361882) (lf 963882478899740748) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 119311441764553) (lf 891789699013197836) (lf 119311441764553) (lf 119311441764553)) (node (lf 3277089) (lf 891813888269008952) (lf 3277089) (lf 3277089)))) (node (node (node (lf 2483101701) (lf 3309929) (lf 2483101701) (lf 2483101701)) (node (lf 31338833174537) (lf 1117009263874179112) (lf 31338833174537) (lf 31338833174537)) (node (lf 98531217821735768226848774) (lf 8191020976244990836744) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 61029942616103) (lf 6272631657866327261206) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 81605370723245044590002182) (lf 1116987274916986924) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879702695) (lf 8412580088802280210486) (lf 11879702695) (lf 11879702695)) (node (lf 13758931085) (lf 7453250292487068925960) (lf 13758931085) (lf 13758931085)) (node (lf 1957999) (lf 765702099425329184) (lf 1957999) (lf 1957999))) (node (node (lf 2214780949) (lf 119855223881739) (lf 2214780949) (lf 2214780949)) (node (lf 105015777091735) (lf 918839885556187200) (lf 105015777091735) (lf 105015777091735)) (node (lf 121510599237781) (lf 7969669056758351577100) (lf 121510599237781) (lf 121510599237781)) (node (lf 1040497) (lf 792724800862027814) (lf 1040497) (lf 1040497))) (node (node (lf 6375596059) (lf 8043744272225569259548) (lf 6375596059) (lf 6375596059)) (node (lf 105015911309487) (lf 9150566961834990714964) (lf 105015911309487) (lf 105015911309487)) (node (lf 122610245066907) (lf 6125012668180596998164) (lf 122610245066907) (lf 122610245066907)) (node (lf 3391789) (lf 972885278631592004) (lf 3391789) (lf 3391789)))) (node (node (node (lf 188423) (lf 3424633) (lf 188423) (lf 188423)) (node (lf 32438747504683) (lf 131949851967528) (lf 32438747504683) (lf 32438747504683)) (node (lf 40136939708425) (lf 675614717875765256) (lf 40136939708425) (lf 40136939708425)) (node (lf 1108016365720617126) (lf 7305703369191469744150) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1187857) (lf 1116994971498381370) (lf 1187857) (lf 1187857)) (node (lf 91880723694654925561987088) (lf 963870384271835190) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1958095) (lf 828737105206640648) (lf 1958095) (lf 1958095)) (node (lf 16175194349) (lf 101162049536032) (lf 16175194349) (lf 16175194349))) (node (node (lf 3825475593) (lf 1117019159478976523) (lf 3825475593) (lf 3825475593)) (node (lf 9076653869361651826838) (lf 981890280339488832) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103367511405016791359471638) (lf 855760899175350284) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3293449) (lf 882796793409601574) (lf 3293449) (lf 3293449))) (node (node (lf 2885984291) (lf 963864884028997672) (lf 2885984291) (lf 2885984291)) (node (lf 12953518256) (lf 1035945570495938646) (lf 12953518256) (lf 12953518256)) (node (lf 14832803997) (lf 891794094777696276) (lf 14832803997) (lf 14832803997)) (lf 3506491))) (node (node (node (lf 109960357789828) (lf 1035913685262712860) (lf 109960357789828) (lf 109960357789828)) (node (lf 26941055082509) (lf 7822320301741961707564) (lf 26941055082509) (lf 26941055082509)) (node (lf 119310502125705) (lf 792708304429383688) (lf 119310502125705) (lf 119310502125705)) (node (lf 66527500738601) (lf 891795196571336726) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 10134659219) (lf 105562176995392) (lf 10134659219) (lf 10134659219)) (node (lf 1466419) (lf 7896071256936496496698) (lf 1466419) (lf 1466419)) (node (lf 1974477) (lf 8781541966586139164680) (lf 1974477) (lf 1974477)) (node (lf 1728691) (lf 7010510435711887654948) (lf 1728691) (lf 1728691))) (node (node (lf 120407060603027) (lf 900805692213231644) (lf 120407060603027) (lf 120407060603027)) (node (lf 16711688377) (lf 9150548940839411433544) (lf 16711688377) (lf 16711688377)) (node (lf 8191327264458147414166) (lf 7231889365801174908940) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3293463) (lf 828759095439196208) (lf 3293463) (lf 3293463))) (node (node (lf 55528357437477) (lf 100064014286888) (lf 55528357437477) (lf 55528357437477)) (node (lf 1613893) (lf 1117018060370149476) (lf 1613893) (lf 1613893)) (node (lf 14967087321) (lf 7305766418486741418004) (lf 14967087321) (lf 14967087321)) (lf 3195211))))) (node (node (node (node (node (lf 286725) (lf 3440973) (lf 286725) (lf 286725)) (node (lf 11611185285) (lf 900825483422728232) (lf 11611185285) (lf 11611185285)) (node (lf 97926681115941660810297348) (lf 5460866824533992112136) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1859683) (lf 7305793440084505690132) (lf 1859683) (lf 1859683))) (node (node (lf 352267) (lf 85770362912779) (lf 352267) (lf 352267)) (node (lf 1351106279510409228) (lf 8855392013067104190508) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 972888033719779464) (lf 972852292208558088) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 66527500509225) (lf 747682203089240090) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 12013723795) (lf 1026930675263766600) (lf 12013723795) (lf 12013723795)) (node (lf 1466531) (lf 9150485882748046737466) (lf 1466531) (lf 1466531)) (node (lf 16174882961) (lf 972852293282758664) (lf 16174882961) (lf 16174882961)) (node (lf 8121147479) (lf 8781397866791225835556) (lf 8121147479) (lf 8121147479))) (node (node (lf 8043618172539944263818) (lf 9150359765465805717532) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1414164371814629418) (lf 8855464086054305038408) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1777753) (lf 7969786150348663422988) (lf 1777753) (lf 1777753)) (node (lf 3277083) (lf 8191237171017337569328) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1335431) (lf 3277151) (lf 1335431) (lf 1335431)) (node (lf 1035923583015338118) (lf 1117002666804314152) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8412634141899923931268) (lf 666607513789169672) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1603336999258325028) (lf 693636812966674454) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 112711552966797) (lf 131950455947304) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288719403) (lf 7822257256844736544822) (lf 3288719403) (lf 3288719403)) (node (lf 182524098199620) (lf 6789149491433807593480) (lf 182524098199620) (lf 182524098199620)) (node (lf 130857051963562) (lf 7305658335394219212826) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1237015) (lf 1117009265149542484) (lf 1237015) (lf 1237015)) (node (lf 1499191) (lf 1116994970625966138) (lf 1499191) (lf 1499191)) (node (lf 8043744303020015894674) (lf 8191020978444014092300) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 136905775325369) (lf 1071946878650482724) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 120956816408724) (lf 8043681221830785957916) (lf 120956816408724) (lf 120956816408724)) (node (lf 69823350956063) (lf 1026932873683042380) (lf 69823350956063) (lf 69823350956063)) (node (lf 14564368585) (lf 6051207677487115059220) (lf 14564368585) (lf 14564368585)) (node (lf 3260711) (lf 7305793463174249873470) (lf 3260711) (lf 3260711)))) (node (node (node (lf 10000343173) (lf 3285391) (lf 10000343173) (lf 10000343173)) (node (lf 31338833158153) (lf 1035947767908483112) (lf 31338833158153) (lf 31338833158153)) (node (lf 127008023060679) (lf 6051207670890045292552) (lf 127008023060679) (lf 127008023060679)) (node (lf 131407143526599) (lf 738672809240461334) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1695889) (lf 981884783653765174) (lf 1695889) (lf 1695889)) (node (lf 16040452267) (lf 9150485880549023481910) (lf 16040452267) (lf 16040452267)) (node (lf 8707854107422429315212) (lf 7010555456314998652936) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13503584176538181550126) (lf 792724797103849504) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 3825475607) (lf 1080989264223535204) (lf 3825475607) (lf 3825475607)) (node (lf 105015642841255) (lf 8855392024062220468288) (lf 105015642841255) (lf 105015642841255)) (node (lf 972894631594852500) (lf 6789095450437302304780) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3187075) (lf 7969822193439333613606) (lf 3187075) (lf 3187075))) (node (node (lf 12819095707) (lf 8855464061865049227292) (lf 12819095707) (lf 12819095707)) (node (lf 864796144299262110) (lf 9150621005030519259220) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 999920078253801626) (lf 7305604288900155785236) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3178801) (lf 999907975907491910) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1368199) (lf 3219847) (lf 1368199) (lf 1368199)) (node (lf 102815948431523) (lf 819749698637578284) (lf 102815948431523) (lf 102815948431523)) (node (lf 48933166948361) (lf 6272586614173472079880) (lf 48933166948361) (lf 48933166948361)) (node (lf 57731273498665) (lf 7305739397988488773654) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 3288473609) (lf 954868679756480523) (lf 3288473609) (lf 3288473609)) (node (lf 132504104607919) (lf 9150611981338590085174) (lf 132504104607919) (lf 132504104607919)) (node (lf 16040714439) (lf 8191210127429340741640) (lf 16040714439) (lf 16040714439)) (node (lf 974947) (lf 891820483057057824) (lf 974947) (lf 974947))) (node (node (lf 1269787) (lf 1117024657037197323) (lf 1269787) (lf 1269787)) (node (lf 66524816023607) (lf 8855473088855513284672) (lf 66524816023607) (lf 66524816023607)) (node (lf 135804250415303) (lf 6272631652368769122316) (lf 135804250415303) (lf 135804250415303)) (node (lf 3260685) (lf 7010555475006696325162) (lf 3260685) (lf 3260685))) (node (node (lf 11476967587) (lf 837769590141796392) (lf 11476967587) (lf 11476967587)) (node (lf 6644359235) (lf 9150612001129799385178) (lf 6644359235) (lf 6644359235)) (node (lf 12913288357382577569822) (lf 6789149498030877360148) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3547567)))) (node (node (node (node (lf 548875) (lf 3375445) (lf 548875) (lf 548875)) (node (lf 30239724216359) (lf 981890277923356712) (lf 30239724216359) (lf 30239724216359)) (node (lf 125907840311491) (lf 6051162634893771505672) (lf 125907840311491) (lf 125907840311491)) (node (lf 15369789635) (lf 7969885233938512265236) (lf 15369789635) (lf 15369789635))) (node (node (lf 1400971) (lf 102263909990440) (lf 1400971) (lf 1400971)) (node (lf 95119232770189) (lf 9150548925446248644652) (lf 95119232770189) (lf 95119232770189)) (node (lf 12175256455500821782538) (lf 6272631650169745866760) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 16040960227) (lf 855768595756744730) (lf 16040960227) (lf 16040960227))) (node (node (lf 7748434236364146507923) (lf 1080973870792310856) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282388627) (lf 9150539925943575281722) (lf 12282388627) (lf 12282388627)) (node (lf 5839167571) (lf 5682263784414951669772) (lf 5839167571) (lf 5839167571)) (node (lf 7986798679) (lf 765702103586127908) (lf 7986798679) (lf 7986798679))) (node (node (lf 18143888236565) (lf 9150404801462079504412) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015911276715) (lf 1035937873914544200) (lf 105015911276715) (lf 105015911276715)) (node (lf 5973401673) (lf 828739304229896204) (lf 5973401673) (lf 5973401673)) (node (lf 3440925) (lf 7305766438277950718008) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1597579) (lf 3375461) (lf 1597579) (lf 1597579)) (node (lf 26940786663461) (lf 981896874993221672) (lf 26940786663461) (lf 26940786663461)) (node (lf 1630279) (lf 6493920521460625080328) (lf 1630279) (lf 1630279)) (node (lf 129757741859012) (lf 828744798566613014) (lf 129757741859012) (lf 129757741859012))) (node (node (lf 7527046286980976582794) (lf 136348770959400) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3154468903) (lf 8855274924974350483510) (lf 3154468903) (lf 3154468903)) (node (lf 13758980293) (lf 7969741112153366380552) (lf 13758980293) (lf 13758980293)) (node (lf 1941677) (lf 765696606027989018) (lf 1941677) (lf 1941677))) (node (node (lf 118209782145171) (lf 1117010364392734806) (lf 118209782145171) (lf 118209782145171)) (node (lf 93696104730989123407855654) (lf 8043681241621995257920) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1531272257522515988) (lf 6051207673089068548108) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 16711876792) (lf 8191120071929467584550) (lf 16711876792) (lf 16711876792))) (node (node (lf 1302559) (lf 9150485866255372320796) (lf 1302559) (lf 1302559)) (node (lf 96111964126363120197550110) (lf 1080976069211586636) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1117012018962530504) (lf 7010438369321756573716) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3424553) (lf 972881980096708670) (lf 3424553) (lf 3424553)))) (node (node (node (lf 11074117765) (lf 3482023) (lf 11074117765) (lf 11074117765)) (node (lf 57728186064937) (lf 1080989262411497512) (lf 57728186064937) (lf 57728186064937)) (node (lf 8486430125394151096454) (lf 6789077433839769534472) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 135805726941351) (lf 7010510428015306260502) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1302663) (lf 1116992771199516683) (lf 1302663) (lf 1302663)) (node (lf 8781505959783715651750) (lf 918834387998048310) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 7449731147) (lf 792708308187611144) (lf 7449731147) (lf 7449731147)) (node (lf 132507192058031) (lf 855780690384781344) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 5973155863) (lf 125353386295396) (lf 5973155863) (lf 5973155863)) (node (lf 135802505322663) (lf 8486466149786613104704) (lf 135802505322663) (lf 135802505322663)) (node (lf 52232775721031) (lf 7453178237092054122508) (lf 52232775721031) (lf 52232775721031)) (node (lf 3350935) (lf 7305766428382346068006) (lf 3350935) (lf 3350935))) (node (node (lf 14966841503) (lf 1080949680932519964) (lf 14966841503) (lf 14966841503)) (node (lf 35738356228145) (lf 1117009264277127252) (lf 35738356228145) (lf 35738356228145)) (node (lf 14832853205) (lf 738671705165398036) (lf 14832853205) (lf 14832853205)) (lf 3359031))) (node (node (node (lf 2751602697) (lf 85771235426332) (lf 2751602697) (lf 2751602697)) (node (lf 12550791339) (lf 7379562415175108132908) (lf 12550791339) (lf 12550791339)) (node (lf 99135754527523827993837576) (lf 7305604282303086018568) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 66527500755017) (lf 7969849206241004863510) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1187981) (lf 1026926274868150283) (lf 1187981) (lf 1187981)) (node (lf 132504104607889) (lf 1035927978309894198) (lf 132504104607889) (lf 132504104607889)) (node (lf 16174932173) (lf 7969876220142187741192) (lf 16174932173) (lf 16174932173)) (node (lf 679987) (lf 108858631045152) (lf 679987) (lf 679987))) (node (node (lf 85231410240267290920763402) (lf 131950724497520) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4362543145) (lf 1080969472141819968) (lf 4362543145) (lf 4362543145)) (node (lf 122609976631447) (lf 738667311682322444) (lf 122609976631447) (lf 122609976631447)) (node (lf 3260687) (lf 828755796904312874) (lf 3260687) (lf 3260687))) (node (node (lf 12013854883) (lf 954863182198259752) (lf 12013854883) (lf 12013854883)) (node (lf 15235326147) (lf 1080983765792981082) (lf 15235326147) (lf 15235326147)) (node (lf 14967070927) (lf 7969786154746709934100) (lf 14967070927) (lf 14967070927)) (lf 3227975)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490133) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120682653817520134) (lf 1116998268757737512) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 117111478853765) (lf 7231754255613330292744) (lf 117111478853765) (lf 117111478853765)) (node (lf 15504007331) (lf 909808495569223700) (lf 15504007331) (lf 15504007331))) (node (node (lf 42333143965709) (lf 109960491499560) (lf 42333143965709) (lf 42333143965709)) (node (lf 130304007577741) (lf 9150611975841031946284) (lf 130304007577741) (lf 130304007577741)) (node (lf 120410282221763) (lf 7305649318299359805448) (lf 120410282221763) (lf 120410282221763)) (node (lf 16040878283) (lf 84669374922778) (lf 16040878283) (lf 16040878283))) (node (node (lf 10537312403) (lf 109959619084299) (lf 10537312403) (lf 10537312403)) (node (lf 12416606357) (lf 981886981804605498) (lf 12416606357) (lf 12416606357)) (node (lf 14698586323) (lf 6272559594774731063308) (lf 14698586323) (lf 14698586323)) (node (lf 16712130775) (lf 792723701350400036) (lf 16712130775) (lf 16712130775))) (node (node (lf 1279039888305635348) (lf 837755301054070812) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 104466155454618) (lf 9150539935839179931724) (lf 104466155454618) (lf 104466155454618)) (node (lf 8120901717) (lf 7305793435686459179020) (lf 8120901717) (lf 8120901717)) (node (lf 3178785) (lf 7969876246530466807864) (lf 3178785) (lf 3178785)))) (node (node (node (lf 7158066364012550996100) (lf 3506533) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31339370061863) (lf 112158642372648) (lf 31339370061863) (lf 31339370061863)) (node (lf 98530627489893313900199942) (lf 7305577260705321746440) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 129757741613220) (lf 972859988789952534) (lf 129757741613220) (lf 129757741613220))) (node (node (lf 385055) (lf 864785690750451723) (lf 385055) (lf 385055)) (node (lf 7449468967) (lf 7822284278442500816950) (lf 7449468967) (lf 7449468967)) (node (lf 112713566560397) (lf 6494019600652427411464) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906676941) (lf 882790196339834906) (lf 15906676941) (lf 15906676941))) (node (node (lf 963870385950048390) (lf 1035947767908483083) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 101717107957927) (lf 9150485886046581620800) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311307530389) (lf 6789077436038792790028) (lf 119311307530389) (lf 119311307530389)) (node (lf 8523604031) (lf 7305703377987562766374) (lf 8523604031) (lf 8523604031))) (node (node (lf 6375612447) (lf 7896161312436369653788) (lf 6375612447) (lf 6375612447)) (node (lf 106115691405471) (lf 9150548947436481200212) (lf 106115691405471) (lf 106115691405471)) (node (lf 1558297154224275482) (lf 8191029990041315360788) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3244331) (lf 891820485338775620) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13221798021) (lf 3252619) (lf 13221798021) (lf 13221798021)) (node (lf 89464347826474012186542088) (lf 1117019159478976552) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1646665) (lf 7453160220494521352200) (lf 1646665) (lf 1646665)) (node (lf 1108016365720846502) (lf 6494019608349008805910) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1695903) (lf 981886982677020730) (lf 1695903) (lf 1695903)) (node (lf 62125695672361) (lf 954863185017077814) (lf 62125695672361) (lf 62125695672361)) (node (lf 1695947) (lf 7453313342881852227592) (lf 1695947) (lf 1695947)) (node (lf 1974385) (lf 882806686598234144) (lf 1974385) (lf 1974385))) (node (node (lf 3825377289) (lf 1080990361923141643) (lf 3825377289) (lf 3825377289)) (node (lf 9076653869361651925158) (lf 8412697187890150195264) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232641372183) (lf 747674506507845644) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211529) (lf 855775195645329446) (lf 3211529) (lf 3211529))) (node (node (lf 10625612834976808796176) (lf 900814488306286632) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 12953567416) (lf 9150611998930776129622) (lf 12953567416) (lf 12953567416)) (node (lf 1810637) (lf 828743699054985236) (lf 1810637) (lf 1810637)) (lf 3391803))) (node (node (node (lf 79174032212100) (lf 864776894657298443) (lf 79174032212100) (lf 79174032212100)) (node (lf 26941055131685) (lf 8855301941074556616748) (lf 26941055131685) (lf 26941055131685)) (node (lf 110514274869385) (lf 738665108095631368) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129454227529) (lf 8191237156723686408214) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1204243) (lf 1080969471201902603) (lf 1204243) (lf 1204243)) (node (lf 8855301943827497320592) (lf 7379562422871689527354) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1679561) (lf 7969885227341442498568) (lf 1679561) (lf 1679561)) (node (lf 2023603) (lf 6272640672762163413028) (lf 2023603) (lf 2023603))) (node (node (lf 87421711769747) (lf 136348771008632) (lf 87421711769747) (lf 87421711769747)) (node (lf 12953526455) (lf 7896161336625625464904) (lf 12953526455) (lf 12953526455)) (node (lf 135804653068439) (lf 747674510937079820) (lf 135804653068439) (lf 135804653068439)) (node (lf 3211543) (lf 972870984980430890) (lf 3211543) (lf 3211543))) (node (node (lf 8338730055520019054755) (lf 1035927976698888232) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161633475) (lf 1035953267077333092) (lf 14161633475) (lf 14161633475)) (node (lf 122610245099727) (lf 7969822183543728963604) (lf 122610245099727) (lf 122610245099727)) (lf 3457353)))) (node (node (node (node (lf 1335429) (lf 3440987) (lf 1335429) (lf 1335429)) (node (lf 127005338427555) (lf 963880277192015912) (lf 127005338427555) (lf 127005338427555)) (node (lf 125907840311429) (lf 8190984947447971807240) (lf 125907840311429) (lf 125907840311429)) (node (lf 57731139018789) (lf 6125012669280108625942) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 81000834017446539126980612) (lf 125353386082344) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1062946280693907596) (lf 1080958477025542188) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14698504387) (lf 738665112659066888) (lf 14698504387) (lf 14698504387)) (node (lf 130857723248842) (lf 738675008263716890) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 117108525670533) (lf 112159515197516) (lf 117108525670533) (lf 117108525670533)) (node (lf 12349489300) (lf 9150620990736868098106) (lf 12349489300) (lf 12349489300)) (node (lf 14430134467) (lf 7231790286609372577804) (lf 14430134467) (lf 14430134467)) (node (lf 16577650871) (lf 7969849213937586257956) (lf 16577650871) (lf 16577650871))) (node (node (lf 86322065875085) (lf 864776898818342940) (lf 86322065875085) (lf 86322065875085)) (node (lf 1564735) (lf 9150566957436944203852) (lf 1564735) (lf 1564735)) (node (lf 136903762043093) (lf 7969903243938975268876) (lf 136903762043093) (lf 136903762043093)) (node (lf 3195173) (lf 8781541992974418231352) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630585349) (lf 3342697) (lf 4630585349) (lf 4630585349)) (node (lf 57728185999399) (lf 116556688949288) (lf 57728185999399) (lf 57728185999399)) (node (lf 98531217821735768159698950) (lf 666607518621007880) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 57731273252903) (lf 6493992586751244533782) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1187979) (lf 94566456066059) (lf 1187979) (lf 1187979)) (node (lf 12819243183) (lf 8486367065097252634678) (lf 12819243183) (lf 12819243183)) (node (lf 14832738445) (lf 7969759126551875895304) (lf 14832738445) (lf 14832738445)) (node (lf 69826572574823) (lf 792723697592205344) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1543675913) (lf 119856096591962) (lf 1543675913) (lf 1543675913)) (node (lf 135802505339063) (lf 7896161332227578953792) (lf 135802505339063) (lf 135802505339063)) (node (lf 119311307415701) (lf 675616916899020812) (lf 119311307415701) (lf 119311307415701)) (node (lf 1040449) (lf 7010591501604692099110) (lf 1040449) (lf 1040449))) (node (node (lf 4228112407) (lf 9150548916650155622428) (lf 4228112407) (lf 4228112407)) (node (lf 105015911309471) (lf 981901275455766612) (lf 105015911309471) (lf 105015911309471)) (node (lf 122610245001371) (lf 6272586620770541846548) (lf 122610245001371) (lf 122610245001371)) (node (lf 3440941) (lf 8781623064364780814404) (lf 3440941) (lf 3440941)))) (node (node (node (lf 319495) (lf 3449251) (lf 319495) (lf 319495)) (node (lf 90067113590792198824411146) (lf 136347898544168) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 57730333745223) (lf 8781325793804024987656) (lf 57730333745223) (lf 57730333745223)) (node (lf 9076870067985174806694) (lf 7969786155846221561878) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1140957193) (lf 102263910547514) (lf 1140957193) (lf 1140957193)) (node (lf 91882494582086001678942224) (lf 9150566945342316298294) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 13893198023) (lf 7231979435594699227144) (lf 13893198023) (lf 13893198023)) (node (lf 132507192107185) (lf 882809985133166624) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 5972959241) (lf 1117019160754192486) (lf 5972959241) (lf 5972959241)) (node (lf 9076653868811560468630) (lf 8486529200181396406336) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311441748167) (lf 882782497342226444) (lf 119311441748167) (lf 119311441748167)) (node (lf 3326217) (lf 7969885243834116915238) (lf 3326217) (lf 3326217))) (node (node (lf 2886000675) (lf 1026915279751708712) (lf 2886000675) (lf 2886000675)) (node (lf 1597507) (lf 9150666042126304673878) (lf 1597507) (lf 1597507)) (node (lf 14832738461) (lf 972858889278324756) (lf 14832738461) (lf 14832738461)) (lf 3244351))) (node (node (node (lf 109960827576454) (lf 1035913683047514123) (lf 109960827576454) (lf 109960827576454)) (node (lf 1351106279510458404) (lf 9150485875051465343020) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14564270277) (lf 828737101985218568) (lf 14564270277) (lf 14564270277)) (node (lf 57731139051561) (lf 8781541974282720559126) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 10403094675) (lf 105561572507659) (lf 10403094675) (lf 10403094675)) (node (lf 3959873587) (lf 8412580091001303466042) (lf 3959873587) (lf 3959873587)) (node (lf 1679505) (lf 7969903241739952013320) (lf 1679505) (lf 1679505)) (node (lf 135255098540210) (lf 7305658340891777351716) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 120409073885339) (lf 963856087935942684) (lf 120409073885339) (lf 120409073885339)) (node (lf 136352328261814) (lf 963880279876485192) (lf 136352328261814) (lf 136352328261814)) (node (lf 9076798002144061571222) (lf 7969759128750899150860) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3326231) (lf 7969849220534656024624) (lf 3326231) (lf 3326231))) (node (node (lf 10773096719422698307588) (lf 864793387331960872) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 46734412161093) (lf 9150666050922397696102) (lf 46734412161093) (lf 46734412161093)) (node (lf 1827037) (lf 7969849205141493235732) (lf 1827037) (lf 1827037)) (lf 3260747))))) (node (node (node (node (node (lf 548869) (lf 3457357) (lf 548869) (lf 548869)) (node (lf 15369347237) (lf 918839882200645672) (lf 15369347237) (lf 15369347237)) (node (lf 117111478853827) (lf 5534653800828964536328) (lf 117111478853827) (lf 117111478853827)) (node (lf 6913040483) (lf 7969876226739257507860) (lf 6913040483) (lf 6913040483))) (node (node (lf 614411) (lf 85771236130844) (lf 614411) (lf 614411)) (node (lf 97318390292645) (lf 9150539918246993887276) (lf 97318390292645) (lf 97318390292645)) (node (lf 1663051) (lf 74773770272776) (lf 1663051) (lf 1663051)) (node (lf 108807456308923179341512744) (lf 765696601867157530) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 14161207443) (lf 1035937874518523976) (lf 14161207443) (lf 14161207443)) (node (lf 1466515) (lf 900822188511789114) (lf 1466515) (lf 1466515)) (node (lf 1974417) (lf 999873891047030792) (lf 1974417) (lf 1974417)) (node (lf 8121147447) (lf 6494019616045590200356) (lf 8121147447) (lf 8121147447))) (node (node (lf 8043618171440365453450) (lf 6863008536317934354460) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1414164371814629402) (lf 9150611991234194735176) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 48934106603593) (lf 792710507210866700) (lf 48934106603593) (lf 48934106603593)) (node (lf 3293467) (lf 882802290967740464) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1597575) (lf 3318163) (lf 1597575) (lf 1597575)) (node (lf 1035927981061849222) (lf 109959619084328) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8412670170696942895236) (lf 6051198663690790535176) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1603338648727093284) (lf 738672804677025814) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 6346382602072256233604) (lf 131948911853579) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3288719399) (lf 7896044233139708969014) (lf 3288719399) (lf 3288719399)) (node (lf 182524098199564) (lf 7010510420318724866056) (lf 182524098199564) (lf 182524098199564)) (node (lf 1974509) (lf 7453232287984164061210) (lf 1974509) (lf 1974509))) (node (node (lf 5838921751) (lf 116556688949259) (lf 5838921751) (lf 5838921751)) (node (lf 34638441930791) (lf 7527172407557188288576) (lf 34638441930791) (lf 34638441930791)) (node (lf 1744981) (lf 666609717644263436) (lf 1744981) (lf 1744981)) (node (lf 16712122584) (lf 6789167522324991524902) (lf 16712122584) (lf 16712122584))) (node (node (lf 120956816408716) (lf 8412616103305648078876) (lf 120956816408716) (lf 120956816408716)) (node (lf 34638576148527) (lf 9150621000632472748108) (lf 34638576148527) (lf 34638576148527)) (node (lf 16711885013) (lf 6124994653782087483412) (lf 16711885013) (lf 16711885013)) (node (lf 3309863) (lf 7969876249829001691198) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11074084997) (lf 3309935) (lf 11074084997) (lf 11074084997)) (node (lf 57728185999397) (lf 1117012562409111592) (lf 57728185999397) (lf 57728185999397)) (node (lf 127008023044291) (lf 6124994647185017716744) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407143526567) (lf 6272640665065582018582) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1302667) (lf 1026920779927552054) (lf 1302667) (lf 1302667)) (node (lf 12819226791) (lf 900819989488533558) (lf 12819226791) (lf 12819226791)) (node (lf 1695823) (lf 7305703361494888349704) (lf 1695823) (lf 1695823)) (node (lf 16175194343) (lf 828753594659684384) (lf 16175194343) (lf 16175194343))) (node (node (lf 5972959255) (lf 1117018060974129252) (lf 5972959255) (lf 5972959255)) (node (lf 105015642841239) (lf 9150539929242110165056) (lf 105015642841239) (lf 105015642841239)) (node (lf 990909030104334484) (lf 7010456379322219577356) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3195139) (lf 8191183122324250886182) (lf 3195139) (lf 3195139))) (node (node (lf 14966579355) (lf 9150611967044938924060) (lf 14966579355) (lf 14966579355)) (node (lf 864796144030826654) (lf 1035944470984310868) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 990912328639266970) (lf 7969687075554907602964) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3211569) (lf 972888577166475338) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1630343) (lf 3416479) (lf 1630343) (lf 1630343)) (node (lf 11611234467) (lf 7084387488397454164012) (lf 11611234467) (lf 11611234467)) (node (lf 57729259970569) (lf 6493947543058389352456) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642343) (lf 7969822184643240591382) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 3288604689) (lf 963875879145439243) (lf 3288604689) (lf 3288604689)) (node (lf 106114751766673) (lf 1026920779055136822) (lf 106114751766673) (lf 106114751766673)) (node (lf 16040845519) (lf 855758702970912776) (lf 16040845519) (lf 16040845519)) (node (lf 974931) (lf 972885277557686304) (lf 974931) (lf 974931))) (node (node (lf 32437673631771) (lf 1117024658312331376) (lf 32437673631771) (lf 32437673631771)) (node (lf 3825655849) (lf 9150620994035402981440) (lf 3825655849) (lf 3825655849)) (node (lf 119311441649815) (lf 6789140486433576091660) (lf 119311441649815) (lf 119311441649815)) (node (lf 3162383) (lf 7969786166841337839658) (lf 3162383) (lf 3162383))) (node (node (lf 12013838499) (lf 864791188308672552) (lf 12013838499) (lf 12013838499)) (node (lf 13356277955) (lf 1026940570264436826) (lf 13356277955) (lf 13356277955)) (node (lf 12913288357382309134366) (lf 7010510426915794632724) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 3178821)))) (node (node (node (node (lf 286739) (lf 3391829) (lf 286739) (lf 286739)) (node (lf 56628540153895) (lf 1026926274868150312) (lf 56628540153895) (lf 56628540153895)) (node (lf 125908377182403) (lf 6124949611188743929864) (lf 125908377182403) (lf 125908377182403)) (node (lf 15369789603) (lf 8191246162823429537812) (lf 15369789603) (lf 15369789603))) (node (node (lf 1663115) (lf 105557411561483) (lf 1663115) (lf 1663115)) (node (lf 130303739125925) (lf 9150566939844758159404) (lf 130303739125925) (lf 130303739125925)) (node (lf 12175256455500754599946) (lf 6493992579054663139336) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040960203) (lf 882790193923620890) (lf 16040960203) (lf 16040960203))) (node (node (lf 1220629) (lf 1117002667811340360) (lf 1220629) (lf 1220629)) (node (lf 12550824099) (lf 954865384040333370) (lf 12550824099) (lf 12550824099)) (node (lf 6107603027) (lf 666609712812425228) (lf 6107603027) (lf 6107603027)) (node (lf 7986798647) (lf 7010555471708161441828) (lf 7986798647) (lf 7986798647))) (node (node (lf 18143888236557) (lf 819740902544556060) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015911211163) (lf 9150666034429723279432) (lf 105015911211163) (lf 105015911211163)) (node (lf 8120901719) (lf 7231979437793722482700) (lf 8120901719) (lf 8120901719)) (node (lf 3473693) (lf 7969849224932702535736) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1335443) (lf 3391845) (lf 1335443) (lf 1335443)) (node (lf 31338833174565) (lf 1026932871938015272) (lf 31338833174565) (lf 31338833174565)) (node (lf 47834058006599) (lf 6789068426640514777096) (lf 47834058006599) (lf 47834058006599)) (node (lf 129757741858980) (lf 855766396733489174) (lf 129757741858980) (lf 129757741858980))) (node (node (lf 7527046286980775231620) (lf 9060728872) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 4228243499) (lf 9150422830154240180278) (lf 4228243499) (lf 4228243499)) (node (lf 15906480331) (lf 8191102041038283653128) (lf 15906480331) (lf 15906480331)) (node (lf 16175177957) (lf 828747000811290650) (lf 16175177957) (lf 16175177957))) (node (node (lf 118209782210711) (lf 1117010364661170262) (lf 118209782210711) (lf 118209782210711)) (node (lf 93696104730989123407855638) (lf 8412616123096857378880) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1531270608053633044) (lf 6124994649384040972300) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1941725) (lf 765703203097755686) (lf 1941725) (lf 1941725))) (node (node (lf 2214846491) (lf 900805695837372444) (lf 2214846491) (lf 2214846491)) (node (lf 96114251522628260181950494) (lf 1117004866230616140) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1794139) (lf 7305586274501646270484) (lf 1794139) (lf 1794139)) (node (lf 3522857) (lf 8781623061066245931070) (lf 3522857) (lf 3522857)))) (node (node (node (lf 13221601413) (lf 3359091) (lf 13221601413) (lf 13221601413)) (node (lf 57727649128457) (lf 1117018059967332392) (lf 57727649128457) (lf 57727649128457)) (node (lf 8486466154191170060422) (lf 7010438362724686807048) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131407143297191) (lf 7305658333195195957270) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1433735) (lf 1116992772475125814) (lf 1433735) (lf 1433735)) (node (lf 1450033) (lf 7896161326730020814902) (lf 1450033) (lf 1450033)) (node (lf 6375989319) (lf 7010591485112017682440) (lf 6375989319) (lf 6375989319)) (node (lf 16040911055) (lf 972874282441244704) (lf 16040911055) (lf 16040911055))) (node (node (lf 2214764553) (lf 125352782102539) (lf 2214764553) (lf 2214764553)) (node (lf 135802505322647) (lf 8855401031261475225664) (lf 135802505322647) (lf 135802505322647)) (node (lf 48934106488855) (lf 7969687071156861091852) (lf 48934106488855) (lf 48934106488855)) (node (lf 3482023) (lf 7453340380972290916390) (lf 3482023) (lf 3482023))) (node (node (lf 999903581552459926) (lf 1116978477951549468) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 35738356162593) (lf 8855419057754612645974) (lf 35738356162593) (lf 35738356162593)) (node (lf 14832853197) (lf 747678904554356756) (lf 14832853197) (lf 14832853197)) (lf 3408183))) (node (node (node (lf 4899086345) (lf 774704906874748956) (lf 4899086345) (lf 4899086345)) (node (lf 12550758563) (lf 7822284272944942678060) (lf 12550758563) (lf 12550758563)) (node (lf 12101532535098123517960) (lf 7453178234893030866952) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 66527500754985) (lf 8191210135125922136086) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 11879456905) (lf 1026926277485690944) (lf 11879456905) (lf 11879456905)) (node (lf 864788446912544912) (lf 9150666024534118629430) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1695945) (lf 8191237149027105013768) (lf 1695945) (lf 1695945)) (node (lf 1666396739890462770) (lf 111057654333472) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 85232590831888008332066826) (lf 136347898544135) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 66524816023593) (lf 1116998269160849472) (lf 66524816023593) (lf 66524816023593)) (node (lf 118211661586583) (lf 6494001588452941152268) (lf 118211661586583) (lf 118211661586583)) (node (lf 3293455) (lf 7231979454286396899370) (lf 3293455) (lf 3293455))) (node (node (lf 15235080355) (lf 963870381587218472) (lf 15235080355) (lf 15235080355)) (node (lf 13624729795) (lf 1117012562812010586) (lf 13624729795) (lf 13624729795)) (node (lf 14967070879) (lf 8191147083631627206676) (lf 14967070879) (lf 14967070879)) (lf 3260743)))) (node (node (node (node (lf 1106053) (lf 3539285) (lf 1106053) (lf 1106053)) (node (lf 88859811120685952419553286) (lf 105561572507688) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 125907571875973) (lf 7305541231908302716936) (lf 125907571875973) (lf 125907571875973)) (node (lf 1859779) (lf 972858890352525332) (lf 1859779) (lf 1859779))) (node (node (lf 42334217805837) (lf 112159246352424) (lf 42334217805837) (lf 42334217805837)) (node (lf 130303739076749) (lf 1026915281496997932) (lf 130303739076749) (lf 130303739076749)) (node (lf 13758980291) (lf 7453223270889304653832) (lf 13758980291) (lf 13758980291)) (node (lf 16040878251) (lf 6125057707475405668378) (lf 16040878251) (lf 16040878251))) (node (node (lf 117108525670547) (lf 1035940071326973963) (lf 117108525670547) (lf 117108525670547)) (node (lf 12013838485) (lf 8855464078357723643962) (lf 12013838485) (lf 12013838485)) (node (lf 14295916739) (lf 6493920523659648335884) (lf 14295916739) (lf 14295916739)) (node (lf 16712130743) (lf 7010591500505180471332) (lf 16712130743) (lf 16712130743))) (node (node (lf 1279039888305635340) (lf 7379562406379015110684) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 104466155389082) (lf 954875279644983372) (lf 104466155389082) (lf 104466155389082)) (node (lf 8120901705) (lf 882782499758440460) (lf 8120901705) (lf 8120901705)) (node (lf 3211553) (lf 882806689014251576) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1089541) (lf 3539301) (lf 1089541) (lf 1089541)) (node (lf 26940786663433) (lf 1026937269984591912) (lf 26940786663433) (lf 26940786663433)) (node (lf 98531217785703672605851654) (lf 7453151213295266594824) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892455) (lf 82470351667222) (lf 1892455) (lf 1892455))) (node (node (lf 647199) (lf 1035922479140667403) (lf 647199) (lf 647199)) (node (lf 7449600047) (lf 7896071254737473241142) (lf 7449600047) (lf 7449600047)) (node (lf 14832738501) (lf 7010528434717234380808) (lf 14832738501) (lf 14832738501)) (node (lf 15906676909) (lf 972862188887408666) (lf 15906676909) (lf 15906676909))) (node (node (lf 963870386419851398) (lf 1117012562409111563) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 101717107957911) (lf 900825487046672448) (lf 101717107957911) (lf 101717107957911)) (node (lf 117112149942421) (lf 7231799293808627335180) (lf 117112149942421) (lf 117112149942421)) (node (lf 69826438225983) (lf 7969786164642314584102) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 2080595991) (lf 9150539909450900865052) (lf 2080595991) (lf 2080595991)) (node (lf 106115691372719) (lf 963886876946251860) (lf 106115691372719) (lf 106115691372719)) (node (lf 1558295504352788506) (lf 675621314945531924) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3260715) (lf 909834883848290372) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1105927) (lf 3375481) (lf 1105927) (lf 1105927)) (node (lf 89464347826477860678565896) (lf 126452293746728) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 48933166964805) (lf 7969669054559328321544) (lf 48933166964805) (lf 48933166964805)) (node (lf 1071983720075411622) (lf 7969759134248457289750) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1695919) (lf 1026922978950807610) (lf 1695919) (lf 1695919)) (node (lf 62126769446957) (lf 8486466144289054965814) (lf 62126769446957) (lf 62126769446957)) (node (lf 1695943) (lf 7969822176946659196936) (lf 1695943) (lf 1695943)) (node (lf 62129856913457) (lf 891813885987192864) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 5972860937) (lf 1080990363735162982) (lf 5972860937) (lf 5972860937)) (node (lf 9076653869361651925142) (lf 8855419045659984740416) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511432038939215151174) (lf 765688905285763084) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3227913) (lf 7969876236634862157862) (lf 3227913) (lf 3227913))) (node (node (lf 1335331) (lf 918828887084204072) (lf 1335331) (lf 1335331)) (node (lf 12953567408) (lf 1026938371241181270) (lf 12953567408) (lf 12953567408)) (node (lf 1810589) (lf 855765297221861396) (lf 1810589) (lf 1810589)) (lf 3440955))) (node (node (node (lf 900799099506311300) (lf 900805696441352220) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 26941055131661) (lf 9150449846254446313516) (lf 26941055131661) (lf 26941055131661)) (node (lf 14564270279) (lf 747672307484590088) (lf 14564270279) (lf 14564270279)) (node (lf 62129454227497) (lf 882787997316579350) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1812111379) (lf 1116998268757737483) (lf 1812111379) (lf 1812111379)) (node (lf 1080969475564880016) (lf 7527136375461634375738) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 16174915785) (lf 8191246156226359771144) (lf 16174915785) (lf 16174915785)) (node (lf 1859795) (lf 6494001601647080685604) (lf 1859795) (lf 1859795))) (node (node (lf 102815008792731) (lf 819740897712603164) (lf 102815008792731) (lf 102815008792731)) (node (lf 16711622839) (lf 9150539933640156676168) (lf 16711622839) (lf 16711622839)) (node (lf 135804116066455) (lf 6494019602851450667020) (lf 135804116066455) (lf 135804116066455)) (node (lf 3227927) (lf 7010591507102250238000) (lf 3227927) (lf 3227927))) (node (node (lf 1351717) (lf 1080963973643681832) (lf 1351717) (lf 1351717)) (node (lf 15235375299) (lf 9150666049822886068324) (lf 15235375299) (lf 15235375299)) (node (lf 122610245099679) (lf 828743702276407316) (lf 122610245099679) (lf 122610245099679)) (lf 3490121)))) (node (node (node (node (lf 1597573) (lf 3473755) (lf 1597573) (lf 1597573)) (node (lf 127005875298467) (lf 1026930672914726952) (lf 127005875298467) (lf 127005875298467)) (node (lf 125908377182341) (lf 630578721601978376) (lf 125908377182341) (lf 125908377182341)) (node (lf 1603338648727339076) (lf 7010456384819777716246) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 95118293082253) (lf 125353654517800) (lf 95118293082253) (lf 95118293082253)) (node (lf 1062944631225090188) (lf 1116987274044571692) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8043708269824413548682) (lf 8781388844198808289288) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 130857723248810) (lf 6272640667264605274138) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 14295474325) (lf 1035944471588290644) (lf 14295474325) (lf 14295474325)) (node (lf 101167016476820) (lf 1035930177333149754) (lf 101167016476820) (lf 101167016476820)) (node (lf 14430134419) (lf 7305577262904345001996) (lf 14430134419) (lf 14430134419)) (node (lf 1117028512710705334) (lf 855774096133701668) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 121506572230797) (lf 7527172387765978988572) (lf 121506572230797) (lf 121506572230797)) (node (lf 35738356244535) (lf 981896877409255500) (lf 35738356244535) (lf 35738356244535)) (node (lf 14564384969) (lf 972854492306014220) (lf 14564384969) (lf 14564384969)) (node (lf 3162407) (lf 8191327247407931654200) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1409392645) (lf 3162479) (lf 1409392645) (lf 1409392645)) (node (lf 57727112241161) (lf 1026938369496236072) (lf 57727112241161) (lf 57727112241161)) (node (lf 118210990497987) (lf 8781316786604770230280) (lf 118210990497987) (lf 118210990497987)) (node (lf 61029808136231) (lf 7010501420816051503126) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1187975) (lf 94567329153068) (lf 1187975) (lf 1187975)) (node (lf 16040468655) (lf 8855301946572114755638) (lf 16040468655) (lf 16040468655)) (node (lf 15906480269) (lf 8191120055436793167880) (lf 15906480269) (lf 15906480269)) (node (lf 13503521126143398363182) (lf 855774093314916384) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 3825393685) (lf 1035953265466703883) (lf 3825393685) (lf 3825393685)) (node (lf 101717107859607) (lf 8043735284817523802176) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510330671253) (lf 6051225687487578062860) (lf 121510330671253) (lf 121510330671253)) (node (lf 991345) (lf 7231952430489609371686) (lf 991345) (lf 991345))) (node (node (lf 6375596055) (lf 8855419025868775440412) (lf 6375596055) (lf 6375596055)) (node (lf 7084410014100092207262) (lf 8855464092651374805076) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 120410684874907) (lf 6789095454835348815892) (lf 120410684874907) (lf 120410684874907)) (node (lf 3457325) (lf 999906876395864132) (lf 3457325) (lf 3457325)))) (node (node (node (lf 581639) (lf 3473785) (lf 581639) (lf 581639)) (node (lf 10994466657705893576714) (lf 6863008545114027376684) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 48933166964745) (lf 693629111553441800) (lf 48933166964745) (lf 48933166964745)) (node (lf 62129454243941) (lf 792716004769005590) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 2214731789) (lf 900825487650652224) (lf 2214731789) (lf 2214731789)) (node (lf 91882494649641645491159056) (lf 981884782781349942) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 14966972619) (lf 7305766411889671651336) (lf 14966972619) (lf 14966972619)) (node (lf 16175194289) (lf 972881979022753824) (lf 16175194289) (lf 16175194289))) (node (node (lf 5973155873) (lf 126452293746699) (lf 5973155873) (lf 5973155873)) (node (lf 1515577) (lf 8855464081656258527296) (lf 1515577) (lf 1515577)) (node (lf 119311441748119) (lf 891789696731185164) (lf 119311441748119) (lf 119311441748119)) (node (lf 3178765) (lf 972868785957175334) (lf 3178765) (lf 3178765))) (node (node (lf 3422871587) (lf 1035922479140667432) (lf 3422871587) (lf 3422871587)) (node (lf 4765294659) (lf 1080981566769725526) (lf 4765294659) (lf 4765294659)) (node (lf 1826911) (lf 81370840039444) (lf 1826911) (lf 1826911)) (lf 3277119))) (node (node (node (lf 1138699) (lf 1080949681536499740) (lf 1138699) (lf 1138699)) (node (lf 11068262641749675245580) (lf 900814491930394668) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 13490495625) (lf 855758700152094728) (lf 13490495625) (lf 13490495625)) (node (lf 66528037642313) (lf 7969903249436533407766) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 12013707411) (lf 954873081225707592) (lf 12013707411) (lf 12013707411)) (node (lf 3691405331) (lf 8486367067296275890234) (lf 3691405331) (lf 3691405331)) (node (lf 16174915729) (lf 8191264170624869285896) (lf 16174915729) (lf 16174915729)) (node (lf 2023543) (lf 7969741127546529169444) (lf 2023543) (lf 2023543))) (node (node (lf 102815008776339) (lf 1116978477548240924) (lf 102815008776339) (lf 102815008776339)) (node (lf 1531963) (lf 9150566955237920948296) (lf 1531963) (lf 1531963)) (node (lf 9076770979996205891734) (lf 765688909446594572) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3522841) (lf 855780693203468336) (lf 3522841) (lf 3522841))) (node (node (lf 11611185315) (lf 981886979388424232) (lf 11611185315) (lf 11611185315)) (node (lf 55530505183301) (lf 1080990362862747750) (lf 55530505183301) (lf 55530505183301)) (node (lf 1827033) (lf 8191210134026410508308) (lf 1827033) (lf 1827033)) (lf 3293515))))) (node (node (node (node (node (lf 155659) (lf 3490125) (lf 155659) (lf 155659)) (node (lf 15369281669) (lf 954868679756480552) (lf 15369281669) (lf 15369281669)) (node (lf 125907571876035) (lf 5682227753418909384712) (lf 125907571876035) (lf 125907571876035)) (node (lf 15504023779) (lf 882786897804951572) (lf 15504023779) (lf 15504023779))) (node (node (lf 1155211) (lf 94567328481320) (lf 1155211) (lf 1155211)) (node (lf 97318390292621) (lf 954857687458938924) (lf 97318390292621) (lf 97318390292621)) (node (lf 50033081294923) (lf 1071931485487104008) (lf 50033081294923) (lf 50033081294923)) (node (lf 108807751488355205487591464) (lf 792718200034033690) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 12013756563) (lf 1035937872303685643) (lf 12013756563) (lf 12013756563)) (node (lf 12550856883) (lf 9150503897146556252218) (lf 12550856883) (lf 12550856883)) (node (lf 1080977173958426768) (lf 1071931485487693832) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 8523800663) (lf 7010528450110397169700) (lf 8523800663) (lf 8523800663))) (node (node (lf 8043618172539877081226) (lf 7084369465202851627036) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1414164371814563866) (lf 1026930674659786824) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 66526426882133) (lf 7010591487311040937996) (lf 66526426882133) (lf 66526426882133)) (node (lf 3375389) (lf 7969885249331675054128) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1204363) (lf 3342687) (lf 1204363) (lf 1204363)) (node (lf 1035927981531652230) (lf 954875276826345512) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8412670172895966150788) (lf 6124985639985762959368) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 125909316706469) (lf 747680004065984534) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 7526974222789667537028) (lf 131950724382760) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4228259887) (lf 8412553067204515938358) (lf 4228259887) (lf 4228259887)) (node (lf 1495237412451287052) (lf 7231871349203642138632) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1941733) (lf 8191102050933888303130) (lf 1941733) (lf 1941733))) (node (node (lf 84023517546408279781031942) (lf 981902375839809622) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 31339772698647) (lf 7822320312737077985344) (lf 31339772698647) (lf 31339772698647)) (node (lf 48933972254741) (lf 8781316788803793485836) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712122552) (lf 7010528451209908797478) (lf 16712122552) (lf 16712122552))) (node (node (lf 990878240020267148) (lf 8486403079600620503068) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 69823216705591) (lf 1035940072937799756) (lf 69823216705591) (lf 69823216705591)) (node (lf 136903762026697) (lf 6493929535256949604372) (lf 136903762026697) (lf 136903762026697)) (node (lf 3326247) (lf 882809987549134910) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221568645) (lf 3342703) (lf 13221568645) (lf 13221568645)) (node (lf 57727112224777) (lf 119855223881768) (lf 57727112224777) (lf 57727112224777)) (node (lf 127008023109831) (lf 6272568599774962565128) (lf 127008023109831) (lf 127008023109831)) (node (lf 127008828350631) (lf 6494001593950499291158) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1433739) (lf 1080963975187660854) (lf 1433739) (lf 1433739)) (node (lf 16040452263) (lf 8855355989767643299894) (lf 16040452263) (lf 16040452263)) (node (lf 5302214727) (lf 7969786148149640167432) (lf 5302214727) (lf 5302214727)) (node (lf 16175194319) (lf 855775192826560544) (lf 16175194319) (lf 16175194319))) (node (node (lf 3825393673) (lf 1117018059967332363) (lf 3825393673) (lf 3825393673)) (node (lf 100617327796375) (lf 954868682575216704) (lf 100617327796375) (lf 100617327796375)) (node (lf 990910679573102740) (lf 7231817308207136849932) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 3252619) (lf 828753597881057318) (lf 3252619) (lf 3252619))) (node (node (lf 12819095703) (lf 1026906485403975708) (lf 12819095703) (lf 12819095703)) (node (lf 860289795624386718) (lf 9150666041026793046100) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 999919527894007962) (lf 8191048004439824875540) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3244337) (lf 999917871512141912) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1122313) (lf 3383707) (lf 1122313) (lf 1122313)) (node (lf 12550774955) (lf 9150422824656682041388) (lf 12550774955) (lf 12550774955)) (node (lf 57730333745161) (lf 6789095448238279049224) (lf 57730333745161) (lf 57730333745161)) (node (lf 62129454243913) (lf 828744801788035094) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 9731940489) (lf 981890277923356683) (lf 9731940489) (lf 9731940489)) (node (lf 132504104607917) (lf 8855473083357955145782) (lf 132504104607917) (lf 132504104607917)) (node (lf 13893214409) (lf 7305793433487435923464) (lf 13893214409) (lf 13893214409)) (node (lf 811091) (lf 999906875724562464) (lf 811091) (lf 811091))) (node (node (lf 32437539397651) (lf 131950456062064) (lf 32437539397651) (lf 32437539397651)) (node (lf 66524279136297) (lf 1035933475868033088) (lf 66524279136297) (lf 66524279136297)) (node (lf 135804250415255) (lf 7010501415318493364236) (lf 135804250415255) (lf 135804250415255)) (node (lf 3211535) (lf 792726999885283370) (lf 3211535) (lf 3211535))) (node (node (lf 15235063971) (lf 900819985864507432) (lf 15235063971) (lf 15235063971)) (node (lf 13624713411) (lf 1035947769519194202) (lf 13624713411) (lf 13624713411)) (node (lf 105785658223678075989245982) (lf 747678908983590932) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3162439)))) (node (node (node (node (lf 548883) (lf 3424597) (lf 548883) (lf 548883)) (node (lf 88858040197222780681601030) (lf 1035933474257109032) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 125907840344261) (lf 6272523563778688778248) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892579) (lf 891794097059708948) (lf 1892579) (lf 1892579))) (node (node (lf 1155085) (lf 105562444922920) (lf 1155085) (lf 1155085)) (node (lf 97318390243469) (lf 981879285223211052) (lf 97318390243469) (lf 97318390243469)) (node (lf 120410416455883) (lf 6789140484234552836104) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040960171) (lf 891797393312579610) (lf 16040960171) (lf 16040960171))) (node (node (lf 5704491029) (lf 1117002668079775816) (lf 5704491029) (lf 5704491029)) (node (lf 12550824083) (lf 9150548933142830039098) (lf 12550824083) (lf 12550824083)) (node (lf 6107619411) (lf 6051198665889813790732) (lf 6107619411) (lf 6107619411)) (node (lf 7986667575) (lf 7305703376888051138596) (lf 7986667575) (lf 7986667575))) (node (node (lf 15944730714125) (lf 7084387479601361141788) (lf 15944730714125) (lf 15944730714125)) (node (lf 102816351084699) (lf 1080973870188331080) (lf 102816351084699) (lf 102816351084699)) (node (lf 66526426865737) (lf 7969849200743446724620) (lf 66526426865737) (lf 66526426865737)) (node (lf 3490077) (lf 855785091249979448) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597587) (lf 3424613) (lf 1597587) (lf 1597587)) (node (lf 22542605918217) (lf 1080976068271767592) (lf 22542605918217) (lf 22542605918217)) (node (lf 56630151028807) (lf 7010429355525432049672) (lf 56630151028807) (lf 56630151028807)) (node (lf 125909249589412) (lf 882787994900365334) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 253969) (lf 8456044555) (lf 253969) (lf 253969)) (node (lf 7449468971) (lf 7379562420672666271798) (lf 7449468971) (lf 7449468971)) (node (lf 13758980237) (lf 747672311913824264) (lf 13758980237) (lf 13758980237)) (node (lf 16175177933) (lf 7969849208440028119066) (lf 16175177933) (lf 16175177933))) (node (node (lf 819742003734659206) (lf 117656804900950) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 93696104703966975552176150) (lf 8486403099391829803072) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1531272257522401300) (lf 6272568601973985820684) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1933532) (lf 6789194543922755797030) (lf 1933532) (lf 1933532))) (node (node (lf 2214846487) (lf 9150503880653881835548) (lf 2214846487) (lf 2214846487)) (node (lf 106115691405495) (lf 8412679184486756958292) (lf 106115691405495) (lf 106115691405495)) (node (lf 52232909840411) (lf 7453160227091591118868) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162411) (lf 999903577860980798) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11074183301) (lf 3424627) (lf 11074183301) (lf 11074183301)) (node (lf 57728185999369) (lf 125352782102568) (lf 57728185999369) (lf 57728185999369)) (node (lf 8486466157489772093574) (lf 7231799291609604079624) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 135805189808295) (lf 7969741119849947774998) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1695879) (lf 100064618856502) (lf 1695879) (lf 1695879)) (node (lf 26941189365801) (lf 8855392018564662329398) (lf 26941189365801) (lf 26941189365801)) (node (lf 7449731143) (lf 7231952413996934955016) (lf 7449731143) (lf 7449731143)) (node (lf 16040911023) (lf 96764002959392) (lf 16040911023) (lf 16040911023))) (node (node (lf 3825475605) (lf 125353654730852) (lf 3825475605) (lf 3825475605)) (node (lf 135801968320663) (lf 9150548936441364922432) (lf 135801968320663) (lf 135801968320663)) (node (lf 52232641470535) (lf 693631315408535564) (lf 52232641470535) (lf 52232641470535)) (node (lf 3514795) (lf 7969849215037097885734) (lf 3514795) (lf 3514795))) (node (node (lf 2214846493) (lf 819749693805658152) (lf 2214846493) (lf 2214846493)) (node (lf 106115691389105) (lf 9150566962934502342742) (lf 106115691389105) (lf 106115691389105)) (node (lf 14832853149) (lf 765693303332274196) (lf 14832853149) (lf 14832853149)) (lf 3424567))) (node (node (node (lf 4899282953) (lf 774704907143184412) (lf 4899282953) (lf 4899282953)) (node (lf 6862972516324592599178) (lf 8043645201829859950636) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13490512069) (lf 7969687068957837836296) (lf 13490512069) (lf 13490512069)) (node (lf 57731273269289) (lf 855766399552307222) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 1187977) (lf 1035933476740448320) (lf 1187977) (lf 1187977)) (node (lf 1080969475564880044) (lf 1080963974583681078) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 16174932169) (lf 882780300735184904) (lf 16174932169) (lf 16174932169)) (node (lf 2023651) (lf 118754235842592) (lf 2023651) (lf 2023651))) (node (node (lf 85232590957989897477251082) (lf 136348502573176) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 8120705081) (lf 9150503904843137646664) (lf 8120705081) (lf 8120705081)) (node (lf 135804653068487) (lf 6789149493632830849036) (lf 135804653068487) (lf 135804653068487)) (node (lf 3326223) (lf 855777394668585002) (lf 3326223) (lf 3326223))) (node (node (lf 12013887651) (lf 981884780365135912) (lf 12013887651) (lf 12013887651)) (node (lf 14161600707) (lf 8855473108646722584676) (lf 14161600707) (lf 14161600707)) (node (lf 14967038159) (lf 792714905257377812) (lf 14967038159) (lf 14967038159)) (lf 3293511)))) (node (node (node (node (lf 1138821) (lf 3359063) (lf 1138821) (lf 1138821)) (node (lf 88859811120685952352403462) (lf 918844280247222312) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125908377247941) (lf 7453115184498247565320) (lf 125908377247941) (lf 125908377247941)) (node (lf 1859747) (lf 999880488116797460) (lf 1859747) (lf 1859747))) (node (node (lf 80999653353768227677749252) (lf 112159514787880) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 792728653582860428) (lf 9150620983040286703660) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14698520779) (lf 7969732104954111623176) (lf 14698520779) (lf 14698520779)) (node (lf 16040681643) (lf 6272631660065350516762) (lf 16040681643) (lf 16040681643))) (node (node (lf 14295408787) (lf 1117004865827602443) (lf 14295408787) (lf 14295408787)) (node (lf 12416491669) (lf 9150611983537613340730) (lf 12416491669) (lf 12416491669)) (node (lf 14295916691) (lf 6789068428839538032652) (lf 14295916691) (lf 14295916691)) (node (lf 16577781975) (lf 828752498369429540) (lf 16577781975) (lf 16577781975))) (node (node (lf 1279038238836817932) (lf 8043645193033766928412) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 102816283967642) (lf 9150548943038434689100) (lf 102816283967642) (lf 102816283967642)) (node (lf 14564384981) (lf 7969885229540465754124) (lf 14564384981) (lf 14564384981)) (node (lf 3244321) (lf 7969885253729721565240) (lf 3244321) (lf 3244321)))) (node (node (node (lf 872488965) (lf 3359079) (lf 872488965) (lf 872488965)) (node (lf 57727649128487) (lf 1080980466318344232) (lf 57727649128487) (lf 57727649128487)) (node (lf 98531217821732469624815622) (lf 7969660047360073564168) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 61029942616135) (lf 6125057705276382412822) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 647215) (lf 1116987273641295883) (lf 647215) (lf 647215)) (node (lf 11879702699) (lf 8043645207327418089526) (lf 11879702699) (lf 11879702699)) (node (lf 15906480325) (lf 7305676339897124077576) (lf 15906480325) (lf 15906480325)) (node (lf 15906480301) (lf 747687700647411744) (lf 15906480301) (lf 15906480301))) (node (node (lf 7896026205551422750854) (lf 1117012563684425818) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105015777091751) (lf 9150503900445091135552) (lf 105015777091751) (lf 105015777091751)) (node (lf 121510599237829) (lf 7453160222693544607756) (lf 121510599237829) (lf 121510599237829)) (node (lf 1040505) (lf 8191147093527231856678) (lf 1040505) (lf 1040505))) (node (node (lf 4228112411) (lf 954848891365916700) (lf 4228112411) (lf 4228112411)) (node (lf 106115691372703) (lf 8855419056655101018196) (lf 106115691372703) (lf 106115691372703)) (node (lf 121510733373595) (lf 6051225691885624573972) (lf 121510733373595) (lf 121510733373595)) (node (lf 3309867) (lf 8191327254005001420868) (lf 3309867) (lf 3309867)))) (node (node (node (lf 73735) (lf 3408249) (lf 73735) (lf 73735)) (node (lf 1400875) (lf 1117024657037197352) (lf 1400875) (lf 1400875)) (node (lf 57729259987013) (lf 8191029983444245594120) (lf 57729259987013) (lf 57729259987013)) (node (lf 1108012517094375590) (lf 7010555464011580047382) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 7600842271574581133446) (lf 1116994970222805003) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 62126769446953) (lf 9150548930943806783542) (lf 62126769446953) (lf 62126769446953)) (node (lf 1827023) (lf 8191183105831576469512) (lf 1827023) (lf 1827023)) (node (lf 1657386792662138928) (lf 972878680487821344) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 5973155861) (lf 1117019160485757030) (lf 5973155861) (lf 5973155861)) (node (lf 9076626847213796245654) (lf 9150566950839874437184) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103367511432038939215151126) (lf 828739301008474124) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3260681) (lf 8191237165519779430438) (lf 3260681) (lf 3260681))) (node (node (lf 2617548835) (lf 954857684640038952) (lf 2617548835) (lf 2617548835)) (node (lf 106115624272048) (lf 9150621006130030886998) (lf 106115624272048) (lf 106115624272048)) (node (lf 14832804045) (lf 882786895388737556) (lf 14832804045) (lf 14832804045)) (lf 3473723))) (node (node (node (lf 900799099506311300) (lf 954848892238331932) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 24741897609229) (lf 864785694911365164) (lf 24741897609229) (lf 24741897609229)) (node (lf 13490512009) (lf 765686706262507528) (lf 13490512009) (lf 13490512009)) (node (lf 66527500738633) (lf 7969885235038023893014) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1812127763) (lf 1116998270033264704) (lf 1812127763) (lf 1812127763)) (node (lf 1080969475564863632) (lf 7822284280641524072506) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 13758963857) (lf 891787499989942280) (lf 13758963857) (lf 13758963857)) (node (lf 1859763) (lf 6789149506826970382372) (lf 1859763) (lf 1859763))) (node (node (lf 120407194837147) (lf 864776894657396764) (lf 120407194837147) (lf 120407194837147)) (node (lf 136902151184567) (lf 954873080621727816) (lf 136902151184567) (lf 136902151184567)) (node (lf 9076798002144061571270) (lf 7010528436916257636364) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3277079) (lf 7969822198936891752496) (lf 3277079) (lf 3277079))) (node (node (lf 55528088969251) (lf 1116992771199516712) (lf 55528088969251) (lf 55528088969251)) (node (lf 8338874188302428700867) (lf 1080989263351119972) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1004422578034032798) (lf 7231979442191768993812) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3162443)))) (node (node (node (node (lf 1138823) (lf 3490139) (lf 1138823) (lf 1138823)) (node (lf 127005875364007) (lf 1035937872303685672) (lf 127005875364007) (lf 127005875364007)) (node (lf 8412670172896167502018) (lf 5534689829625983565832) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1603338648727339044) (lf 7969687076654419230742) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 95118293049477) (lf 126450682626059) (lf 95118293049477) (lf 95118293049477)) (node (lf 1062946280693858444) (lf 7379535399074901999670) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1679437) (lf 6272640657369000624136) (lf 1679437) (lf 1679437)) (node (lf 130857723052202) (lf 6789149501329412243482) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 14295408773) (lf 1035944469373550603) (lf 14295408773) (lf 14295408773)) (node (lf 11946721428) (lf 9150666026733141884986) (lf 11946721428) (lf 11946721428)) (node (lf 14698569923) (lf 7453151215494289850380) (lf 14698569923) (lf 14698569923)) (node (lf 2039929) (lf 882795693897973796) (lf 2039929) (lf 2039929))) (node (node (lf 121506572181645) (lf 7822320292945868685340) (lf 121506572181645) (lf 121506572181645)) (node (lf 69823350956091) (lf 8855464088253328293964) (lf 69823350956091) (lf 69823350956091)) (node (lf 16711885015) (lf 5682272796012252938260) (lf 16711885015) (lf 16711885015)) (node (lf 3211559) (lf 972878681561825336) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2483134469) (lf 3244399) (lf 2483134469) (lf 2483134469)) (node (lf 26940786647049) (lf 1117010363385823272) (lf 26940786647049) (lf 26940786647049)) (node (lf 127007083520195) (lf 5682272789415183171592) (lf 127007083520195) (lf 127007083520195)) (node (lf 108203214782563847118798886) (lf 7231862349700968775702) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1302673) (lf 837769595577647158) (lf 1302673) (lf 1302673)) (node (lf 11745452199) (lf 9150449851752004452406) (lf 11745452199) (lf 11745452199)) (node (lf 121509793800333) (lf 765686710423339016) (lf 121509793800333) (lf 121509793800333)) (node (lf 13503584177088541343790) (lf 972867685371379744) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 5972877333) (lf 1035953267949748324) (lf 5972877333) (lf 5972877333)) (node (lf 135802102669479) (lf 8412670166292385923136) (lf 135802102669479) (lf 135802102669479)) (node (lf 990910679573217476) (lf 6125012663782550487052) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 991297) (lf 7305739406784581795878) (lf 991297) (lf 991297))) (node (node (lf 6375858207) (lf 9150566931048665137180) (lf 6375858207) (lf 6375858207)) (node (lf 864796144299327662) (lf 9150611997831264501844) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 999920078253867210) (lf 7010456383720266088468) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3506477) (lf 8191327255104513048646) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1122439) (lf 3506553) (lf 1122439) (lf 1122439)) (node (lf 10994520702000933650442) (lf 7084369473998944649260) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 57729259986953) (lf 6051225685288554807304) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500755045) (lf 7010591492808599076886) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 3288473613) (lf 900825483422728203) (lf 3288473613) (lf 3288473613)) (node (lf 106114751783085) (lf 8486529194683838267446) (lf 106114751783085) (lf 106114751783085)) (node (lf 16040714443) (lf 7453340364479616499720) (lf 16040714443) (lf 16040714443)) (node (lf 16175177905) (lf 999903577189629984) (lf 16175177905) (lf 16175177905))) (node (node (lf 5973155849) (lf 126453166358630) (lf 5973155849) (lf 5973155849)) (node (lf 35737953558569) (lf 9150611986836148224064) (lf 35737953558569) (lf 35737953558569)) (node (lf 122610110881991) (lf 909804095509102604) (lf 122610110881991) (lf 122610110881991)) (node (lf 3195149) (lf 999890383721447462) (lf 3195149) (lf 3195149))) (node (node (lf 6644097059) (lf 1116987273641295912) (lf 6644097059) (lf 6644097059)) (node (lf 5033730115) (lf 1117010363788755030) (lf 5033730115) (lf 5033730115)) (node (lf 69825364451415) (lf 7010501419716539875348) (lf 69825364451415) (lf 69825364451415)) (lf 3309887))) (node (node (node (lf 106507) (lf 1080949681804935196) (lf 106507) (lf 106507)) (node (lf 1351106279510458380) (lf 9150503889449974857772) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 119310502109321) (lf 882780298318970888) (lf 119310502109321) (lf 119310502109321)) (node (lf 66528037642281) (lf 972859989864153110) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 14161191059) (lf 963880280480464968) (lf 14161191059) (lf 14161191059)) (node (lf 1499315) (lf 8855301948771138011194) (lf 1499315) (lf 1499315)) (node (lf 1974473) (lf 909801898499457032) (lf 1974473) (lf 1974473)) (node (lf 8523817079) (lf 8191102056431446442020) (lf 8523817079) (lf 8523817079))) (node (node (lf 6862900449933387776138) (lf 7379472334386467536924) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 34638576115739) (lf 981894678385999944) (lf 34638576115739) (lf 34638576115739)) (node (lf 9076798002144061472918) (lf 7010555458514021908492) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3195163) (lf 7305793455477668479024) (lf 3195163) (lf 3195163))) (node (node (lf 125905692565667) (lf 1116994970222805032) (lf 125905692565667) (lf 125905692565667)) (node (lf 55531042054213) (lf 1117019159881777254) (lf 55531042054213) (lf 55531042054213)) (node (lf 1810649) (lf 855765300040679444) (lf 1810649) (lf 1810649)) (lf 3342667))))))
set_option maxRecDepth 524288 in
private def p30425 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20da3f0c7e1108d20ee3f0883a904f1f844134825904a211241cc8251071208e42188228f33210c3cc401390c6004a3cdc8630f351bb642886ec8e8b213437640138e8a004a878c381036e0ab41d550cd80b64332838c1ad20e1424e0319092a033022c80c4fe780ca3f9a24ec08d093902b604380ac8153021c054422180c60882114c0630451089603182248447018c111422780c6089a137c08b04dd3f7e0458fde88970194225412f80c204ba09ac061026904de030813680f7017c03d40a7810e029a052c087014902ae04380aa82670184099413180c204c203bc05f00ed3f460448fd0830302240c0417f811205fa0c2c08903091136032844c889f0194227444980ca1122877c7110e49400e1f690029feb01147fa4fcb80c63f2a876c2c9211143ae61a818f182d41560309054a0e3020407a818b02d5412630a80328fbf1aa439747bd90961ef22d0c5a10fb71c4c39247b5854e03941e682d88f07020c0db83810f0605aa3d8d0710f61114603284508f07097c3da87828f4320943ef43ad856206dc1c09049075a1e8442987da8fff1f843ff50e980fe037c13c803f012d439e0178426a1cb02240e290d8a1c7078410450e180be011403b476b9086208c2f140b98ed602e282bc04100be415a86fc045201d437607884d501ad436e39e8beaa1b303c44c7c4d701ad01ce011801b00e51e763ce809a930b26141d0898ea1af020c83550d58fce1d42869c77f0fd143462a485f6a19f0f842465067a0ce02e2866c2ab2091432e07890c6a1931fa43fcc8630ff1431e04582b701ad1d9602b80b90eca21843a880710006429a862c2e901ad430e39a85e6a183018c15c80d6a17306dc04090b8a17f0ca445f50bd89ae17da85dc54920d542e607b90b7865241aa85ac0c305e942ce30c8208a157038c26390aaa163038c266863b21551da63b480b8a15f1e7404b47698ed21d54038476f8ede02e2856c735075942ae126845f0e8f015c3a350a98eca02e2853d04b0421278e1cf89e2a14b0f3416e5067a0ce08523eec8430fb9428e15d908ca1431dd43c0505b802602e482d87448f6f20943db509f81f241323f8c7e10fe11e763ce80b88ecf1d9c05c505d870202e482e816aa13b1cdc5fb503d81f2018481e425b8702096a81fc063207d426e15d83c2a133020c12d509781f606a23e9c8650fa51ed642187b4a11f017c847509581d20a3c1765077810e03a41479076a1270ae41105091817e032c837474f8e9e204a81fc2b9207d216642d88588edb1db405c480d90ca2032847c0ed20dd42360e183c6a1170bec1d38384951b2a342ef8a8aa113136406b474b81ce1d2a826c061038e4132843c25d0172416c3d847af90c21eba842c5fd0af9420e42987a08eab214c3aa50818f26074a835c059017241ac09347d190ce1f4283fc0d3078d41f63d8907105b51d7e431875ea0a3187c3769051105541de02580a4a0d3218c3d85067a0d21e823d2c05b20ed1e763b288610eb91d2e043804101491d263f880b90e961dba3a1c79d0f4a1d0c3a487510fde419a3f5c76901711d1e05c87650ed21d0c3a387510fd6419e8338070a0f7214c3f550798f4a20943f7507783b6084283ac3e10aa610ea839c09705b21d7c838c8630f8941be0218072a0db023426980d68eeb214c3ba506b8eea41a642987688f931d243e45067800a10d2832c8430f05414e829879ca0c70b141ab506190c21e723bfc8630efd1f9e43087e6a0bf02e482ec77f20b7218c3b341838112060a82cc0bf05d9415e0738072a0ab03e409747778eee210c3d1505390c21d42828c8671099413e3a487a4a09b0ce4097504b8f4a02e43a4876c830f02240c3504983b6083a0c3c101030d411e16c80b90f8621843b2504593be1cdc4f0504381820f1a820c063058a40fe0f08220a07b071c097407980be01e2424c063058a0784111474d8e9a212203ac04700e940ee54e873915310f060448186877f0f0406883bea073034c1e1503783d607b437d485f824a0834727474f8e9e217a81ac169032540ce17f831aa0631c541bb8728a05f0794019502d85ae2a42815c04b04111f2e43387caa0531434295432d824a0cb2427c84f0dd9409e3c5880f90b6203a40cc81910ce1e1a812c06f0b163152811c80b2043219c40c501f8aaa4076405881790ce205a175c2eb05c6035a80dc1250aad4066160826ea02f161480ac50b0a51404e00c802f084140462b885690215403e02f80ed00e515fe1f6857ea01b019422587170891402e3f6900990861dda803c3010631401606480cf006507960f281e70df5400e03284db0891400603287250e221c4c2284fff81fe148a7fec6ef0dea15ea7fdc05f00e5208643088209ff303e40904ff78b521caa7fac05f01da01da7f9c2bd0da115fe04684db093915e62bf86f10af13fc62fd872e9fdf15ec2bc87171fd93fa604683e71fd13fb626a806508de0f942254feb80be135423b844a80eb017c077847d00e93fa625584d309393f9e26a847708913f9628d851d0df20c647f1c207040200ca7f0c5db0e5d3f7e0f4826e9fbb215c416c86510593f6e35b8fd98ba61cba7ebc6f90de207040e183549fab1be408c831a9fa713b428080d69fa304240c04fcf8dea1bc432b8651058e08827e6c5150a2e00ca7e5c1e9057e08a27e4c43108d1) (ReplayFast.packedGroup 6 0x254e15d83c6927b44ac1ec49338c0a187a494c8371055247e3029050922b174439749078ba214fa45ac7150e4d227e28c85c0900703ec0bf442992ba227c48f87390852254a252d027032d10a68bc895909fe129427c89070852200c48a859f101e0fec80b8928913f45e44ac895d0e72254c2d284ff085121ee2ea872e903b0b041e2481b8d4a1cba249c3ed089510a624984291169124e4838493100110a64838493085246bc086881b127a207444f891e903b14fc8c2881d0f7a21ea44fc3ff22ea1644297481b920e124c4ae872f0d5a4602249c5d11036247a214c907235e04341fc8429113e247c8bc895922ea405c29689290a1a124c499489f8a7a1f7a43dc07f01060a040fc889e90031aac397442987f201fc0428915235e10a425388090f2204340408197023a21ea0ffc60d03fe18b2214c915235e01441fc8907010a01fc48f842107ce129c0408085100620044079021202e45c4494915f1265107e20f801d085146e607580a8a36f0f9c21051b18e4a1bbc31651af920e46c448f881b235e1cba8d9c6f70c6145d68ba881089271c4c28c85e922be15dc249848f089546be48391b1123e206c0428081235e45c4499807f236624541fd84a71006203c80b8929236b17a430051b392ba1abc8c0c73912a5206e8c085d30b92175440d8915126621ec40783fb0a1a043c29651b18ba215048c291af903a45d64ae873922ea254a8d6c81d100a129a8d5c5cb0a2615028d4c301072d469e406882d0c3a1b9c29451a58a2615128d1c205063d468638d8580a33f1c6c1aa519d8a22150a8cdc6f50c5a18ac02983e9084146662888540a32f105c318519584ce0e5a8c9c80f0fa94646304869aa31f173424b85bea31b183401951858102021428485132309462e16083c2a31318343058032a30f144c2df50c585c243128c2c5b512651296042807f0949460e08e831ea303020404285c90ba224cc8b8891ea2ff099c34e517d8c1218b28bdc267072145e639b895ca2ef135c28280d6a2eb01fc4028085094b129427c8914a2e71ac439751718a1a16d2846c2c1071a42323c6c8050f1945be02d87ef20f6413c3f58009042145b604284cb10513ac61f28471089139b602680a69c4338840da8e6c9c43388470e81bd1d6138860dd81b7037e3882736c1b9036e39b28b5c3e108be435621a90d500e1402e02c8553108e402c09351698076038c126846500e13e1e307869a87570a9c1e6876d0f420eaa7c0c5d503513dfe7c08f8708c63dfa7c0c45908ba3e022f9c5f30a3216fa7e8c6b7098516e62dc8fd0a2cf014c1048031023a109a8b2c2bb223a0bc28b1c107060205fa8b0c1c1025d457e28c85c90bd216fa8aec20906060c6a887c3e50ae2443a88ac6a72229456e0bf8183021216fa83ec27303b241f28acc2f122af03542835155890201ea19ac56508ea04cc19a910ca2a71b748a8d1130da1412630b90488c93190c32486fa866b0cd41a0914f87e20fbc37d505d81060ab482e5053a0a608428a6d0ab0841452e26a844aa1bb0a4c86e507985760bb2109d0790425452617f8318a28f13842285145804e04ba8a1c3e50aca44328a0c061038e035a89fc1c9025d0bce15e82f2a27b1aa4350513ba09a44e600c8ffaa26f005c7fd51358c1218aa899c6df0e5d0bce88e82f2a2630c1c1cb512f8d620a72896c3b301ad44ae15d81cb21b144a609080fd0631449e36891258c1e1a82891c3dd0865448636380d6a23f1524098511d8d5e1cba88dc053084143b60e3806121d944668558424a1ff139487f4345869a0d1437d5117854a18e436a86bca22b18243505079a0f210e2889c60f0cad444635286a0a21f1384224510d89aa1122885c0c1017e0f0a884c0eb033e12ec053510787ca1082882c0310845440e0f28208a203154c09350ff85921b4287ec37d077943ee1be83c6a1f3175c39750f789c641be1f2844a8f6741bc3d950f58c760f7421a50f389aa114286ec4bd0151433e16490c389c6035a83ec2a320fa097285cc0eb097202a2858c6ab053542ae1f583e90df542a60258295098202a2853c2950e5d42960218ffa86b3063c1ac50758f32074a432c0df007e09e443247838f0604c2839c0451ff541be84190cc8f071c6c1a9435981ea1e0a1a8c3510de60d62833c21510cf41e421a486580fe41ca3cec07f0f39218e02d90a690c3016c833485b810a42aa429c2a521611d0e02e87428f070ab43c143ad80b60eb212dc08304b5214615390a4909f0214867484d89a2430a425c2b12171211e2649074908b019486e407180ae01c20b5c08102d5083e02d820e813701fc04d425d810609720b6c08102d905c60408170886f017421b443580ba10d204bc07f012d10ce02e84328877017421d443980ba10e20b7c08102dd084e02d8212842f016c10b421180b6084210ac05b0429049e02c812689130214244448b810a122a04cc07f0131097e041825e891b0214246484380c241ba41ec85b109d1f3e42d87ce8f57216c3d5482f90b620ba3dcc8650f711e2643287888ee3214c3b8482990c242a23fbc86110791f8e43087f68f831f8c3e047ad8fc61eb23c8c7e30f211df63f1877c903f20a440f48139052204a403c829100d1fd641487f48f1f20a43c74805909620123f9c84b0fe520c642588308e8b219c3a2483790ce)) (q (ReplayFast.packedGroup 6 0x4956030805f24a90dde38a83770e4d3cce38a837524813bee77d823f1e65497e115822f198d3afe7208c9702823afa92ec5110af9228e456873911454966620814b18f549566e9925524b2496e6168143183d4966030805f029e495e09c8c4aa4ab01846e9805f1882308c09e8c7a9ba7374c0ac8141029a36a26e9d2551ba6051c6d052558276054c7155253842e1ddc09348799fc221e2928c22b1995493e1948ee0a49b08dc646524b98ea08dc63c5249847a09347615247850a0bb2922cdef185608f46f052438d6a08148d98318a483018c03082ff06ad48fe0328063247b181c32b523b9ff6006c11052398d2e1a643285237854a218a3a1c743042148d637a86f903e548ce2e781a8a463075c917c2b30421486e020921aa45b4014225522b89c6112a914cecf046a3b22913c4b3244b0f9c24e5223a06e0882910c5af02e142b60df82b52159487e0da80f7024d487615582168b9b066c401448f8b9a123c2f9521b81ce01da90cc1a51f0203ec1e0521780c204c401380d6a42b018c111802901ad206640c8194a04f025481352138a22484638d86faa1e743cc241520f808601e2906c5150845482e3969209834a068c02480a8a40f181c3154807900e20ca8dbc62d0c56014c8db52018e3615da8ffc305022e0c7a8fcc407082a00ca813c199204e14b2873c01921cd44de0fc82d10505449602680aca0a7023404591249e5b328c79e84591e7d3c16415870d041a20dc31f4ef3810e022c35a820505393ae682980709b173dac6c582751ef13aae06480c7011a022c377871118bd3a6e08789229d2f07e43124dcf8e221c9a6c8c0c71aff00a41104d558b3e47e26a2c383018e031465ac3c707a51bb637688130a5131de356872e98bf1a8435186a50da1226636286e08a13374c6de818d1a2d0e0e1bc85090706225c39b88bc912f1cf443888858e6e25aa43bc5a30a7d21c6043808b05ce47fa1c1c3790a120e0c39b88da90b317442cb91988faf132c36088250ed91f3e6e5818d1a1d0e0e1bc8509228a021c04580892162373c6a2838310d63554900892d0bae226444b8169012a35021c1c35d18ee317c18b8d5510e2221417d870507061f543eb88590f9e1ef4195827b0ba208dc43b85930e41317e63b80c7005208840458ef318be3c1411b8f0a98bf02240458e97018e00a411083cf18bd31de06380290442022c6c88e9918ee327c1238f2c98ef021c045822f1afe311c60783cf196a31dc194818d10e13a6605d91369b23022c0448e9d04623aaa6a2cdcf0e5a45141bc8509018e00a413880bb011a021c00b808b1d720f3c17891150d3e08243628d450702364474ace95113a197c4504e958cda19e449f4d919b2209dc78e4d4584e200a400b8209018e088404380891a8a2224462867903f23a6a6a2cd4504ee3a5474c4d459a5234fc1948d449d73031c0628dba9aff08bc1158cb29ac709dc1398d7e98bf317c6b188709d0f359c13a8f0c9b9f1cbc13880c7018a02ec35282f11b770f1c1ea4d55811636ec6aa818d031e373a6aacdbb010e022c689818b1aa9358e043808b1ac6063475c4c5f9e0e38e41948ef28fb7166c3ed492d811a02242e58e86865b1c3c19649238a1616242954509a28a236462f90b1110205a449b85c911b2451462f90b1110205a449b88cd011a02248fd85c30b8a24b42ee85090a26248c902c70f024a16240878557240740742955201804e005c09050b18baa021c04481a49d0f144c2e24e1d8e5a069262fc08d002e022c0148e1d04e2317c88a820898bf42c470e88ab0176021c00b808b01123fec9008d3d1d32386474b8c5f04ea0f3c0a08e86a403023404581f9222a2522858d0b11199387646688b91c3a42c61d389729d2b3a541948e189c3b02ec04380170116022470e90b09d1719d44554e1d879e38747fd8e8b028231a28a2c0c5228947fe358829aa3ef20c430e4e8583f224ca6ddc087011602246a08e85032236ea8b5c4c722d5221644288709b7f021c0448d599ab236fa6c7cdfb031e363a6acd1f71baa063c6ac51fd8fa61f326dfcdbf1d1522161d38884a3f7023404485190b8947e638987289b7f36fc0c88d44a3ef062c0c68d18a3eb063c6b051f3857e07a411151f188ca091c30d8a1c946b0ae48f54a27946a289c1fe8a18a3df07bc0f886faa3db020c151876ca3d7078411150c9898e0f8421d90c9091947a626583e10c7a10ea8f3c63d0871479612682331e8d478e15881bf0fd5478602480e9050e02a28efc1c3071a05fa8eecfe90bfe17028edc4e3089d476615b82850493078c13742338466332c11c8f388467092c1198249195d475e39b873f16cd475639b873d17f9472e39e91caa3a71cf48e8c737171d473e8e691cf0e721cec5b451cf98021d045b651cd8e7a1cdc8e5c73f16d515be28d856f07e21bea8e4c43d0065471e0299118a38b470406b8089072d470e69081491a1139ee389859f0e49393673c8e7b0c723932244c5af091105ae0da80f702d5470604582c101ad46fe08383c08ea7004c3a951bd80a600ca8ddc1d904ee42628d7c611230b1c6437d47b185460b643d89098a303133c31b84348927136c24951798e2a0dd4394478d812a12a43c68196a2eb165c2ce8420a0a30a4c17bc0e901510bbe17b80c105dd25761d78307072125662ed80a30351) (ReplayFast.packedGroup 6 0x1cec96652ef968e1cfc5e544f789ee035a976c51b00654bae3898576a5d314b4973c8131065103e2079206a5cb0d54971c1c102020602970c60725b94b7e07882f4a5bb1c4432852db80660c3c96cc51d0df5408e2869171204614a296bc7371335468628e812b23414b5639d873f16454b4e9698b470e722d0a969c73b0e822f22968c73b1769405e1ff9016a59f4b3c39c873d12dd4b3e4b3873712c14b3639b8b44a4931cdc5b0522988ea195290cc5d52431479603391e4a0bb06dc82e4e918e063a42743d2492451358e6b18e86a3c7016c8f1500b837a402a944c6ab251149ce02d92728027016c0094e73857248ea3e2c7c51ce548860dc9220a3cf133c8f352058a16481212dc2ad04b521460728850a56b131c427484d837e2132423c05d108d21de2e8887683d707ac95a527b838a49ea8b0c10122c145f6356917ca1bb03ac86e52cb86020e428c8c6a7232116e60e285b8a21301248844fdf857e3f7a964c63d00054b1e16180d6a58b13842af8eb0a5871ce43a088faa583078411047298e5a14fc3788728a57f166429f52bd8de21c92742c6631d094aee15c8226a573198c0fc92b784a624cc3d4c82d0f514ad61998224a567078411252b18dee195a957c6090d4e18b2956c6f906ad48761808392a4070f7421b47b581d602aa3a1c2730f69000e0018742a3eb075c116820e9d5f076c90e4e918a163a442c392029d23161c28585589b1f363c7574d4d9a9a47d474852ab8ba215020abc157183d19f6339867ca5531c6c38c844ca54f1c643038650a54b03b417a52a38cfa2e1433f8a1c8cfb1a0433e8a4c978710041ff8a16974b2f0c2008ba4a543078c104529f80de296a94ec5c90a26170294dc1c510054a6637d90ab252f184c019529587ca4432949c397078d3c3e158832510c116f608485bd07813bee77d82351e1d4a4617686b105e94a3e2ea9172a51b1954328834f0e2e04da944c26705314a1e15c8222a4db30dc0a38db0a45f01ec03c80c3003a1122217c63d245d033e030926d085e033c943845d08be39fa943c06100be315493ec45b18b149d62ed81a8a4e316bc62948798bae1512217c42f027621e4217926d00be04e493e523f8a1a14a243cd275251249b4217928708a649e409d845310f2247629b872e90f3009400a8425084249dc43c8607247e49c439185aa90f3018c02f928d10f218ec63a4879923a043c43c528d80be3212943c139085d48de0eb9236a4f716ec0c05099a1321edc8f645238a461bea93ac42f027649d26a6c1910316353293ad27524da114c943927aa5171bd432b527580be49b4229928724e94a26217810d24a94a1e93c87610e5d4a0e2ff872ea4db10bc943810d24da4a0a943c42f029a4a0a942c75f012d3c3e1178f0e8027020c0ed8012a33317648cc4761804a00542e88760a507017c032806118a210bc09c8c80a4fb31fc02f8457190949ce03f82a501be1dba217c42f019f17fc229872f0d4a033c05e86a90a0d49c603280630e2e195a653cca9194e115c657526f8d5a481a7c8c1411ce9381660f8e0388be36d2673c1d7041d333e6678cd108c63e42667c45d08aa333a217c42f08a6009401080150ba617542e884211c0604846734e0380420054090806500be381461984631c05381622e84551861339e032805f186e382c22c8e0488c3116c2308ce69f6349c461b465988be117470a442f8cb210ba739ce731f62119c7d94e7388c649ca3e2c45908be11747dc46598bba1802217c45324de19642178e7308b2117493e87c50bf63eda940c1db10c549f632c842f1ce6117422f845908a61cbc93c8fb89ce719642178e7308a601942fd92811f82119493e8fb08f4b0aac3d25281885e119c23186591ce617ec22980651f6649f63979279819e02f425b926b0a0d39ce0328fbf08ce3f0a3e2c025002a14f43b0c5d3084110be32c8e7308a6033c05e806500be10bc28387610f8a116c230927d19cd1f163b0928124f11e6e3cd87c4a503114c05e80cf0a0e49f69358ff0a4f3019402f879d99ee11546774761817a114c06785070bf6017c0328cf308a61cbc681926b08ae33aa217c65924f249f204dc2a503ae09e43ce809b085e1d848418210a4fb019402f927d24ff49d4679527d80ca017c93d8ce708c233da93dc05f08aa116c6775237845648da93cc6591ce612dc7f84e7380be019467a8d0108b6341232cd26f08a6019402f8025002a39cc2fe8cf51a0a115c32c8cec9ce739cc22c846500ca17f47e14e739ce649ba93bc025002a109435984208cb314ec32c4e7388a6009401080151ce614ec212842102423b9e3598fe09ce701842fe8e7302823b9a93acceb08ae340a32cc42508421acc32c527388ca3f02937d26f00be01946198e0d1c1e119c2fe8e0aa4df49bc22f845d1c2a17f470b526f80be30e402f926f24e3116c61d526f80be17f461b41dd83be07743a2474f8e9e1c82928c6070c593b4e37a86ef0af93a3e9288cae8cb3008400a8fe10241195632c86ef0ca9357673081411da535266a48e8f031e35726a4c19103163522936c06500c238c409d8dd8a4d7009400a86af0d5a108a86ad0d51846300c0c68c20a1ab4354604818f18b943560c8818b180d000e008800321a949a673c81411dd5499e2188cf6a4cb1ab431552638c0a1872930c2e707b1))) (q (q (ReplayFast.packedGroup 6 0x2d3a92bc2ff235d227e2f4889e98f7374c63d9257185950d620685150a894b66362869c9ecb1c5c96c4f078112022c1cb4d779ac63d8c6bb82791e0d3c2604694349b073c247b28d8304ee3c42784cf0904e609e46bd4f099ad209d47844a5d87420e7c52e4fbb8176031c1764fb79f6e1cd47dd53c98caa4edc801466b8d0619ac52a417982f24f22908c51924214cee9db933aa89b0adc15e869ca897182435692510d8a476434e5449a36e4642a1dd43b22f9511e15b826e808f011c03c5445838204c2a21cf751b0e09e478a48998d5a226282cc0d120b151068df831ea87f1ab4316543d86020c6a936d26d02a604f462a543b8d5a18248db9418a873070c1e0543780a618aaa1ac3e7006550ce1f3943189a61272a16d42d1bb630dc0a08db0a85f0b9c14f542da85631540a68e32a85704e409d8c82a8530fcc24e542786ae0d4c0e38130a84b505c9aad40726a94dee05f937aa84713e48dc5421858a088a270c4e10895507e7778d03283b050473f541b96460e7457854198c121ab48c886a103c65012a0bc2ff242150566708edd028239aa3c1c78306a1504e1b6836313f105de0bb85c0a7bf4f7c6fd54119fc64ff4a0853eb8e324fdc37d53d7a7ae4faaa08c11306352a7e1cf8a9ea81f2e2c3368a24a81b0f949fe53f593f228041ce8a1493c74fd44f189e4a8170d5ca04c1050df5501e38d92d8a80b1a84364826ea80718b437b860b0c1a0c7ca00c11300654ffe1bd8318a7fb0c0c1828032a7db10349f653f786124fda85cc04d21714fee069844aa7f3159c2ae86faa7ef0c2c0194f379efa339411a8f529993332479b824d1959332611b823d19914fd61d083a713f54fce1638222a7e31ab443d53ef9ee63eac1c08eb4a7db04749f353eb96020e9c55f53e986420c7c17f837a82e705cc0d153e7a3fe0c7c1818032a77b047419053b9a77a4ee29f2ccd91ef208d47a353e38e36147418586fa822b17647e68033022a1502552c39f07422a929efd3df1cd54f866668df1029a3b429efc13b19c14f76028842105fe42aa9edd3db06c20dac4fb53db957e0d9450953d995ee0e9c55953d787420e7c55653d5a74e033c125c737122108ce119824f049608ec65040fd81fa03fc37d53838dfe4e0a9e9c30b06a54f1e9e38f2f047a33027e8c5db1fa14f462e785bea79f1aac7f053cd95de0e7459053cb81ae027490c53c98a4217029e3c237049a328a896c3b122594f16355887aa7874f142c893c2a78b2ed42c58b7696534f142c88b28a78b2cec2c58b26a7734ee45a253bd8b264ef2594c58916514f0e2c48b7aa7830054012805f00ca109c24153bf856e0bc29dec58d16754ed69da85910b122de29ddcbc70b122f6a9dcc589169d29e62c9859514f14ede38b8652a76b2ecc2c58b74a7671cf457745778afa44fc2bb53b18dfe1c1457753af818202fc1e253ad8baa18029d5c3e508994716278850523894ea633b86790ce228829d3c0cf1219406e2ef901aa74b215c39053a3824a39929d0c4430b3a120a9cfc71f25994e7615d83c4a7371c6432953998cf2284280dc50f20354dce2009372a72f100497e53958de61c929c9c73b14f94e465c7873b16614e3e5c8873917194e365c8938b8e762cca9c4c1f914b54e1e38a9314a70b1ce45f453838e0e1c2456b538186f20f4a9bfcbe726fb1c4498a537b818617da9bcc73b26ef1d045f553758e722d529b9c3ff16dd4dc61ff867b1d2d237606788dca057078c815536f8e2e1bec94bc611252d4db69968032a6d710242a2536980a6108c9b3c03104114d9628d91ae8fc71f8c3ae5099854642629b1c37b200d178605c88230bc144762ed911ca6c31c549afc3750e4d4d763e08834a187049472e463f841a4ae227bc20d0c7d139e27384f68feb0194861446d90661fd4236523f880248fc9add2e70c491b5e16986d6a6b30b1c91153578e16142c37653558a363f8a9a9c51b0df54d4608c8207063d20761cb881d07254d3e20a862ea69b078432b534b8c0e4d1a9a4c6070c5d4d1e22192f8a68b1ab492853438d5a18ca9a0c80510214cfe00d803108414616303918484f70b4c13d533d861e0e4299dc4490ca94ce637f87050e022baa99bc2b701d20bc21cac08901160e52187c30d061e00ca99ac089010e069a999c0d501860bc2916c60d0c0e48b2998c6570ca64bce2718448881f1acc20752eb8a1e4bca2cdc5110b364baa997c2b90dc14cb638c86130df54cae35790f8a653172c289853f23560f9c993c05108454c9659c809514ed4c8e38b86faa5331c6494c47a98f5209425e7c50d0a162f3a811c401204506760ce829ca6431bcc393531f80a610928d3c401234d066604a81989ce703b4739531d825e1602980d30110654636319862d0836463247ec0cf11f94c6e38c8356a6331c5c2218576a62f129c4038622a62b16a4392531386ba1c9a988c04b01594c3e0b185c0a61b03c4176530b8b921cba984c307075e0e4a43ac0cf10e94c1e02580a6a5ff4bfc96bc73f25ad4c1614c829b00964c0e07580a6a603204c29752ff939a1cec4cc52fd966e1cec5d652fb8802405297cc7170ca14bde341866b14914bd638b865aa5e7177c2d852f181a60f1204dc0df01352d5e978873b0e6e2d5a978cb590e7e2fb2977d2ef0e721cdc5e352ef97921cf45e552cda5de) (ReplayFast.packedGroup 6 0x180494e8c390b4a3fa426685e3186905b61d483c901ba073c2e8807510b21a3c0d681d30f2620843ca877f011e3e042168601253a16947f4814114f6071c48c813101e605b253dc1ad1b6636bc26685e2885b21642fe84d7039646ac2fb43a9879203740e7807510b21a3c0d681d30f2a1dfc1d4842c937330dc32cc145183d10b670280f702da16b47f489190bfa19647d843a980ba0f2406e81cf00ea216434781ad03a61e543bf879308a64a540478f8100fe1ec494e8fe91b9224644dc816f085a20a41d489c09233246422f8c3912cf16bc61a49199c2e16bc70947b190b217442fe81c90a82145c09845e38b5e26fc39b85e28d1f114c94a8a7a839f1a3c0e784530f62216494a818d032224644b3494b836606bc6d949198322511422992950282380c6d6468f839e114c3d88859252a037403a894b031206340c88c331842511460f81af0b7216942fe8c390aa61a3c6de48278b5a0602347c453252a30cc2fe8c39099a017403f83c9079e4a0c61584b70d4a2464347876f208e209c04a85e50e6e2e5a347c2a3055230a43478c3c923324645ed8683187524663408c3a8b7317442dc47b1929601d40c4818d039e114c1e485d10a76180426b81cb11722dbc1be83b1075e0f6484f891901f6477c0c0927b22be4a543d88cfb028a49f46284cfb81ba31546798cfb198e32ec02c81af098e09d484c81d503b6088465547b1a13e01bc3d84e1f88ce117473c47b182b603740a08e5b1caa0c5c3d88e409bf347bc80c4b6f8ba214ec30081892536073c2298075031a252c26b88b912320f622dcc6010b7215024a5c0750312073c22985d1129618042cb85310a764a545b783d50e5e22e406984d30b7e496c0c04dc9985e37e422f8dfe96df06340c88a7b9842259e6e1845f1b91252e2e881cf08a6135c1ea88b98e5e12dc49741cf831a062403a85d116de14ec30084d7122a045c0e783d307aa0dcc89980f1117244fc63748b9838a200ca7392cb019a0a2417841cf96de045c48a84b70ba214ec30084d7031a01d40e79279125e0f641bc88b9123124be899891b81e2141a48cd09f18dd22e60c4808f0112477c89583d914f60c5c14b41cf8ba22dbc29d86010396045c48a84b709ae062403a841109fe140423788b90112200c8ef818124f60ec41d7912d22be450445e81cf0e6e233c4a58967125e0494338858d1cfd073e0318055039e2324092892a917b0de439541cf81ba073c62a8e771c9e39fc73e8037047a524a0e7c0dd00fe056c62c8c51188e3114629863b05560f84263843520f6073c3f548b98c02063445e8c6f03960184826812f1fee0f64a59912b0522246404a88b8917b18040e5818d0e6e31bc030904d025e0f64a59912b0522246c04a88bc9b3f11bc94a4c6f98de056c0a28c3e98df31bc0a08e1e96df17445b7872e94f753a453d4b6f9b3e4aac2d18b6f096e1aaca74c73729d140c605f80d30a0d367e03a8191031a06242e885310c0216e4610815b1b892dbe42c8191031a062403a85d116de169481886010a8253942dc8d9e96df4e3c35886af14f729ec04a8b6ea9d329f404a8b70a9c70064a71525b805e006435486a708450e1617d83849b7b53a492d94451b7953a61ae815924b6511461054e7a18e4b2aa72c1c9026952760a7925aa8c35274a308c2a9b3f367c0a08c20a4b7374c92d47b183b209cc3d854e3805e108aa70c1390286345a8aac0ef22a9537e0f482bf04415376a538227020a0344097544582025112a6dc135026602fc00c8076a9b3136c1f68450a9af438ca6ac2ff06e6013c18d54d38c7248c43d3883b0d0953468b78435299f002c0088862a99b0af485a8ff2a9371a9ca4d54cb89a21b0aa64c0f90265531e1638226a98b071c09a54c3a6420c62a60c10f0a5d137626e849ca97f1be4379857aa97b183c32954bb9f9a14faa5cc4d30d8e1a6aa5bc49b0b7d52d61b99032a9670dcc8a454b180a63c22a57c63d0c723e62a56c6a91fc152ae35786b705dd52a60cd81808ed3015c3b454a7a06e0892a52c08b010e0a5c44354a381de017c0e5898ea943022c15f80d6a93f131c1f08432a21f11bc88740f581ea06b40b65101837a4402a4ec14d0282369aa4dc6090d3952660a08e40a92f038c03854958c1e45faa49c63b22d552462858554a91f197c499548d8276522e09c8c84a913018c03094878dee1bbc1ab4929925219023a9c75300e15216031806100be31147288e27048e053471b83171b49520e17d839d0655520635882e70dc151fe37d8533063d490638c9240a8fb099c965517f8d5645faa3dc411240d51e632693f2a5b31a9496c4fd181463f428cbc6b3232d227e2e4889e82f3173c0bc41ff8d6a07fa04dc05d01351f5e04287d6875706c41d548678c7a219c217547785ca0b7c06b547580a2404c0905473886201bc67954718b461802a37c051084151b69368df319aa04ec732546b809a01440d054698d3a3f7c32d527f8f8a49fa7e3c12b06ad3efe7e38fbf08be3402a33d3f7280d519637886f30215039e07380a8a8c7182c206862aa89f513c5a25461829a04e4624545f8c961beaa2ec1cb0785516e38c8656a7db10749f654598a26145c1e05457a316070c0d2541ba8362db29a9c71b26a551567908d03045e3d72a08c2072821514e1b8945186d22792a27cb330b0a)) (q (ReplayFast.packedGroup 6 0x37661339289053a03a40534dc9a00e50f40278d469b8f0a0c9ae86229b8b437c1ec4dc38e6e2d426e0d4df276d201e25488070c4936f6a3b83d49b73099c4ae4db3890636c607584b91cd936be2f886009b5b1cec5ef4d7f8d961b826b9c71906b5356e3558d578c1e1a726a3c26704da082227bc70d09ed350ea6392bb0dc133ee7a38e6706523e3a2afc55f200533d600d910486870d0c1104cf1809202b2663c303063132ee35a820524a131bea33803298ab1464a144c49841a0bec1954c37986e3a3c64d4c37986e08d41178f12986f3c0411f8f3893af109c2d1842285b3015c16c479b93ae0b5c54142d980b2017462841fb836a06b462040e381c60a8c0ec803904e608fc16c879b03f530d61898396985715749114c29806200a4011801b267930862e5872e983f17242ea818096df1764a5d40e78082039a57ec04b237129ee14482ee937321642e8859700a214fa4c1d0150a16407a48cc60f25b1074e48c81d3031e3a224c0c0fb01fe17024b3c5d90a89252e28892be925f1b147c349198322074a43fc191031634fa437cf8b0c763cea436c63b0562419a433cb6715fa0e9c55d4865858a0882410c4cf2591200e06d80708f331c3410694828f2f1354227479587fa1872375c6eb0ab11e4e2d287248ee31dc40c7818b1ab51dc66a381911d1919963328d1c88ab11546884763803a01da3afcd211b8a06346ed475d9b8206346eb46659bb206346e144559b7206346e6442d9a36344468e84cf03ae0f7422a886683a7355c0c58d42839f074c0e78a4d14ae197452941d383a610b45258665149110b632f867114a1074e33686790cfe2fba0e7c1cf17ea19a45f841cf8cc619d45fd416d8cf62fd207acd7f01ad037611a8d7281670c5c1ec409781ea047403a80f50a7605b43ab81cf079210b4138886501ba00fc04b875d0ec61ebc3cc81d3035602cc0d881ad035e31bc07d880306fa46ec3af815b1caa0e34735475f989a477c623442d80ea03d429d816d0eae10b43c985e48eaf1d5c3af8145028633523afc7571896057462a475782b605640a08e64885b1d7c2e880f50a7618043cb83c901ba01d40e780f50a761744300816d0ebe00fc3b8827701e210b427f8757028205149df8cba8eaf1d5c9df8c468eaf0f240ad81591cfe399412383cf00e239ac3ab81b120e91dc606e886d10de025c89587630f32074c0d881af189a056c735475f82da03d429d81cf00ea0f24347875f0f2a17943b8823f048231623cac3d90f270c5c07a475f81ba01d407a853b02da073c1e481af028205140a181d30ebe3352216c0dd00ea03d429d816d0ba218040e783c908a61e4c410842d252a1a3c43f81af03a60f643afc795062e1d7c87485e490ff21fc62a815d0b2a312c18b85e504f239ec4c1487f82b605640a0806f1cca1dc4432c3170bc91a3e347815b0282396a347c68f18912086229879789ae22e23c9c0f50a7617442558fe904b24ca2216c42d0c0203741e483d907aa0c5c0e585e521d209e43b887630f32074c0d681af18de409407d818122be26022f2c5e502b652623b8c0dd21d221943b180b320e910b621681410d1f051466345e5992e051462145b9844e088c19f9036885b396c624845d1cb10ea60158422859f1cdc39e89ca84b31a9c397416d8ba203d429d8601039e05b407c8373227d05b61e985d10a7618040e480610ba214ec30084d70e5e0f6425b82bb21b224bc89990b110fe3fdc39e8880822347bc13740f580ea17440b6815101ea18043d8942c81eb17f429885a302da053c06e8075039e023c7c0803d079204e4167885900fe174494a811118ae314463d81b300ba13340e987950f261dfc3af88290132025c24f80f5187e0ea412c8c47085a313415a82a718b6518426c88b8885b070c1c6915a84b30ab413a8c4d079e518207acc5702c603d48ee92708223168c42c92950a6205b40a780dd00ea073c01e83c9059e01fca2291dd022206b40e987950f261dfc3af80f520e2026404b842d0b720174414825919a616bc66b45b999ea16bc678442d890e33f42668cf084b309c41be82a104b210b465e85af197110b6137802d23de0d04099411181ba01d442c944502da053c167803d039e0f242928c7118ce06cc0e987970ee20444079837302650ea6269872f125e1a446248275188d0b3e0a6816d80ea023c7c08859039e05b41d4842d059e06b40d9894b288a371a167c0dd00ea073c0478f8102da0ea42e88037085a18042d185a5135621644d092950a620f240a0805700fe074c3cb87950f261d543af80710132025c39e89a909e216e4a22929d23ba268c2f28e111172121c6f682cf105117962ef89ac8b7336cc6d684cd117220a41678da6885b05042fe87b102b636c21d4c42d10b217443008c390b4614c494a89a11866154c60f944518424a748ee8967134505b606e8075011e3e0442c81cf079205b4a2285b90b4a17f41d4894b03a61a3c3c98c1f1872208426685530bca1cdc4dd468f8752117ca2285e3828236d21d4d44508a64a5461981411b5905b642c8453252a037403a808f1f02073c1e485d10d1e06b40e98793104205b461983a90c024a7470685a51fd2382426485e2875317f40ad8e0a82db0f2406e81cf00ea216434781ad03a61e4c410808f1f0205b41d4842d8bfa1ec44dc43a98ba2) (ReplayFast.packedGroup 6 0x2fc24afc053084d1d96159823d0ec91afe15786be92b71c444aac6c5297909161228f171e8e08bc66c4245848a08f41188c8e848b3bdc1238ca28487090c780824f1911090e1218245195d253e1cb81c30721037606e894f182208dc606494f847a09346b640dd9b0a037460e423384664f1c9f2494b9d0e492c6424943a2aa1ff249fc231047a3272493ca550e76283a477c8ef1d6e08f4639490f9c6a493c76448ef848e08c463a48c58dee1a5494944a9a48a12a461d82351bcd12a62548237184d1ff661b88c511de1ff2484c22306b5240648089b30b222682480c58b0b12267a47bd3c30e762ca2474c3a1153d234e5698b0d073a2d1a468cb1115b20e745a848c5986e090412382311941230e39d8a0c917f1a94a2686c90dc1229e6e98c7b293a308c09e8c40911f03b403d488ba36e107a444c01b00621092442c6a5261521ae2889322907704742ec93348ff71cf444247ed8a16161c29547cf8a1a043c295475f9a9a1d7a00fcddb0f9e007c04589191d291f3e00f873d110a007a3a4c41112951a26043808b225d179e2d192aa8b8723646a244a9847a09346f04167818e02ec948872e803f007c064802b02ce39ec224937d08a110e63f688d0877b1bcc37b8650872b00dc344880310761d6a1a1c0950951024676881411cbd007e048816726c2007a07ac7cf1b6d036e6a88e81031e372a00fc01f01b6236444540db803e22fc48480f510d6222444780c7018a0df41ce83bd01b60c5c6df40db818e22fc062837d077a007c4478889073a02ec043808b01b503d6444888f018e031405d8087011601f446c8317077a222c1ce80db914e2314a52407d8baa4cd200fc0c5018e22fc1e28395117e007c0468029011201f42f380db0ff63f3c87785f90b89036e2f3808d011218d442386f5068501f604680890b8622fc00f80c5019202ec06380f5047a23dc1e2808d0116022403e8e9d1e523c9c2d788d311d20e74461407d917e007c06280c90176031c07a823d11ee451404483c51c42015c046808700fa10e47528ea31a7e386c75084c908be036c2a982ad0e92527a21cd145117e031c06283c5047a007c06480bb01ea023421c8f4d1c963d2c2d7855308be24042d0892691ef031c06283c5011602247958f5108723a9a45fc3771a8a007c06280c90176031c1bb80f5011602241ca92930dee22fc1a148ef847a09341238ef482cf22ac0458ddb1292198c33a895b123225920b2c16502ce416a3f6c8710fd9236e31d8cf891ab063c6a948d192ca1ce44b946659a921992450c8a111a2302c1398c1091a309d413b8c8c8123376c04848c5810e022c6bb47ed8fda23da45fc6f32561224e41d87a69103343c30d8d1a908f17242e247fb8ff6257a048ce9901211fb639d897281231fb4048884726c2256a423c8470fda0244440863b1126198432e93611285224e06380c5005225244a788d506ee0f0c476839f04463292423c7ed0116022489847fda49a32223f6c09111021fb431d895f018e0314045808906861bdc9498c0f0ff71cec47747ed818e00a411480c50116022464f8c6106861bdc9498ca5181e0e6421cc38111a222fc1d088da86870324063808d0116317a048c0c7018a022c044809106861bcc38c929286871fb48898091018e00a41a1889308711fb63078091018e00a432b83430cae024444984ff0e4e2524455867b121d10e639388c482df14ec212409191020174046808700fa022c0448955182a45146348c8b1c4210e461f8c05188e315c62985af099a0f8424682ad0b5e0e043fe87fb0ffe1edc832876f244205bc048800d04b5179e06480c51cf617da21cc711182a373c8a28c690c6a021c04580890872306c6388cbd07020ab42f387e920d21dfc8dd816b1932063c18b8c388bcf023467e83e1098e00ac00b843508a6115c4238cec88731c4431a808d0056005c0458089099a154c2f38c6d19720e0415687ed087610e41ee845319d2211e3c984248fdb02240468c6d011632e40438c170fd241a43bf91bb02d6325418b90ea8bcf18d40438089108e1fa43bf85e718ca301c1c080f72441179e42387ed104640242a984cd0376022c0448c6301ee16bc90f893f074e179a632c635108e41ec26681bb00ba0324063807d01120ab463587eb01be31946c891530ca931a631a808d0112337c6348c8b189a31ac6714c8b8e2217f43924c6b8aa616bc8644c158e224d7a453c8a705d9303e1ca8d449287250c4b248c5918a25224aac949118a22ac33d894389fe243a49fc08b0112318c6238cbd126f211c8699220918b3a2c4b245c38b92170a450cc0f191609e46594893818e03140458089066e4a4a440c893114202246358087182a009c00b88d9118a42c449b8881125a063c0908c3291b3022404591a8918b23640b490b111012286388872706ea2282453d2910539228638880c7011600a404482210cae1bdc4508397070522860638029044232a40448c6b011632dc0628027072e04bc1de8c5119ba0e0485f4893914224fc45388c50cc6198427f8892918b24240638029113a088c654820d06ea2312453c9430cc619744534943928619a444e493f9292198c45549099d561c9a450c93f114219ec33a890909fe2552704c6b32319381637983189c071acc3154ded850e0aec1cb81c301ad376e045808d2229)))) (q (q (q (ReplayFast.packedGroup 6 0x38841a48d189c430c2c65e802f056a0ab46938d130c9a1a54a038e4a86933a8465e8349066e3882750ccbd05423a7601682209d33488468f4e958c8a517a6a4cd490a4217da65ecd1100420acc69380b709b232f2720ce4105563442747d0fb24413a360df8c6506723462745c0b702613a1e67e8d769c2f06bc6864dcb8566154c31e8dca9abb08d4a4b4c5389c602dc15e8c8b19f92a7e164888f816e21b61e783c48f5f0af4844425d855e0972325c0ef00f5152e8278eae88ff020c0428a9f1a25085611e8d248393114c23f8d2521ea346a05bc64b1a2208546018d25016e34546298d0d0a9634840e481451a11072605b8d15042a300c0e48d250c96344405f81c721be34646878ffb0562075c00e8d5d0421152e05b8d15042a300c240888e83931e9c3f887af1a4a0854601864b1a22114c240847708fa348468e8d1b0c76480c2a5854d10da348a05bcd25042a300c686864b1a2206ac11b82a501ca1ebc229848108ee11f46908d1d1a3618ec1ee94d1016e13343d38d230fe2072421b854d1a11357631a863b1fd634723d7c2150f5e300a436c1c91a111ebe05f807a842b349410a833581c23432109c329047a18ec22f855310da00441094215842a192c688823d03560cd468e863b08be53441588e171a310cd63258d11047a3a1c691821503561ebc68f80851d1635747408d271c2e34648f190831d1a34242b28d0d25e6056401783351a2d3a36158832910c2083c31a800d2176476a3d7c7af1d1711d474047af87da192c688823d01a6124c80686350f5e346c01d846500e21d4483087a51a263a2630786970ca51ebe801849301a602fc255850710b21a94307888a842b192c688823d01a602fc10a8d271d0e348c26684c91a3a347c3d7845308ca124c68d84ab0d8a141a3d7c2151a4e02c47438d23099a34743d787510992347c1f680711d0200d401d84751a36400c2559174842b13442af8d230392470a05bc0b70c96344431d84cd042a348c0e481cb1a120ca468c47afa0c2192c68887af0c6a1e946898c2b0392348c2648a9f8d2e347a3d7c7af1c2e346454f8d231d0f07246154e17838e30ae6d08d0c953f02dc3258d110992347c24984752386070468586971a26076c54f42dd85520b72325cd3f1a1a192c6018e87067a345c0ae8e888c9734fc68680d11aba3a040ac8d271a2e0cf41138e170c9630aa69fcd091a7e35da744d1551a413a1e05f80d124753a066908e7d82b634326aecd251a1a05640ad8d171a42157c35c80d11cfa34446ae8d09067a08841138e1703da159497c455f899e13442658d1d1a46347c23a855e9cfb08f415981ab1aba342468680e10eca114c22f84651a3a450c68d4e658016344c21d863523e5396614282f085bb1b5416e4de7864608823f0c065003e035c8e082a1058a0aec6898d111a2a076c6f382110f4e1f8488b4e559ff6300a725c4e308a138ce00f8e331a3239046898e1b1806537c1a483371a12051c68b4e1ba9be386c69f4e33854e0ad47194e4185460abc719cd151a4e03c426c90c09a7f342468691551a7d388668494e11a19386e1a3833d201e011418e4e17844200b4099476388ee1d8c7f54e13865243343d387f10a9a480a708cd0f1102534a706c45308ca112c1f28d1a9bcf007c31d86391a3a433c69346c18c6a0afc68982b91a2a0b1c6938059054247b44128de70d82382e36a8d249bcf1cd469185fd1a7e3432004c1bb00b20ca400387eb20d6420c0068216800f001c00492529ba70a8415c82bb1a2234640ed83291b97085c3bb921e9b7f06bc0d88db79a120d2468c4da1828234226c8c141180535de6018d5d828234326a9c141025e34226a8c45f1a4935366868c0302b634826a4c1cb0d2e211c2fb4d459a1a11e469fc1451a4134c631c8d2499fb017c07680d699f31174674c5fd1a4120a60d882a71051337e04182ad0fd532f615282ab1a2a432c6894cb987da3f9a65bd0ab237932ce0e48130994318ec692407381de01ca64fcd131a1e345414b82730482276a644c4cd1912348a64ec05b0ede218c3ff80110919323e0419280907f03bc41f845321c120fe69286d50566133c31e8c95191e20fc35e4c95846e3492647c63d099e41ec8418435002210ba646c8511a19322e00f8d249913131c68f808d2945320e0728d0c98f71b5431c8237054a31ec00482110f4e1f8435e4c7b854a016c3b688250d791d9631c80010ec931c60d98d0c800300040048eb898db06ec6848571288931ae3f78759230200140384c69838e04d42b08d2108b63492462c2c9118931968b08c639a1631860d68d0c98bf3494629c23121be343a5b0c01f0daa345415d8844963318f41ee84cf087505ae90f90a102d5027604e81a895f71abc9054aa9863240cc284c04f0241074e0e98508954f093411f8f2090cf219c58e839d15d529a65728b61073a2c62532ca6515720e9c57d4a6587420e7c5534a5f90ce0e841cf8aa88ac7158c2ad86fa94bb297452f8a65074e29da52eca5d14c60e745344c47988e320c76b81471c65311e92c814902be38aa61cd3d7283530de0a4815502b6368260dc0bf1ff53046258872e981f303c13b82731a61303e69582751c7515d62ba86fa981b4fdc8cf4c07825a2e9638d857a82ef173c0bb4b119aba05640a38e2e953f0e0412f49b3974a) (ReplayFast.packedGroup 6 0xd3c0588d090042009c05b8451058e02e4245c4c5042b29ec06b40b981620d3c0b18451058e0c943228d09036a020468e8059069203cc01780190042009c01680b70172402410a9101243e348c2a484e50bee14849f5822088a351941de86510dea042a1e5c2bb058234546898c83046a323a1a7c0b11a1200641a78c031a8a01e21ccc0b11a12008401380b7225603c468c90c1065234421a7c0b11855000611e800110c10b6e3bb8eae84bf0ae410ac02d1bcd083e83581b986460892080c7850f421edc3c0908303b60ca412d820f05a243c2058c34901e600bc0808103020a342c04080b10372085469382bd05920b0c1638d151a32344c6888c830702016c720825f1a3a139c69185751a3e4884264905e84bf02c410a8d27058e344412f82c31a26076c1a4801901820af468a82db1942084216dc2351ca9097e05882151a4e0b1c68881011a160b2468c82c31a260e040ed83491d41085605882db1a2a0adc15c8d131a22097c3cf834f0c6a1e9462f821518050d3e12f879f01620b6c68a82b91a22016c0808d0b056e344c0ed81b901020d2474e8767069e34742178c5f00d6300a1a7c0b105b6345415c8d110202342c15d8d19056e344c1c081030732035401784512022348c69287350c722c7212fc1011a1602c416d8d150576346415b8d1307020ae468881db0692097a16dc0b101aa0414081802f005a0b6c688834f1a3a193c228812b04490d3e0808d0b01620b6c68882c51a320afc689838119060d3c601810308e60e64166848b1a2e0f2c1eb89fa891704046858103020a0d24016833d18ca0892239c24d1a490d3e05880c122710b6e64a81b901620404685808106920b6c69184d11a62343402d8c830eda1f246478d1305820d3c68c434d990618f491b883f1a1d0b6e6418349005e0064016834d099e132c74e8d1d1a3e18d42b8910d221e32e42298d1b1806349436a91691c221d643e4883905b61a1413890b2869b06e41a6434f9c1621421a6cc8318f634920dcc10118c506b605b87e11a4902c6686834d1a3a06e46938027004202dc01780b109a2348c2b88fd3221902c60808d0b035a0d3c68881b91a4e34c41a78d1100b6040468580810692009c01080b708e6035c06c876d104a0d3468e81b91a4e02c468c86bd16c234921a6c1b91a4e122c0138021016e11cc06b80d9016234641a78d1100b604046858081069203cc31e84cf1a1a06b405c876d093e21848b7886320ca20946918323002210ec36185df21f605c20dcc027004202dc23980d70ed602dc0808103020a02c468c834d1a3e18d432481b91a390d363498697069a1bea0dcc48b004e008405b847301ae03640588d19069e34440808d0b069203cc26381b91a46318424fc08110c253441918c688373016c04081b910c202e419190651d1d122e0138473069e34447258d24869b0d34949447388e6030c0588d19069e34440808105064a135c26985c70916342c2698d1f09ae348c2d784d51a4e195468884d51a3a18f4521448b842a300c89d8d1704763492239c1011a16318426981011a1602041a484c5069e344402d876f0ffe15cc68f84c501020d2402d876f0ffe464423985af09ae348a239c4c5005e0064246848b07c20f7c24f8d1d1a36108c23984711a9915ce26284e309ca137c68e8d231082347a058c34f1a22016c0808d0b01020d240db80b1064a15cc26284e309ca137c3b78d1d1a46347c3ff88418b5e213a2b9c0b1064a040468581b7069e3444040810502060d2401380b7108218d43248d1d1a4a392c7518d130ae61a5c6918d1f099a16bc64e4ea38692076c1c087a51d431e7c12fd06904bd392e05b8237047a345467e8c028ae71a5434b86fb108e15cc2fb48418162009c01080b70ed6035a2bace4b0d2615d23b5c5050da1139e2b88e4a864b008401380b701b24222058c1011a1606dc1a78d110692008401380b71a4e0c9406c80d709aa135c68e8d230c7a1cd40588841299502c626b8d2309a6347c2d780b10ed50c9669381011a1606dc1a78d1100b602041a48e411d3a02e43f5882320f60c942a484e71a3a2c648f38d1b08a6011c6a88c0289cf15240808d0b005e008401380b70ae2348c42685ad0b5e347c8a584e70afd0c960808d0b01020d240db834f1a22016c74e876d104a0c946918d310e6a0d24a654325869e344402d81011a1602041a481b71d3a1fac83d876d209e00bc8a38d1d0c7a3a8468b83251e1e085c8fa8c95047200446878d15180610d42298ff49d4353941a78d110c7a016c0808d0b01020d240db876d209e0414081801906460d04757821710c21bec68981d7192a343c68a86091a8e476274ec1030202134426784cb1a46347468f901129b1390605b8e410e2e1c6409a4e41820a040c65ec60f0df50d3e08281031d3a0d3c37d860f1c41193e323864f0df5319674a8d27099e18d40408d2508be31943a34349854200b465e8349044129ee0778d76869329ec69383491a3a32f40798027016e0c8c1858ea10c6a19143668e95280e04142908d090bee348c8058d1f0d2e39046894ea1997a0a84710c02d044529ee65e82a1005a1ae415a82af055234646898d151c4208841118f870d4a1aac53d83af04dd388665e82a1005a08841578d130d320ad468c86b9069232f4150802d0696194411143499d42)) (q (ReplayFast.packedGroup 6 0x3ce0d88d0c8173174c28340b1866a300a057c007016e04c409785490ae20c8c6918735215a21341d6837d0b5a0f046854011816e018ca508d130eb21f243a887f700ae007c06b90c1058e0b1468a8d271a32320c12686d5099645b416e83a30d7d002e07887ae800f00bc0588d09069e34740088d0b000e131426684c71a46347c2dd849d1a1a13cc3258d90800f343405780b91a4e11fc0038d2300160424688834f1a3a02c46848059069200640d781410fd6300c0a2907b039102e60588d09003202e468a8d0d0282403c60140b9869e34740848d110c7a001c69180af001606d40588d090692325470b80b8815f06d40848d11069e34740588d09069205c405781b91a4e18f40048d1905760b0468a8d13192a1e943d387f123d22c6468f8fe91a3502be06a81b5021234440038d23069e34740588d0901e602bc6418d1507320af415b81271a4e344c3bc863d0a9506e60da81091a2202c4684834901e60b241618d191a2606ec19490d682e306d40848d11000e348c0088d0b016234241a480f30b76347c04281710372349c1648d19037642da0dcc0111a16001c69185bb1a3e16b40da81091a220d3c68e863d219105c606a81b5000e348c0588d0901e602bc6418d150732049c3b987f902e106d60038d23069e34740588d090a9a33a2084c109036a0ae468a8c83016234241628d1903761b020dac0071a46042415f8d1301060d2415c8d15190602c46848059058a34640dd876f0ffe05c406a80f3005a02dc868820e82e30044685834f1a3a16b42dd92b51a3d04260038d23016234240108027016e135c10a400b8042009c05b80d9131d001e01680071a2205c41628de7000e34440b882c5016234240de834f1a3a154c0088d0b0212041c1a480f3005a44043bd87f1036a41ac04180850016344c68f843b0c6a08a434c834b0df506d601681b882e3001c688802d1a3205c40da8c831a2a0ae40dcc1b90c6a088a0dacd19036a0d3c68e80f3016234240b891010ef61fc43ba80071a2206f42a980111a16041c02c8349005a41ac66f800b1a2610ec15f863508fe08a4693919f0e6a24c20dac34f1a3a03cc0588d0902e244043bd87f10eea001c68881bd0aa601641a481b520d6337c73241b58022342c0848c831a2a0ae42dc8635037105c60038d1104be34546418323016234240de802d044a1b041104007816234240038329042e3462003c1711a2a0d3c68e81b51a4e18f40eb80b11a1206f42a9834901e606e4003906a842f05c468a834f1a3a06d4693863d03ae02c468480b706460c9c4368d1683af0d3c68e80b11a1203cc15b82bb1a26346419482db220106d623f8d0d02e2345415e8325016234240de834f1a3a154c1a480f320d653841918329153e34620b8c0b11a1206f41a78d1d00b20d2400c8c8302e2300c68681b51a4e11fc3b781450fe2072669081c900f106d664180b11a1206f41a78d1d0aa60d2431e8c95017105c664180b11a1206f41a78d1d0aa60d2411a8101994202e68b794cf0875004605c80111a4e02c46848027016e0af4743801109b2349a05cc0111a4e136468a80b11a1202e4688817106523464191810102c600bc00c8021004e02dc0eb80b11a1202dc0b194650022349c68a810102e20c8c05c8d11065234641878d23190606d41a4808100b2085c3b3877f01e602dc1e3869706fa3a62187c027004200bc00c802d118a0f1c18792db1a920e5a10bc0b11a1202e46888171065234641918d15020200446938163069e347401780190042009c05b84c71a3e1a5c0ebc3c7061e4a4a0b8cd1502020d3c68e80b11a1205c468c81d7191235da0ebcd15190602c468481b501020d3c68e834901e641ac2a9821682e3040464180111a4e02e468880b11a1206d4040834f1a3a01641a48021004e02dc0b88767109611443fc85490aa6344c691857301ae1a5c68f83e1091a16b49bd4171816234240108027016e122a080cc830022349c05c8d110162058ca328d09036a0d3c68e834901e602dc06a82c9058634646898329070204042288171099a16b469185f70a3a4212008c0b91a2202c468481b501020d3c68e83490c7a133c008842f1a2a320c1a681d718060ca41e58d18885f00441a78d1d0172344431e80b11a120adc15d8d131a32076c6e983291b96085e2a68ce91a4500461a78d1d0172344431e80b11a1203cc0108027016e127c00880d9190606e406b8d1506520c9c26b84d31a32345c6918d1f079e43f449b4011869e347426780b91a2218f40588d09036a020402c83490eda1dbc82787f103ae085c68a8c95085e0044092843a842f02c468480b91a22075c1938d170652346424f888e83af0d3c68e84cf016234240da8349010201643b787f10eda413c05c8d110c7a218410b8c950022075c68a84351a1e114c0378ff51805127e1a78d1d099e02e4688863d016234240da8081069203cc0108027016e0c8c0dc906b10c2154c64a8d2321b234520dcc34f1a3a02c468480f30042009c05b80d901ae135c2698d232016347a05cc02d017206e464192871a2906e60b180b9093e00b427382bf058a0ae46898d191a2a06e422844e78172388224fc34f1a3a02c40108027005a02dc26284cf099a349c69182c70452035c185810b0a4214749bd445181623424040805907020eac68640b982c6) (ReplayFast.packedGroup 6 0x150423d8966816f1aac13386a0816b080c08f831e81631bdc3778352815f49b40a5815f02ad017607d94a8806b00d47b382771e2500d613c82751e15004636884df0d41002e24886a91f0d002614282ee800f0c0418f4001800234fa002c1e1196d000600080f1036a001468e85651a42017473e8c02800b01746018d15000a34440da8549000e348c2b08e80800f0a9402e8c03046a1334638800101b20402002c05d1806001c05b800b025d000e1f28448800300140018d1d00ca00040088d11054a017460182351906015c05b84d50012349400f80d70586344c04180350fd6323c3aa863522d23fb468d40358012000c68e806509aa02dc692801f01ae0b2468c81bf036e348c6368d0a801334940048d1f010a349c0018d1d09aa001400080111a220a9402e8c03046a320c02b80b70daa18e43f08d19006a1f5c8b6886107421f0c16e403581e63462004cd27000a000c68e800100223444152805d180608d464180351a320024a6c849308a611d469291c30eca15c40df8d228013004405b80031a3a01948368001059a349c01a82cb00ba300c0038635001248a422191c3026e1c6474440098022000c68e80011a4e00d468c80051a220a9402e8c03046a320c8018549001234242b285711a42348c0df8d2508ce1d9201ac0031a3a1354002805d180600040088d11046a06b2002cd3f00063474032805d180600040088d11046a001c05b812f02620c8c2b685650ae2348469184d10992349c68f8d2519160fb483684670586344c86690610ea235748b480351a364fdc94c8fec8007001c05b8003016a0012001c05d1806000464180111a220a9411a8ca100063492002cd3f223e34fc03080af098e133468f80051a4502be00080111a220a9402e8c03046a320c080400580ba300c05b906d19f200040088d11054a01746018235190620846938d25058618ec68987a50f4e41843f88751086e00146ae4011815e0afc68982c71a4e0004641805d1806349412686d5002241f46874011800202bc1638d271a4a1b5402e8c03049a0b1468c8063000e078400894b11a3645a43ac87c9191900460f0800100ba300c05782bf058e0a8406a80c700c6001c68f801122d2346c029803307d61a8a057c0630002017460180b720da347c0588d1d08e602ba058c063016e135405840af80c602dc0578d2309ae02c664580d6815f01746018d5100c634940008c8300ba300c05b801f01ae136469386370daa0aa4635885b0f9220e405782dd0d0e0dbc68b40019a2a000469240af9d1a06f46844073856e396201cc2b7248d000602e8c03024e000400f80b70c7218ec6938d1d057a1fd2000c00100c234fa000c05d1806000411e82471a22343c81f800b82123432000c00b1a4e007c02e8c03016e072401c8d110caa0acc03990c701ae344c05882bb01061e9468c87a321061f744118171015e34248e181bb0652157c000417180ba300c23284671a363484962855f23c6348a01cc01f00ba300c05b90c1098a07fc68e84d309ae38cc68f8d2302e240fc6878335007105c602e8c03010a117c0b883350e8d07fe15c801f016e21120e4c05d18060724093c1271a21076681b822280730174601803922d6134c68f41c98016349c00f805d180602dc1598073218e035c68980b105761e9468c87a320c21f744118751039234742678002839301746018e0d00ba300c038803b015e346c8e183e508e2112a039c2b3003e017460180b701aa13140398003108a3472001c45f000501ce02e80b08017007c005405d80ba076468a405d81de01cc31a81c91a3a01746938d25003e017c00380b709b201d406b8d1b058e0b0c164845707ba34446898d1922aa08dc3d28d210f4e384c3f88d09223e10da039c0ef0392347469280731a2218ec02e8d27003e017c00380b703b2345411b84d900ea035c68d82c30592115c6898d1922aa1e9469087a71c261fc4684911f2405076602e8d271a4a007c02f800b816e002a039c05d1a4e01cc9f941d781de3fea0e4c0ef00ba349c6298d1509c6349400f8d0d00be02dc06b82a1058e0b0c1648d111a26346411b81db037218d410890830f8e1d0c687847721c10176692805d0c6a18dc68e81b981de1d8a02ecd25037201d48aa8d2100ba34440e48d0f046210b20e4c1b91a3a133c69280751a36115c1ee84350fde413c325805d1a2203bc02f80b7107e34540e48d1318be1e920e4d0c7056e0a1427782f080bb075c214864b037234742678d2500ea346c22b83dd086a1fc4077805d003e343405b91f31a260abc0ec8dbf0ede320c68a90c1057228d42778223039207fc17841d9a3e6344c69292bb2566345414b8d0f048209cc4ee41d7837234742678d2500ea346c22b83dd086a41ec02e86b9003e343402f8007016e19540eb804503c200cc3088651251a1c64684903f29be41040d78d151a2634646418cde83af1ae40dc86550c9634742678d2500ea346c22b83dd086a41ec077805d1a1a017c05b8d0f2692072470d94df294234542778c830daa09044528dbf05521faa0e4cd2500ea2204687864b037234742678d1b08ae0f7421a87e920d203bc00f80b71a26327c0ec90c1057213bc178827104b906e6077847700f506d60038e8a8363011403c4171837a06fc6db4127800e02dc6868d530213056468b833d1b41))) (q (q (ReplayFast.packedGroup 6 0x17642a34b8d821e1fb25c1c18b044919f607e85350fdd062e30681e10c5903d676c8e670282336206dc0f501b606440c58d3c82db05b49d492a317061a0c525416d8cfa2e340b68a568cfb19f495186751445328621284210d66494264fc8511a8d327605994b4993301fc0428d4a937f27344df85df1375325606288d90785323e54d82d116d5323638d857d1da61be46374c8b85a20b5c54c49318e0624c2644c5a3190717442a34c7b9f9a1512638c3a715fd075e02281d698df4d4c6374c6d97f21ce45fa4c6b858e0882634c73718cb1cf45d545218df6147e290851f00652ae66328ae313e20db455c4c6598ca29341af8b5e98cb0d9c1b18a0c87e70fcc92b4a2d8dea28b2631c73b17b9318652b89df05aa284a62ecb5d27322da261fd2850fd129ee2e491b493f7182453d876a89bf14d47ff44bf897e39b20fdc0b709be45fa0d7c1fb18ba06bc61f49938d56185c132869c930b3ff49db44e1930a27ec4c941bd89c23ff202dc1b3037a38d202cc05900b63942193c3271cdd317e28c857a98a750f481983be98932e442c28bde988f185424d86a2985b273439c89c8985748145ed4c0f812a34ea566cacd0b12164c56b4acd959a16345684c0d825e301e0e383d320b1061e0c381a0980706840d485cf2871061e91981868547020c15187ea978710049808216944f1bcc37b86528f2b198430287948f33289c8fe8798960b23a458243a9802e0ea25d2c60702012dce26f849c96c31cec39f8af092df1cec39f896e963b17c46034afb8b2616544cf4ad9985e05246d5410b8256042a270c4e11da52a7e27f92ee94f71b3c7c34a69818e4fdc53d498593f62612264c0810b5e13242f049fb93f629a44cd4a7b8e36418c6064a69874e261a532c511120d290e3c79034945b042c94b4a27873a0e124fdc39f073a26324eecddd184609346e849b99bba523471a498f852e47cc3fe493f9be23b4409c8e5e927b0ac41568f2486630cc41df493794ca29a22aac4cb0b89041e08381848a1f143c2ef855492631c1437f8ad8925f4e0c3878af08473199c11c48c586f2059a3ccc35f0f31229635294b8907308d441c488f850e4cda440c28b205521b62eb936a900700dc40148638d6250ba430c5cb230d216e240920e90a31a9c89a484f8d4a24ba426c5111371061e0e0818690970bfc9aa409b8456026a422c30b281521063529404875703941d5483f8e0e406a41cc2cd23c9209609f942a8ecf1d9c9da48238c1648b2410c30926591ffe33b92f68fef0f941f785448feb1a6c35084e3258d156e26d84932006156c327933a8fdf013c81744b3809a0f9c25984228fc3070c8e047dd8de24ab23ebc6ef0dee0e8a3cfc2c5044d161e302865f0b0e1e7a320c67b0e1e10c4302820d0c811f263868c4888db1e541fe846c8f3f1e7c80a47c7843a07ca3e1c2fb06591ebe49e83d289ef181427b47a78b1a4e8a3d2d01d0ab11e8e3e5880a8f43100497d879fa3ee20423c2c4010a16043c813478192f219a44d3477f97d605a44e54091812233323bdc7170af917d63c1812e82ef17d40bb47778e26315437d477589fe16aa3b7c59317691dae350869b05861b423b3c5950b1a164c5b947658bae14fa3b1c083210d05be028816e811f023c6078d2e8eb315f407c85768eaf537c3a7c227058a0e423a3c26d03e507661aa8357058a07623a1c6631ea51cd60928e6a8db73b14724814119451b561ba91488d934e4c53586c386f2530a360c5a50e551afe35386f90a2a145c7f186330a6a0c7a35ec605042d1a6617f94248d2703a48b242438d4e18ca116c24304591a1652b86458e6e2962308c73d0b8f1ce452d45758282051460c45738db61cba2afcba5240204ac8e4455380ca5032265c17f030a07142df44918922132c516408f811e303c71c82791ca515361b58365155d152e8a7844889cf006c016812089a300b4018933f1c121092265ca2709220fec50e44c58232044c94b449f80a24462248cbc3144d122e1ce83a716691226264848888ff069402481a288ef013c02581a681ff03fc97644738bde13542bc445185fe495c9b6443ba3120814080443781f60602217c049260510b602480a688334c8418d43cb86ea40ca1d6c37716b10e8e8a7844c8733289433c8b8682130814396810923660c7a1c0c72706221bea1a7d3fd0df50d365528ab486971a8414e84df244d09161a5865d0cce2872121c2450476090a1a5ca1f0ce6292211cc6610cde292a116c245048608e41168c9a869317b40bb4335866a0d2463c822f1d850d2611f822b18e90cd675d8c73046a3ada192c6b115f50c3e016801904110b768c4862e85b71aac133829c85971abc7ec42c985923d84791822f1a0d0b2649f8cb1048e3c0a15fceff047a3262159c119000d0aa6352892f123215fc91c42a18d8a525213ac6c92241097e38786790b0e1fb41b3874e84bb4ff418f42298c5e1bdc18f42178802187210ac41910f10846303934e841f5354a5941ff82320c7a0e4c2ff0632467c101812b006506fe7c78f6b07023ab20dbc443247906d617f8607284a4d1201ac0351b0a35ac1398d7c835b07141e040afa8da02bc0d68da902aa312a0d6c149027e30b20b8c0d10445055e35886b70a0d00160318004824f1d5c6234109881a107429e93e682031ad431840f38bb2) (ReplayFast.packedGroup 6 0x17c5824e138e6e384639f8b349c1b537c9e44b05a3a64e3a474c73715891ebe85887af2759122e4748aaf11d2122c57948e9960a0e744748ac49c17538c63d4b818d622452464c8c91701206602989608b6b20642da4e0986d20dc44f34ded8a2235726f3c371140537761888cb69ba7151406585170a2a080c0fe80329b97538c65b4dbf90d21a8a6decd03028e39fa6dbd1b92872069265cc5d9023a019465c92ab00a648326d9c68f1d9936a69fd90549b43035c0758f809b23070c81884bd1c3936160e181a29afb139c18f467d830210dc1878006802b005433e4c7b802a31ea646c0151919148600a85208a3f005428f4a2d802a28b2637c01518dd1fbe00a87ee94d3005453447f5802a1fd235fc0150d7d1f8600a87e08f5f00543d74109802a042216ec01505b906d600a81b484bb005412e443b802a10ea268c01509a1072600a81c881ff005407f4d77802a4a5a6aec01526dd131600a84c48abf00542af434f802a0d3a228c01508a109d600a82749aa700548364cb7802a32da6a8c0152961353600a8dec9a9700546de4d49802a4faa6a2c015231134fe00a94e696df00545b74d3d802a51da698c015280534be00a8f08909700544254d27802a504234cc0150d31349600a912c822b005408a4d23802a4ff2690c01527d9347e00a91c49a3b00549f34d1b802a4fda68cc0152795345e00a8e089a2b00548fc4d13802a431a687c0152381343600a90c499f700548bb4cb5802a44aa50fc01521c90bae00a82ea943b00547f1499d802a3f9206bc01501ad25be00a8fd2806700540194961802a3f324a8c0151f9d25161b089e6921b51141aa490b88022672409c8331026250247fc339298923f68d393a48f3305a43cc48f9890a213a252c7cf021e1292478c60f28d10e160b487cf23260e12467c6790cbe287a464c66d1439231e2429022918305a404a8196915b03ac28348a39f7a3ed42d78eb29137121498b4895815a4494025824291232dd49b98b8490fb005428f94b7006521be37d8869802a41223eec401164d1d861228a20871b0e340c14753802a0464a004729843a4e6a1d2c0f902610bf662c81591c69092e0a381431909082e102829e83bb1acc7ec40cd8d523f62065cd0f063d02f608e91830df2259a032c11d23061be42a0406385f6082c1d2832a80c321f418f40558b26043c5e1402582420c7a011c317285900860878da4802b092c27f806500aa092c010801506d24e9a00ac35d0596005463b87270ec21bbc932401586ca225401280150846226c1fe81dc80430bf4125805506ba02f406680cb0042232465a9007287a008c35686c110dd008e05e8015004649841044021817a018402a835d00c652243ee824b004200547999241282e52d447c8d0d024214e440d42fd80aa1cdc1b888ac8497092c9678f33118d092e02a8365114507761ae88f0819f0254141406584960154486889106ca3ccc460405f8baa206a02ac055128a4f5402ac8cf1aaa233c7fb872911fa033c47f850b10d2233c05e806500c6018402f80550b123ccc46081250e1e39247318c4b24aa0434437892307a649dc4058e2b073639843e5881703ba03841ee803b065a155c17e84cd03661d4c105905a8e53254439448cf86f202f2463c8c70e72233a394c0cf121602f42d285d106f21cbc935872892af1c443c94951817a24461bc8ff69217242c39c8910928b13fc96749418b12405243ec6f925550cd608e8966864f172c8d242ed866a1a3c0ad81450bca08ac62241919142360c0a4808e817b017c05e80cd12de06441768063064e1ff418b84a900c2252ca30813910fa08dca42490392960544a1648758f26169437892aa871f23bc7608c85045e3b220c8c1910d6221ec0c886b1122a0e3c030805f004200540908cfb250650b21c7c38f03a20644358887b09fe21d20c8c96f064e033405e806300be0bd43fe8903128a254418b8941095206444b08679129621f6030805f0272053462c4191819a25bc05e82f5019e242c032806300be21ec2d48db310fa252c0c880dc92a3018c02f896f019a02f417a82050ff925161c7896f05ae018c02f80cd017a0bd43fe832700c20c5ca30894a9207018c02f896f019a02f417a87fd064e033c1c7872d0d6a1adc18b84a912a2240c4a08d1505ae251433f8d1292a325bc193806300be033405e82f50ffa0c5c067838f12a20b5c48589571a2b4c5437887230a824f024a8c05f019a25bc05e82f500c612a40678d130cea198c33c890b12a24df44b04d1380c2017c665813b1cb915f61ad86f90af934462d6849c9a1f1be42a24d0d8b5604744b3926b122925be4b788ac842713341094cfb80c2017c61b8cf3988204fc6114b11823a32e24b7c73b071d255e39f8960925704744b389058df20c6a193c32712de0e3a47cc06500c2017c486892b12ae162c2188cf3028e39da193c8b5064d21be010801510f60482193cff7071e033406583c500ca018c06788c112220e8419387270e2224141b0886e91e3018402f8b11189e050c63f432780c6018467d83271ea50e3e1c788f891bb08fc655438f8e7223c427f88dc82231bec1c781109a173fcc34e4d099a12342c5f8867b1711342e3378663170934265118a4d0cc2294a1dec6f70de61be432b9359077933e6029915c99d31c94377862e9973)) (q (ReplayFast.packedGroup 6 0x1ad431686f71a1134c673f94c929b63854681814d1ddd34269a88d3082e704cc0b98134887747fc21d81010dee02d210ac6f9042906f630381bc925f1bbc736452f8e3e14ba3ffc7ff1a111c1e2cf8a7a8e071c0c497450f8e0e143a268c02909a1345e2058d169a4334846a6c83b1f611ca641d8f8a89bf184c394438d83860e32032c5d900c90fa61f484de8817182c2054c99810232620b2c08102c934fe6928d3e8ab70fb42ad434b86961a72554c2ff1551212e0438d4c81371bd4425403f807e026a414c6b32269134600d84d081cb03944144dd98d56376235fcddb0d7d0426779810888773bcc21d4d279a4e3fd2838d031026941b639b86caa0d753247335067851a1cba832c0512251418ea648133060a0c6a7e1c11d2331348641d8d209f7b1acc31643f787ee1bc432b4d059f7a3f0c22c8d049f4f3ea467284591f4d21b637c831310d94186855842780a2109a2bbc717088614442cc8576a0bf1bec855853528dd416e2028876a093144442c884d022e3572807c83b017a403c8c15047827639fa64ac0c7192940de8fd85191ab921b64368215860638e410a8d22a05f0e9c3e146eb824a1bac1964363a7720d8c56644058826101471c89610bcd151e29f85470a2a38e2815c5d51f0203ec0d2502783360a5a5d8c59d176140960db8c6b26953ec608e80bd12ce081c7d8409d8b46176408e806519123e0479c872f013a42a280fc369203d3c3e78782f7851e0bda811c03107de254280fc37113e91e9e1b487a6a03704cca64851725553ace10382109d0710fc6914bb18a3217a498c4ad58b1a164c5d84ab99cbe05246664a5f8b32467246ac413009e151a43fd0290fda2f42433ca5f10cd115622a887f11aa3a0a32fc70115a90db61cc871f1d662ae41b1836d0cbe27ca80ac6f706060c14808cd1524c93b362c98bc09d673b347594025806200bc00e82090049403e20984051a45402e565817996720e74584417782ee14640bc931c8b03301c1e981cb0b01402637c83050aed3fd618c83210232348a7f5c7531a460c6a7f3c1cb038e15e21b3d413142a0d9c5604fe586320c6c18785089afb0c0c6be4fe3a69a25427efc6e70c453f4e39b8ac0836f1c5c0db441b883634c256ac7030e0a2b52253d341094d3f3e2f488e89daf3b5c14c4fcda66211247dac0d504413ec610089609f1f107420680329f17176408e943500ca150428b8a1c96431adc87c477f8efe2c827b5c5f111d13d9e7cb845f19a93d8607d881c9ea30dbca284f4da17a180279cd0b91f013cce6cf86548aab17242aa4f2b8d620a6414d928f260d3ca639d8b5c9e4f35dc3294f2381f232ca77ac5d118f5380e3138ef48817102c7014f1781fa0482787c04b009e06a272cc607247a0f949984b1d881a2c72336c71f25dd18be68a862e8cd7140485243998cd60e64787867f0cda39621ccc3990d4e0e6478b9251040e080477f86070e3219ac38f91cf01fa52d278bcf0f0cfe19ac34191d09e270f4c65a86009e1f19ac322c73d0c89082e35a820a9e17034477bc0bf05e102c637786f70dea076407c813101a2071c0584b1d8c0e107474746cb8e7e4c9496b466b89fe0e6477b866b09e214143569463003e1c6493793450c0e014c36580d7163a4cc410e8e8e963b14442cb8b1c9def0b2c335839924de181c77b83e50d8a4a9a784c50509e24502781d1f327e61a7277fc01f1a2a351431546c78d8e4892306c22327e64cba058c60d044602c2365c7190d96087c3294ef78d5a499488d862c9deb14c437d4ed7a60e0a6a6f9ccd51be6053476b46338362011c31944fd943a182c34c41bd8c1606f2275c4fd09d6035a335c7370cd6503a766c65f1d992ebe2c68593175d3b4e39f92489d9b1cdc5b34115880a045275cc37106de2832759cb5b0cda2832756c031003a0822755c019015123264648eaa919f233c39b8eab949e19b45f948cf8e6e232632f867914a905de28c81768fff1ffc46787ff11913a9e17f83732966535c1a94ea58a26172c2e2c55501f6171272ace7d06ad35fe00f82eb1afe035a1ccce5509fe0e62751c6f50b7d3a8648c86c512aa52047ef4a95938e2a5404a8ba287331cdc1cc41298e320d4c1aa821f0252485a74ec4f505513a6628986fa9d1f25846a44e8d89de140c06b43b987720eec06b4e8b86362c0c5544e87a88a4872740c7370e7e285273ec2ff067204c407c831a9c73047c71c490d860e24341c9439987321a0c33b8a4e9cdb1bd4323858094cb21345324e658e5a1b82532c42314c92dee2ca8b7a8edf16343b74e6189aa152a72cc73717f9395670b8e538cf219c43224e4b81f60612720c307075e4b949844e39822e00ca719c5c90c0217b44b74e178e7a4272704c5eb093216fa5c4d44506b52df610e945a960703e41ab48f9908a509a41ec3b701ad146e28d8d5c8fab03ec0904709960a14bc5618e1717222e145818e2113562dd4384888516f91c2617d870902d2143484587d50fb220f440f860522e223e45c447d38f861f343e9908a8a5f382439b852e91d317444744e2b8b2e2992474c5970c0114be4748b051c2e14bc710c5d1103514be5bb8b870b2626b45bb87051c562034087852f08023882715c8570e4219e45124c5f8bd2317a710c2cb16e1386e2ea83d907a649844a981c309f2069423f91b89c2f) (q (ReplayFast.packedGroup 6 0x8bc22a485590ba1fcc42b882d10aa498c39e8a5090ab29247e48a3c8ecb032c3618f33081a10741c18e391a3a18a44b092ab0d1b247436140cb9e660e0c1bc83730d8639e48ff81330d1a184479986c3070639e41fb80cb10f21d943548eea81973ccc1bc86c3070639e48ff868d02da0dcc06585d10e5e1e5c29f822502661ff4375c64521f91a36114811f05b9032e3618f331cf20dcc8ff813306f24d2430880cd019518460b6870923a6001c5118ac316f2049472190c9047e08bc72e90931ca1032e36180cb0ba21cbc29fc6ab21f5145662c8329195d032e7998e790d860e0c1fb85d10e5e1aac06543f78df2145471c831e819739e436183f7023e174406543f79e660de473c934902da1b0c1b991ff02660e0c1ae8ef5006602b46bb83130df61bf486c872d0a7e160c1ea8c9707361ff42fe887d07ee10ac34687210c211a3642e88550fe61f2c40b84690d1a1bac1fe8a33145620fc51446eb8dd628f2346c9f107fa27a21fbc3f70d1a1952875c6450c23184487550d98d86241c775c6c30a721cba73ccf3306f21b0c1c183171dea081c1b98019026617443fb8e789c0f39d470381391dd139e60b68b05208a383c61dcc3b29163162707c4591cf2383c09c8eeaa08b39d4677813b1c0d36f66de815f0296316280fd309075e51141a84f339e663e6e71086c29e673ccc066911e9e671b0c788c6ab12293bf68038ef697372e5c5d685df17353a864248a3507a1391615d82f0951b2a3454e4e318b2a443a6dfc73d203d354e69190d89a6332ac651814b188934b671b8e4504ee34b2658ccb10c7218ec7cd4cb19e7e18dc7a448db91b632a431b8cb0993f0bf40ac81471c6218ec7134c118a0e13646a980c91b7d1b0e3258c111036327ca5986c3255e16ac3b38ea11dfa399436294c723b61ffc3fe8d3110c6454c93f913a9dfb304464f86c3255e52cc1738d7d21261d9c2d58efd0e120c0479987ff227244ea750c6c30ece16ac95794b320ca0c6480383210de61c248948ea124fe00742264c9f993e3c441ec80b307aa16ac3b388ff2859327e60882e705c6327c1b983790dba1d9c2d592c1062e41143b385ab0492526c77e8708993f304417182e70d4a44ac64f85ab024d327e64f87270492033437986ef0d4246dc7f251099e6a022c950886908165122608cc11221216ac3b392af02da3bbc88485ab18221d9c957816d1a0652cc6989141a9925072884cc110d853a1e32285c78b8e295a608cc11193e16ac3b38e87062e4116685942c9d0f304464f85ab2211327e1808379287a013c09080cd01f651d464f83968023004434e4d0b91fe3a1a161c2c304dd3046685904506e60c5c8a08201040a3044a23901907a9304642886a70c1230428a0c7670b5605b4698cd311a05304688a8c11111541168229109a256049a822cd0b0b553cd634e869f011a21a2685c3790e4e373c1bb86ef06f24e047888ef720fe47643558d0a9e230de41ec486390c644248b94efd8dba44cc8a0927f09aa113c51391429b07360c8224c97a12621941ea48dd91ba497c64b82351e21237679a88dd1df945660288f16a2a70c4c02880250849451e0288424a287443426a844f24de0092799c6dd0caa450c799910d0dde499401251438dba398432a48db8c72236a8a0c4b5083d44ee512873714450bf612582fca273340c7909455047e424c7c44d319a62385289ad03f20820f42698c13b1a6144c62128fdb26cd44be017801d02411e9e39e873715de1e9c5ee50438e7a1cdc54d4f7f8c0243ec81884d707aa3d6e8218506817341fc1e380c101713d567bf82351eaa11647ad512d857640c41e34ac78e7a2b1a895d06305fe3fe272ac2ff0e320d4c1db82ff0e323952890d14f200a152a6a8cd5107ce0804212511fa1f60f6288dc0fd1551445e51087391449444e028805306411e763e2879ca21f162c51f48b99172441626b8600a203250c3cf83d487070dcc46c83829fc71bd43788fe2812f367404b8eeea1fb28fc4fb90fd024a39e287eca3f0862294a87dc0f122b11fde18b85450fee1bc437a844d08924cc406a92c0a1f3321404b8c1ca1eb483c0d88047019543c639c8baca1d727245ed8a5715322bb45d4806f012a049460242158a76102410a4d1d86e634740038382a1d3483c0d88320a1cb12dc87c50d99c720c6a86bc125147d434e0928ae2a1972ecc0928ad09f27432c7c9507f81aa41fa7fcc3190636013c7fc50d18c8e0d5a63dc4111d6651ec9a4872d062e31ea867cf9b1e9218ec7d050cb99aa11647cb50c9a992483c62c50c7a4860814832d06506413bde1ec83d312a60aec77b50c586f2373a860c10f217f197485dc605178542de8d78d771a9142ce27d80a498f7080463d461d905a203430e86e70a5942b60458087053942a62c788fc8fbb0ff43ee4ef3840a3bcc9218319080e1054691443b83fa0972084c1091de6081421d91a3286a1074691430d861a098c68bc397129e10da205c40b143a345a850cc89080a07f403041019a2a040210ac21506351d262e8874896632cc439c8b3499f3422467c508b9a460c62840c0e521014226495883b081a349a843d21b241e06a2842c40d1a45420e82094df259541f62e4917299f34ef408e8cf9125541d637990089f631cdc59c4f8b8de6402421e8d229cdb116466c4d099de6) (ReplayFast.packedGroup 6 0xf548208379062e0c3c988904d10c6218432b914b0bfa40c442c8549099e134c26c915f030206ba267c507018205b420f8d0500b61524368841f08aa12444a584cf0fed06be20f816d208a06bc24846578e2e183c2b1865690c311cc0b68859083e2184225942d0f3a2c12430d03110b21c5c62f8181160a217642e942c88c7118c86a485d8b2a218442e48638eca1a9440d86e10bf61b14915857890c3164426790d5136921762c88a3890ab0804303851b9eca146c01944cf899e04ec0a68e27046a38a2267c4cf1ba208d46e644cfa8c2050411a8da4835f01bc0d787f718f2321c63f8c751902133c60447f7a8c2215409c8c5718a231146278c5b180a13343fb48558002309c61e8c311866133e26787f796321fc493946c38c1e21aa20dd2af019a0de4361816d06e6042420d85971afa215418f8305083e0f5464b904d0fed2156084841b0b2e35f41bc86c302da0dcc40cc41f07aa325c84f87f78ffa124422a441b8d860dcc084841b063e001c18283d5209a52fc23985f11eb5106e1bc86c306e61fdc6be841f02da0f5464b909f0ffa124420d8cef029239d23fbc31306f21b0c0b6838306e604248ff8f6b109a38ac6f68a6520aa33d411283e51b621ff487c941f05ba052470f46c389f21b0c3b2c6a525051b0e1b981090d860c7c00383050dee0f5482694bf0be222fc1e346c38d860f52375c03508ce2282308ca790c21038e6778f1f1f0a038c7b846c38d4a38846be909f021211cc1898863004a0e0c39786e10b9214147f894311a4a3ff442046118b222a12259c6f50dee1bbc30581bd063e36a43ac4459805e109222acee91f2233ba20dce7119d6050477242dda3a6288a10ac2c50b7105eea599007078d0426084803f0362483c03c807b2436001c00c80ed18060f52084c03f295a00fc084837902f60f642ea83211e1e3e020bdc10906ee00fc08c810906f20f642ea845902f61cbc148911e82f70de41e983d9200e21ec82890a31c3904260bd803f021242c42ea83d90b56047449581a9222621ec10a90508213033401f817b0b5604747c082dd1a9a042485c42dd807e05ec2d5811d0bb2068c7c0838306e6116443d82dd009a12cc4eb8cf520a20f546c2841b214e4da220dc5ab023a460c0038455237e218487f908d188d0b7608e85d9017a374c57e417b917a00fc3d7841b02f60b7401f83170c21106e01f841b0f5d1a3625b8fe0883700fc032876705ba52cc0bd84590706106c0b6868d0c2349d44ac90b888371acc20d417b85ba00fc2a0817b0c5221ea0bdc03f05ba150468494b308b217549d684d7217240c40bd81a48a83151420f83a919ea047403288190a8115d669c85751ac102c630380b085bb00fc3d78611007e3b9c01f861108b20e0c9d684d70a0e03ac7c0902b02320c5c16e45f795fa0c5c7c0417ba75a17542fb817b1efd184601f8b1108b21d9c3088fe10f5e0dcc25e816d1f021a3668191411ddd197e1b994d71ca9184601f8b110ece11649d684d70a0e05b407580f11a063ee47c080b31f122a9c24845458bb2176c20f453f823a107a22cc81b0baa00fe361803f0ba243d222ac3bd07ca217201fcf9b007d0fde362884f1c1a24620f1d32b0845032e36288f0812f435c4fb403f807e3ccc1bc8b04807f025c01f82010196078a0f4c737149d078e3618f33007e0c5c1bc8097040205b40f181e103ce07f41b9802d0266174439787f703d20fdc256913c87ef43ec254894b1c0e04e47078c5883d31b0c01f8f3306e60de404b82010ba21fdc0b683170a8a3f8c01681330dd500fe04b803f255e032e67a84b71fb100fe04b8031005a006c799838306f20b740b6803f019644343ce40cba21a49fa01fc0cd1e660de404b801b070600b416e816d0d8600c468e8eeb0b060dcc099835d019611342fe8d0500b600fc29f9100807f00c4226816d005a04cc87e86ab0cbe1c842178031089a00b409990fb07ee1a440f4885508aa307467f8c9b19ee329c66584a1007d115622c926881973ccc1bc809700360e0c01682dd02da1b0c0188d1d1dd614cc1b981330606075406581e90436193c16c842f0bfa341402d84550d5640c40b690fb182200d41ea80d9078e0df42a9c06f197e33dc66584cd21311156799837902da0dcc35583f7a1f600d44ed89cf13b2275409283fd1ce9032e361809706063ccc00d86130062347477581f301961ff414490fa81973ccc1b9809706f209940168133003602b487540979e660de41b980cb012e0fdc18b876502da1c248e98d0b15862de40928db518b2053471a43f78d863ccc1c1837906e647fc0998f8f0c21025e3618f3301960e0c04b8053062e258495580970196014c3b2868d0d56082204bc4550d863ccc065809727560dcc11291ff02660de43b2816d07f20d742e888b90ffa38c443c40978d863ccc1b98097003a047c18f86f30dee3f341de409788aa1b0c799838307ee47fc06583790eca05b41b98d2f006635dc1f283bd063e36c429e88b9012e537c74a86a2812f1ff4718809688ab1b0c799837323fe04cc06583790eca05b41fc835d0b0614ec346831f0aa60074026885d2756115443c485d8dee1bcc1de93311f6a3ac22a9c383063e21b41b991ff02660fe41bc835d0aa60ef4112885d10f343f442a865f0e4121763fe905108ab01bc87c40db81b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ffa3fbc7f70e6e4e2a431c86310da2efa495c73b17f123c697f873b14ea025459b48d38e723ca245cc8d327b20e7c1d08aa290fb1cec59648798d5244f4161869a90db0fec1ff8ba090c70ff41ff8b9290831724987415f9082057c55c42f185e203d2175ce7f05d63e7a430c96120b521763a0873b171d2156576812517b521067358ce1028e3e320afc14b02be313240cc81b239d0246048881902b2050c62648199c5a051c63e47f79c222e423e2c6a510821a6a3cec9b516162a145c98bb9219602540b48d288937126c752469f84de00422fbc15b02be3b62271c4e309b61a8a2f9cbdf179648144e645ef978e2bb461589c88bc7185479a90050da1160624a913c8adf258478b4553977a40a45f0451997522fd45fd90bb178d13a62008bc6899f24bc28d44b382ea0f1a07ac2fd01e90f1e1d9921c85e3236c64f8cb085d7050c7774025804a43a40d8920f00f60dcc00380c1017e03b46dd405b8d560a7a012c02500b60bc41ec94b310f60a4417543838aba0d5a178c05b004a0f4c1ec887b07060bac7ed8291200e44b2175c3d907060f4c15d80f105e10b8e7fa81fd04063faa144c2c70d45016e012805b07b104262cb8e2b2156299202dc05b004a04241e983b705121c6c17f820f296a52cc5548f171ff2009c1ab8a350c0e24bc1e385ef1a790a262e88e2b096605ee25b872e80b700941ec82eb099e31dc2e4817b040e042401285c307a60b2c171805b10aa0a2468f89528513009418d82070212170c2748121005e26741e980d307660a2424e91d90dde444202dc02505ce04242e1899d07a61bcc37b83011bf2254c83f805b0b0113ee182812e899f0bac173817b1d5a042401285c309d20f4c7f286f90de60c046fc907f12320a220bdc109004a0bac17383d305960b8c803831902f641fc37c86f30dee16046fc805b80b64442175c02507b2009417584cf04063f6c1428291122a0f4c27d943d225913ee18a802507a6048407d83972259133e01283d909f6009418d8305099e0aec17880bf025e229a27dc2eb0b860094084831509d23f940ee947510a113a62cb85d11e250bae01283d909d23f6c01281091aaa12cc863802502da107c17584911f2a3ba40ac8cee89d3009477e44cf804a0f4a259c5970ba20cd2222d0530cad0f1e17f8fe487630bfc78b8ff921a10bae18c822d0606424a172c44507790a2617382eb0896160202dcc5507da016c8068df880b724642494025819a016c012887b07060a247c0829321f50a26084802500b60e0c43d83cf0232414487d82e505124b2c2ea850709a640c42f992188707175489943358c0203c489982b789ae141a159ce15208e340a02dc05b004a0756353887a81c7410c81d405b804a042402d82b70a81016e01283c707aa4a0c2fe84cf00b640c42ea837302121aac2fb80e303aa51040d141d5822604646db40e3a06214642df84991eb5016e267837902da00941e38109066a17f494183830602038c2fb805b000e0acc2b1811310d1038e01280e31f020a5400340e3804a0dcc18b881904c6409c61a405b804a0f541d8810906fa40c41bc816d066a0dcc1e486ab0bee001c1598819022641548dc81d504da304416c803501c6030c06c84910966341402d8552899f1d941e343358a220cd2264d03728710f1e08480251f860e0c1b985d507aa18040e584d70bd212cc16e85690992141c06080eb078e3e048158301023235742b7914a8993072c43d8cfb0a0a4a3c19283b128720064a11902a896700941c1837906e61c2418083b11a4a347c075816d23a63e045c28b7520aa4dcc22a44ada37e0682239c7811351106e25d872e804b00943ef85d3004906be0d78c3a856f165c20f42a5892648ac34f405982823942012c02500b2036e355928280b3016401290fb00e717fc899402580e6009402c8373021222e439680db062e081c10290fb0dba2164809910881b718b492884b280e72144012c109004a0c5c152805906e6009481f83cf06f2042407880db0e124b2c90e8285056e01cc8b08a1f1d5a1b744c2914b0af1036e012805901e20dcc81f82dd09aa141c1738ead201a25548a5402580b20dcc0848025063e001c379830301b64022152c859083d036e37b80f109aa141c17386df0dba511c34e402580b2009420f853d117100961898059079e0de41b9810901e2036c26a85071c560b9c36f872f004a1724225900d0551036e16e87092596487415b9161143e15e205cc0db21a9016605c81dd00b20f520d7c4cf1371016605c841b062e0e0c1bc83730212410442c82cb1fb23f6c0b681af061e413423980590a9213ec27485fd095a34948af8185187601b42678ef11d923b3c7768e9300b60a9426444cf829a178a239c5d310b2180425e85f10bd2060442e44618c121a9c3fa42dda4fe1f14230879c8307457c0c141af8e12420c16e40b988360c5c08483d50172216435388512336404c82692831fe23fba05cc41b062e042442c837307aa0c441c18379035e07f410186ab0e5e133c94186570d5640c47f8847322c2465405c447388e63ff42bc84930ed5195e307851a899f0f548208765290214142788275260e43b469281c310ba1c220d7c41b062e042442c837307aa41041bc830f1d5a413443181af05bb0b748e984a916ea043c4d541af88363ab4084831106e6) (ReplayFast.packedGroup 6 0x23f2252c3bf06f60bbc291436d939a2eb454e8a4906da187a0f9c1f3094a172c40d41f380b20c7c25291cf004a172c28981f3099651c20f9d29d004a047c43085ed03e6086c4b7452396d230e49ed8f74894b0c7c0998cf1030a12949ff80250a46161c380873909fe171c5f48bf513922a6442a816903f23862380caad13222c5c5878a67160e27fc09281f90c3f02546954587964627345f68a4906da05a470c452380b204cc0c284a50a46154e3628919109e537c2bf86548a47191482187370e7a2fdc3bf8bdd15de07e40928e18894b01649ff802518f60c621e7c36d0e76284c5f08a7486db2fe49c48a9c86c719e43388a588487526c8c8826f01aa489202cc31f0e3a090c291855320c233c40868363004a04cc090912f0086016444281cf0ee243cc6078c111522160c5db8a7e80b322144988d7d044a0c641ae8025039e43cc2c186450ffa0f3c39e909d137a016451b4363863e1c7412185230aa608ba13bc73b14b508be1df8cf102660484273837b0086089413b8c3927b63c5479d8ccd1cbe08bc04b427784ee0dbc1b8836306da1c0213bc22506f60efc2528f151e76361c666822f121e510c13b94471ed1154e38e8243063e30ec291c11f10d23a62252c9371172129439b84012015129649b8867069a161c45c4243863e33c4086818504864ffc012831902660d742918121225e010c0288fff158e129228cce85150d129638e81cf21e6160c37d8603094a303c3ce8518894b073c4988a2f0e42129442b882d101a154c30f4523a7fe0c7c38e811f1812009451a80310b46047c879853510dd090e38e852327fe0094208824298bf0b447b14c5b82260bfc0fe8753196e0fcc7e84b6996d23182628c0c518a1148e35386090a45314604580bb018e032490a8c5088a3147c22849d18116274262bca030e822882222c6ab088931467fd89d1803e021c4e84c4789fe483a61dc60922b2090a604cc47241d274601a87fd294902ae05680ab00323022487c9d10e7e277a28ac36f28a5016648780590a2a339202cc22f00b12fc64be8a31012a277a5ebcefb195208ac6624ba19742001a5b4cc8b16d2322c5eb4be183f22d7a502c3fb0862364a33ec301072e253c33e42f780960bda04ec09d004924a669090890e5235341888e028e03283c5038a05141a3d4438088fc8e1b1c34106866312523a12213c42712be0c7a5ebc2d314e90b8635880c105c20b0476b84bb053526ce4d98bb2977b3acc74183bc945b1bdc5164baf977e2714571920517a52e7e13782491af92c56a6f8e88959f2b5c74d898a958f13fc0124a93844a4acc6634a918e162efc52689c517e22f4c571820d05f63a6c1b28a9310161f2c1974771961e2c2c2c48770946f28dc47e8ac6946f1cf456749c3816a0c640fe8d528e17270c56b870b15d1270e386870f17ad12965d7873d173e2ef45f08a9113862c5404a84a4945f1cf45178aa5146e23f452549d59bb627541214bcf840230ea5c1c6a71705126e7ae8f2128aa08ac8478f8883e747fc08f85c51842126c43481f2976f07e44decec11c86050464d49b388022e5a3ceca7f0f3a2f3c295881110622edc74b8e851365154e39e8553137a07e48148a82976f2edc4e24be39c86052464d4bb797c62c5c5498bb6981f025c51889df181e25f2623c5011ff530f6092820d1a5930ee6a29010979b02546b64bb782d2388a010c20d024a00824decbcd176e2e344de4c3588222142619c11f1bd915de8ff85768c6335dca3f44a582d21292275c4eb239d148e291863098632f3c2964bb9880225024dcd39725992246431889089d313a45d442eb93720baa58dc301000e2ee45d0477196362c1c5858b171322430458f475d8ee21d740004a978f2e0b72549d0d317a507ce34881f294ff29fc54b8a85217e2a4a615c50d042d3076189905e98234eec28c4c09817e05fa2bdc03301fe03e42bd4bb9a32a066c16d4ba19bb2012416d4b91a8c2374463c813b1c510ade300937b056d2e3e2068e3885570ab41558f4e8eeb05046d14523a156148a241c77509052e1613a869c8937126c71c4b79a8ba467a2b5c56b0c011396272876a86c71c7c1b145c58a26172c08e85c496eb1c1447e419383a2064a58cce2b25992c463628aab8c1e4d1a1d0cc7d027638b21cfc39f07422aaa10bc40125d2085a57cd161103a071c1c94af5962e2b8c3e18bd295ab2b540ad814518992b5663e81491c592b0e1a480d695731bcc2219008954f0e444a783c4954b2b549dd4aa38a7624fa550c49321ee1a6a53ccdff1cde04e47704a659bee336c0a68eda94932f7c0928af0934b15d475f82791b65267e6728ee1029a37fa22bc4571f4d234601888d082b3267c61781591ba9267e0a9814f18f9242e65b831c88cb267c48589a488af115c66d845f1f45115e232845719b9052e0ae814a927f44bc8a3413d927e04f40a781431b5504f66ea813d1c5928d608f88608297052c7164a2b9bfa3b7c0a68ce2943f185c2f149e98e822cd2265d27b0995275620e9084939f273c1d383a115e9273e550839f1561178e43485e301163cd2175c2eb1db2051473349b985d6052c0ae8e34930b3db478c82771b19254e20f82dc925f0354978468b8c7218dc7a545e390d21a5434580c70bc5234630a87c4869b23441a683a7154a2be2436cb650e76)) (q (ReplayFast.packedGroup 6 0x24643528553117e206c6108e8d10f62e7c2db83c680c32aac2ce86cf275a17c41b7403f83e64abc38f80250b8600fc04e8060807f00fc95787371476293c519832713f100fe0f992af0e3e086c957873701960094141859303f2017c17c8857105a3a5c01f840118c90be617c8f210e421674498428389fe172a065d2af0e6e1c7c01285c3004217bc0038cf10196164c0fc85ed05062b2a2f6cf1f080226dc04a8d6a8b27298c5408a87064f164c5ba40cb95ca2f044e38a951d9a1c143908857101a032c5c68bd48437009404e85c300c347fc2d1802100c20c0408f8a351aee09b43a3867d043638ca12fc4430b3a1dea108c4010c4907ce0f9871f004a02742e185a323fe018451a8021023e0c0c434826d0e8e1e7c96541f3a55e233c99c92af03e61cdc5278a3b064e28ca0f9c02526724abc38f873703e6097c76641f3a55e1cdc99c81f30422172e39e8bf684231c8442b882d0422172c5d341f3804a170c39b805f255e4ce43908857105a07cc406871f004235f40038225021a1fb42f6859d093517b62f68bd482cb34940b245efa55e1c7c0108301000e44bc21341d9825607622e0ccb30c010e4e1838b890725161e2188d968aef16345bd452f8c121a9c35086c72935132e39b8b46894b035481c43e39df62f5c64943cf843a0d6a1b7d0b112dd0cb64ae930923e60cb208dc5d9023606a21b6ceab24310d9e2ea9208865b4b8c1a8430986121f1a195c0ed053d0be62c9803e82cb34fc1ea406ba87e01a601291ce80b30dbc1b88a14807f1cf45e440218e6e146401092af00b2009439b806900d600fc0b282f915022e540fc859d0b263c8217cc0590e6e01a401f8165004a1cdc14182f8864f164c47e42f9931a2b4c02ac0550b261b8c47e42838e0a097e27f81de842323f43908fdd03e5077e39b92ef0b261dc20b2c73715ca2a544e38bc10e0a3b3439088570197043c3c4880d032e1f3c0b1889f17c901ae01092af00b201a4012873d0e6e47fc2cc8577119201ac5d18bab13622e9c5848a811d0a07e47e788e910b2311c4198b9d227e04342f28a4280d701ac56385991536272c4748e2b03f202543da8075227e2f8c6b4406b9c422fda034c0250e6e19145278a3313f21c147108a3b0b2623f458888c880b31cfc39b8ed31d0241b41b38a7703f21ed41bd8d64807f232434186790cfe14bc5888bf6804300fc37c82f90de60c0c182802100d2016412f81650266032c1ae832120ca33c403581df06ca2b5c4c58a6115922b443c281f90802050c71f41df92fa28c451c89df012e100404a8d3481970c9c06581330e724e0c1b6821105062b5c0ef8aed0a16202c3a28605192e25545744283865a26ec5cb8a8b147e26cc0fc8095021e0f3c408880b10621ef43e58625050608dc19543cf8a5a30c4373889b0aa90cb6196880b1d362ee44d7432d8f960cb2108c9b517262a1451c90cb042207e404a87cd1c7a34ac3dc88650e960a0c71b823518850db65df8bd3138a2bd43d18e9a81971ce49c18733074e2ebc2f78ad715922b44566850b08021bb44c1860508562ba435280ca864f2ab458b8b0b161e299c58389ff03f210040998701024a449471f41df959e2b420b2c3cf11e21cec0b289b916bd02ae2e485c080d72b8c1b28a4c80b30084265803f060a0c0c37b8059077e0dec9ed84a5187240542d587671f1901a6010803f060a0be459189cd175a2a7452d809500d602ac0344165877e30e46b391251e3102ae099836d19e202ac89283270b0d01ae01089cd175a2a7404a8a5b164600fc17c84cb00d32f7c5e5850b15e21c3c4b689cd14920d942f9810f1d36162440588150f96205c3a2877d0f22018c197855907c605840cb81df099a01a403581648997275401f422f87ee05b2010c03f255e08bc12f80210a460c140998737004a18bc498876f099619e42f6861f19e21e722f6c72110ae20342f6479d8c3e1d2c0d747718e7a2f2447e8c688997132c322462f8e7a13fc84e40218042148e39b851986e20da44fc40218606089418281330042043449885230e6e232428c40219262008439b88c90ede1c8442b882d101a07cc2f6c8fd13623a6c5cc45cb9d0a2a02010c73717822fcc5278bd5138e008457245239262073c70b92ef0e6e31a43b788fc84bf00fc11780250df20c0c82d422fa55e00fc18283030dee1bcc05691cf0f8a4fa41178b15123102b671091ce80b318bc012403f807e016412f8019063e03e42918025255e439c056836d09fe17b215fc2bf048e08c46564523863e4f6c1bd83bf01f230e472f8a49003202b44788d8684bf016401f8019015a0c7c08680f927fe009418c835d255e439c291825f2122429484780c11b75146639b876f0e42215c416880d03e6221443f41f3978a2f0428c8a3a80b347fc01fc059063e07cc2e58cf102660484028803f06da132c2f6c7390b8e2fd454c885509d207e471f4211976640bc568403fa68a084401f84a48b9707cc18f805919e204340998121008601449ff802506323acc1ae852304bf120c215873704bd132e3078919117e2e7a12fc9310ede17b430f825f1596132c572425f8b9619e412f88fd1731172e2e58bd48c3f26dc5ca8bb515a62f045438095024a19e469d45ed947627e452085cb824a3a42291c73712621dbc977873d0c8a31a484e84cb8cf2) (ReplayFast.packedGroup 6 0x7f407f82ff1ff2097c012912f14d24c6c3ea8aa90e320ec426785810ef60e5c2fc906683f70bfc824415382121c6417f861906ba183c47c86fb043e08740a991492066175408981190e1a1d4c62d84510d560fcc30f85d7016e1b341458d191fae06920a9c10906ba0bfc38c860f11f2087410f8703006a18640b88153223640ca0a9c60f0df60d744b08e990a2e02d408f81fb04de0c74485891903ae32245b482ef02da332c0a98dee82e30bfc37d820f0ade52d2084c35d021217540b883c3058107269fc856a821305c438d82ff0c320d740848fe510b2045c288884d10dd042617f86ab0392452405a840902110f0e38d82ff2966009475086c70cf20d4a0b8c1710baa1dfc160c703103105c63c2877f05fe1c0c01a861906ba02b43559149040607f40b886ef1e061e8c165891520fa3fe489781fb06a2442c1608ffb0786034c24e911123b208cc13b47a38e06473a056c77f05fe1c0c30c835d015a3f923cec04304591e1617f835d063509de13b8a128eff0d741e983b70cf200923b8c36b16c91dbe08b8c3285f31c6417c474ba4c2535a3a2c7ff0e3224643a2884e865b0ebc19687191c811d1e52c873b14211c0617f8701206605c40fe91488e8b400c91c4733940e0ffc501470185fe1c34380831d061e1ca6a13884923d60d5406881308e1b0bfc8a490330232044c87194268e071c54989470189ce05c60b894211606509a0b8c35506a605c41d246c7876e04b41a843458aba0d12349cb230e722c7a33ec30b1f8d19c61db83d28cb71bd437c88f88c4b183c36684d50cb5125e6d68b4e86932eb42008bca81671aa48c7849709c900d605983490c4a186400b80290412021c045839929663eec01a462586e2221a1a4c0590166186410794b32542257417f835d069218947f283d907a617541db92190d260bda312c61901660164a59820f0412079ca6b830f06ba009417f85d10b46484c3124349a966083c10481e729ae0c3c1ae802505fe484447c86f10ce2168c7f283d3069219e61da896e8ce31724312c5c106a217ce1da867085f34c6c07c9426816702cc1ae805924c21fea059cfdb0c4a0d748a4903305fe186402c80251b8a02cc38d859d20c21ebc9d081c88167452401282ff01661c642f982f91ff24c6c1aa821f0ce30edc4b740b3a2923a84930903305fe1aac9e28ff9290e0d441da8011050a02ca312c35d229207f4819804f10c2009402c440983fa10246a9410b8a3a042a1b6c08b010e0a6a17cc5d507b20f4c1b682f90e5d187e35583f31f0d072638d82ff063207f4819912f1ff2072442483568be70ebc48645d79ab61a8436694288b0304ac5bc91a089871f7459244958a0a0b0478444098bae160420484950516130a2f5c6f918dd045608a8b6e8bc714643ff45db8d52154e43d82da8a33183c1fb44e589ca1a6a0efc52305b618640ef85191036173c2ed8553119d146672981df85b6017c16d80cd013a077a1b6c5d52616429c14880b32465008e01181268507144c141436786ce0db41e044998c4a4eda1fecfa90c7a3d4a16dc0cd0c320b6a065c5c30196009216dc49907fa0b6a24cc3fd158e31a21fec3fd093219c433b86790be512661fe871f239e0ff438f802103ea1a9424c907d122a1cfc39b8b57259a48fc2c786c689330ff4352802126223ab483689150e3e4b344af84011b290ff61fe86790c8a009422987370c3d0ff639b8519004a00841fe85d10b46235424c81fd112e218224cc3fd0ba2009401085a311aa1cdc39e9311061e4a8456389cb2086025424c867d0efe06146a744999f9e46ac80d83170f4d0ff656381de84370c0413391950436253c017818083f750f46e483011a2d042628894170c2e0bfc361871b10b22134084811709fe178a02ac88503f6376437b801d0435008601092af00aa3b4a02cc73700b1015639b8055004201621b7c4010a59015602a802105b71cfc7d841fb85b637648ca917b25120dbc00c81c30302307c0fd85eb09323a8a02ac3fd00a917c60fc828087fb008438f85d11d020ff48e787370e7e17c41cc917320da29dc0fc88068ddb025489b40558e3e17c41cc802125ae015496643fd8e3e0ff433f8e128d07183c6a4467f89fe473a2f8c5f106e21cfc33f80211f6119fe39f871f004217c439b867f0e0a473c34186c789fe2cd2341c0210d4a19e448a90a9168d19fe0108fd28c4b537c6ad45f38e7e17ca30fc4ff144917ce38f8c5d09fe280a2f8c0211d010b0635280d105822e12010d4b3007e36fc010803f06ba4982010c03f06ba1c7c2e19007004117be302870c89ef198c27b45ed8ba251c2230cddb08c110ee00d843a8b970bfc83a458d838e16321c5c6a707150c2630983088b6f152438145818c2a1602094c30b0251164e05f8f2a86971aac1a5458d9cfa53122bbc72919710e2e06a89fa86df03a44254363802e314217cc72d05260be40d24327a4320a4c43d42f9835203eca1c4283a16217547048ac2843702dc0fd849c807f009439b92af007e13fc1b1821a807f00fc7888283158e52cc0efc71f0e7a4ec40ef42838e6e4abc56385ca84bb00bc089825c845f0e2c68f403fa96600fa0f9c57709fe16345ee403fa55e1c7c0f9803f003e183c11780cb1ca607cc01f801f0e3e4abc307822f01961cdc10dcbf70cfe293a065c60f109e))) (q (q (ReplayFast.packedGroup 6 0x12d439740ab814a0c5c08340a58872029411c805b008e02ac08382bf04f3006422c4107804a02ce43a837a81570094a64893f022e14f44008aa3127e14d429e8051021a0bbc023823907f21cbc25b8cf5056e089469788470ffa058c204941e814b016c21c802518ae02ac20f80a500a644c2052c93f083e011c01284d1000e08941df87fd05de0c7c37c86f7060a02cc1a58133020e223c05240ab804a0dec055831710e902ae012837b10ea10e402d8aa30a7a200402d853d29920c4c21c802506f61cbc364802505de14f408b8051008e0fe46d884b7134a33d415b903104f2089469785c5103a252c0b183c280b710e4196805b062e02ac1488133026a0c3c7ed9030852306c411c81ae815706c418b80250522342c8b094e5026604d447f81050916006418780bf01563f6c0538d591456268c4d685df13410a460d892b3004a10bc1648291250511ce1c882bb154d10be0d892b305de0b261678761035d016e196915500b508e62818681047219ec5f740a5891635644d4878114f1016e21c832d085e0b24003802506f61c8c052805b08e653740f583a30961016e00380251fb60c7c18281330962113c22680d50186007417a80a700b512c61df8457035e08e44334473804a0b2417787fd0a060c7c18282bf826606ba052c007004a122c1df82bf29ba089c11280c101a2006c016803102fe10ec05281af1ab211ca15fc025000e0efc24584b11fb620042fc82bf0ad7124453242c9a992483c2738225059217fc40085ff004a0bbc3fe85030a8711543ef84908a431ccc50642c9804a12c47ed8ba1100217e462b82bf89160efc3fe94cd05920afc42e87311669145e4778ee0857f0afc7d744b185de12c2281c239048a2942217c02506f61694196c439085e00941bd84d909de140c7ed81b1004a41c41964503836200941878133065913be95e85428657415c195807a89b30094222837a899b009454b84ee885f00941bd8317099a1364907912f089a0b7421744ef877e122c7d58fa51e3647c4670442f8e4a1bbc0128fdb09de1cb4281842f053d140ea2692de89df3f6c907842f066a263c88b44d9804a133c1bd44cd862e00941bd84cd099f241c3788792899b0bbc907912f09ce113411282dd09631ff462b443988721ab443d802506f610e442884b10e461694957820706220b2c8a644b1804a0dec21c86ad10a21c948d886f30dde080410283170e5e161c266943b096221e2266c02515f2011c228c025065911169ca831e88732144012837b255e0c5c43a86a70c120774445919107160762204c58b12f628a43c689d88787043436489790f1a285a13cc15b028a1794347827918090dde82b81a8865b50b45948c371202074467942e393ca049450442cf972206bc254894b049a08dc09c8c44853702e44c489a7134230f44bf428b999e3e4a0ecc4d90da103fe378865a81630b3c61640359e7e13347a240118022376c008803501fe02c447640ff86d62272058c035002222741bb837112910046058801106ba03fc3038699229103fe01a80ff03b2102207fc0b100221c6ca59820f004a110c07f910329ae4a2a07fc0b100220bfca5a876f06ba4d9417180fe81630d74058801122920726819804f039107661ae80110e361c9a0e4c20103b21a620b8d18b21360a6a058c0b100221c6c01a835d0e4e1022058c01106ba0f0a008c0110e3202c430382ff02e24d149378053040214841ae918507d20c6a058c03501624d84204417181620d7400887190e4e473a094c12905a240b2094c9db05aa292a058d4b5004a083ca59801105fe0d7417c821f01621d2c5e7850309de20f409440b180220d7417f94b505f2087401280b10226072468a8850816300441ae82ff296a0be410e8719039202c40b841c986ba00446e7803503920dc422841c9806a0d740088dcf18d9004600881c90efe4fc421c41c985160044196843927e20722196c35d0022452417f90330226009475086710cf21e0a0e4c01103aa0d748a482ff2066044c394871503910a2e1b8864480230a2c27f87a300220a2c3c2856b088a08041ae849d0d5a140c1e983b7075e40640588b8480230d74222856b0d4e1274100930b07a60cb41da901900210a2e1ae8445093a15ac2c09311004a175c267839905161cdc39f87970a2d0a2e98893ab0e6e1cfc14544cf888a15ac1ae849d0e061e142c085d7004a4c4489787670b5606c422684cf0add175e222856b0f0a08045c788508b0f1ab448a458183ba1112267c36b099e2d94a398b4e8adf288c5298a3f17e238c42c3456b86ba4522145c28b16cd145e5a38b6716a2266c59a9325140a2ce2267cde716651276102914888a3293c39b8a4c888b1dfc21cc03506ba0fcc204ceb9149a0dac5af43f385fe1c543809033022e1ca48a443b1a3e650841c841d98dea182c38d8d1b03b200ca18ec12b058229a411142c18e3619f2145c73f1c261b2c5a884311b31042e185810a84df104443b425f8e72293a0fdd0f11751072601a8c6c802318240084153a03a40a2084c7d7275618aa056c1e11e0500d630c80ad0052005c1ae80350e06452421c8208815b0bfc30c835d0212054c0569149206604640e481fd0889072681984c50232044c8a482ff1d5a438c98d85d50e3207243f740ad82a604241ae80ad03f603fe8a482032066) (ReplayFast.packedGroup 6 0x1cc0038215063e0c14099887b0df21c44198817b04420ae491180c101aa0afc28342b9863e0c1410a8007004a1ff415c82bf897a3e0215cc133057108869e282ee82f7009418f8007066217541de83030df21c4488e928f02f6088491180d508920074a118f8084431ff424882210513278c9fa422199b639a40a08eda82f7424c2b98a2682ab023c012837b00aa01cc0038215063e21ec245833104420554a55823f02f5055618f83bd2006055211fc2891e3a3df411f8ce485130f0c66182471e190556012800709160c7c37b86f9042a1c449e282ef02aa537c144922284430094003848b063e0ef437c8711223a4a3c1109223018244347c0801d015108862ea831f042a289c2b981558ffa15aa06dc3110e220e041a68fe3258203542a5408f811e0c44012837b00aa1c4406d854b01aa4b0431240db80aa00941bd8711011e0c447f18cbc811f023c012837b00e621d2052c0d52445023e0398055011e48bc1de831e811f015404783bd1b3e01cc0478305057e0154012837b02660c0c1228155014a036c0128007019a0bbc19687fd044203048ab40db81b60afa196c3bf057312440d78a65126e278c3398a58848b1c441148e5909a2088416380d51d624b820aac2bf00e601540478025000e122c2c183050df20ef4801855502aa2174052c6f707ed023e18f8073804a0dec02a8313062e53241a582bf241e046408e8711014a0ddc37d902319424d24122807329be21ec01282c5077e398422b893711724f1435483ff2372297422a8335011e0504450407380e60cb2122c0250e2221ec90780a5058a0ae424583bf29be483c01293c50d9209141c2817b078709041268c90870b3b2c72b814119850dde37a84c5018e488a15cc2b901e24a42052c025069a131405289d0869b1bec8119330858b537c55382c525950d2e907831700aa00941bd834b0052005c01380c7024208848778539118a27421a5c317062600941bd80550e220afc1a591ff023e18c21a5c7111afa44bc886895119790cd6771845f18fd0cb6012928305230bbc96f80f105210afe012837b21de015214dc0d52169016e012885d16610156012805500b601f418b80b386c6029606380bb1f761a2417a405b80aa009c099801700f2007c0d7802506f6015400b807900b60c5c0528539118a0d8a052c055002e01e402d892d018a17447a6405b804e04cc00f8017024206ba02ac05500be016a02ac0550eca016a02ac05500b610e4052932b057e015418b80a5004a13bc1bd40a580aa0294685831703621142052c055062e0c4402d8439004a0dec0598723014a014c85581e3223102962d283a303620094052832d05360c3a196c025077e0b2c24581b1256604cc14d931102f62994167846520b205fc6ac429b8bfe45ca059c05500b610e4059829b05934cac15fcb8126d102ce02a83171906015418b81b1004a016c21c82cb152e122c1df80b322c204d405f9307057e356448040b389160efc05942bf9f4a363c232405580b6388402a40a5877e115c43388b9069a24dc21883ff0cc23eca02ac64b00b61d9402a805b087213e43cb895280ab016c0528055000e0c7c14a8025060a04cc1df848b00b645cc2ff80b2852b1ac482b807b05d20a7a0aacaaf15e62c9c4ca8385165502ce0aa93de80ab016c052928f00b602948b985ff014a016c7ed80b308720154907893f004a0a52059c0a51702016a052c0a50872016c059829b89f2107a059c025053602ca0aacad902aa04fc626429b814a016c21c829b056f447429f429b814a10e4012805b154624fc29e932b19ea08940bd8047056d029602d805f004a05ec02d80a5004a0dec15f887522aa0c7c6be82cb03d61ed41828133000e00943fe9059288e458c14d42bf804a0dec05287230872016c189805f0d9200943c984f90f6a05ec273822509f2009490787fd057e122c1df9447130a119428b81d109862cb215fd059103a221421b40a5804a0dec22280a5017a016c88e843929920afc50c89e71436124409285891ce10afe02d8439014a02f4012837b0d92046410a911d057e537c95d82270f3e4b2c060848b099a02a46b18c5f16510afe02d80a50baa085488e82b7866a1ff214ac8f70999029626c802502f610e402d82cb004a0deca64920f099e35f411283130ffa416419a85c901e210dc83c881d014905ee501873b144902ae18881fd01561c8c9e78dca81574f3c2a0405b80b610e4055802506f605ec2a2872f0a8a21d420f84c1035105ee2a2811d02f6107a055c05b087202ac18b887b052a21ec7c084bd15f90a562ea8295035109ce48184a88157009410a80ab04e6001c18f830502661e5c2584273a78a09ca148c0d502ad09ce0558239042a02f4012837b0626532454b8723074609cca6f879f044a30a422b88b9126e0ffc22a4273847202f410a85d5004a0bbc3fe8542815708549e280aa842b483c82b807b06ee001c18f80bf0b9e12b2055c02505de02ac18f830503d604cc3fe821513a502ae01282ef29920dec36482150ffa0894a6f879f1852089c06880c103da531c43d80ab0e46529c35486a30b7a482a122c9bd1ede09cc7be42159442279c5018a1b048a0b5486140ab804a0deca6482ef0e4a1bc488b87fd29be08541128c29014b13342458ad480b710e402d80a500a602ac898841e820f)) (q (ReplayFast.packedGroup 6 0x1c40068ca3001e392409c90a51bc5003e0068ca3001e378c0a88f43090201c403d400f801a328c0388842801b019c0a6815b0db6378c7a180f9001a003c2b2824502620be40698475089d003e006806702b63d0c06f8f45029a378c36d8f3f006a05dc00780371ff2149429d8f3d1e5a00ec0e38f3b1d3e02040d980f901c2015c90e831903ea026483b8c0723b235bc138893d031a42ba04cc3dd007602040d980e100ae019c79782a701ca1fac3b487e520f64f1c2018433086a15242a785510266247c191837f075500de0e380d1006a3d140d980e100ae0c640c48f3b1d3e02042ea83d3034a425479783cd2101003e0bb806702b63d0c06f8035001a3d140d9814d1bc61b6c07c80e100ae122c098871b0a9215749fc80371ade021c0248d45010e3cfc18c81e51102440c1478cb71e4a3cbc79e8f2d001e0a8a01bc0f902624fe42ae871b1d3e3d140708037031a3a7c18c8099003e3d1a04cc1e50fde32dc1fa8f3d01323d020bbc06702b63d0c06f8035001a3d140d9814d1bc61b6c07c80e100ae01c404481c122c251142fa854900ba35bc03f817703124b8c8ef85ad1e4a178415790ed1e91017604485cd033601741dc848f085905dea22855d22c203e403380370a921c6c0448f3f0632079402784fd196e440c79e8f2d04e230fc89140d98fde0c62006c2ff0019003e83d9122801b00346b786f300ce056c7a180df1e8a06cc0a68de30db603e4070848b207a4584a648245018a3cec74f85491e7e00d40c6800f02ee0364229806f1e5a3fa47a085af060200944f789fd073a282a06cce9f1e8a036479e80511a460f6c1f384331e821fa42d787f90919036674f8f3b006e01fc7a280570132448c06c8f40801f3cfc0338315001e3cf479683dd08661fc43ad822d1005003e37b86f30a764562006c6f70de6019c0ad8f4301be3d140d9814d1bc61b6c07c80e100ae01c402481f1038e070474f82ff2992091400680a7062a3c5c18091970a7616642cd8f2d0e11003601a8f3f0a92020479d8049010e01c40c4819f001a07bc01983db001e10cc83d87eb054e0ad47978f4923c20a1c1e982f2801f114c79690b909720f3a006cf3f01023c9449e905d19be1db4007800d20f61edc12d843304e242e479640d9a0f6337c3f58f25056a03620f8c2ff0915037e76284911945036634b8f4880e303bc651805701d635bc01b807f1d8a03c479780bf0176056c36d814d09163d0c6f183a501f215242b285611e7e00d47a281b301b201c43a887550fce039406f912308663cec7928f3d07b60d140f88051006503660778ca31d8a056c7a186db017e05346f183a50aca159c07c848b08a63cb4028853b27ba1a34090407181b220e403844918db605342b08f231bc5122e7628ca30db6053482a8de28317062c635448985a607e41b2820d08e71ea474244658bb204746e94439887221b222cca5308721dc222ad0570ff91146353930a886f00942ce93ad09ae10da222c37324c110e65ff80250e7213fc5fd4437804a12cc2808164885f00949c64409860211ca1fbc943062e0b3a1ebc5bb09b902661ef84a109121f8c04c43cfa51e40c21d8c85125410ebe4ae826d060e3c1c1d783b106e60f3c6e443af8c1e1c646dc83071e0e0ebc1b98ea70df6267448643cf8c120dcca598699203d0f1e012885d078d072e0e58d0e878f00442a68a02878700949c84393840a4aba1c5c37500a90e161d387c887031c54306839286631c449b0833086ef1eac3dd433180aa1c9a094c12906610d2e37c86f1079d0cd64698bf686632d7450682d314e106664c58a6103322b22196c4d310a2221491242eda3b21b8215fc02506f5057679b815d049a08f4798415d998608dc652414f858e16e474a8333077901e638d857c808b06e4022915505d9011602282bf02ba053c12082370372075c77c833d065901168aa807502ba01e40778ffb214a01141c082ed06620e6430d822914990afe03a915502ba053c03c834b211e437c15f833d066a0cc41c0837705d90e067d281511bed0dde1cc82310c362144526434ba2aa3dec0a88de9037303bc852415d829e01e41bd83d5029e01e41bd8025211e437c18f9155057e036c2e58ab90371053e03c834b02ba053c1a683d701da3fec02191551bf50d36008851527b50d2e8aa8f8d02a205146f88e5f01de210a19acf4f02a2379203cd1550e4a39ec38a807901b619ac15f43319e3605446ef432d9bbe04e471e42ed9f5605446ff407980f601e490780bf003204bc15fc2bf027205146fd42bf9b56054473542b99d9608dc76342458aca04ca0bec17d078d088666b85af18cd08560a28149190905ee88a838b0491055622187170eb1037e06f82a282371cec50140db826604d400c8c1a817b42ac213407d81a201f2055d42d186e02ac4128151188102ae61b86591845029605282d705a629b2052ca8305a22d0a047cad5282901f605f82f480e70bb446e4055804a0dec02a871100e6023c03e89290c0e036c122844480fb01cc012837b011e01f402a80a5017a01f438883110236014c055820921c6079c1a6411b92ce1bd406d40bda30602f48ff8303077a0f94019804d02350296012837b00aa029430780da814b01cc012837b00aa1c4418f86f90dee0ef40aa83e526620294224415582aa023c012837b00aa) (ReplayFast.packedGroup 6 0x3fe10794b305fe0dcca5a876f12c2078407f41818586090a0b9d01725ce1e520a3c3af03bd044657d89ab0b2226d205cd4370c5901de0ee86ad0c1201dca1b917c814f02e4053866481df25f40cf83e280ef13fc01281470d5a376c28286090c564abc45f84ff113203bc452844f18ee17542e485d10bfe17ec25f9433084201dc8708111062e02ac24a820b243a2342088d2af21c247ac02a86090d5a18ac8098185016e14bc1c692e3267e186436983810ece507c2ba9415073205cc6808cc9030101de0a384ff0d5a18243158c770ba24cfc809919b0b9214bca1985ff0baa22fc44c80ef0e5601dc9718185071a02dc088871d1e060d4203bc6ad0a0a31dc2ff860909fe1cac31585d50ba203bc0c9801100ee51d43b38df28327051c35686090c5631dc2e494330a0a175425f8c990bfe229427f872b0ba214bc2fd86e11bb609d40d5889901de113c7e5834d00ee1d9c7a18f9d1f3e3e5c7bb885319a906067df839482e72a344df8b9b012a34e460c8d97042635c20a3c32d0dba46420a1c3b307a903be077917d040a0cb4a0c40ef8c122b1ca1f82011bb60c0430482070a361a64356862b09fe03bc550921d103a4a0c7f340ef8d5a1cbc2e4887b25c618242e8862b20262a840c081c5250615e2068c6a505da526a05fd44b1131029e21c8a3f0862288a04bcd250721010e0878c2a806f53240b9400f806e39ec1a6801106ba00942ce800f06360c8418285cb1b8a10f42e180af1a4604bc1018c0707b1003e02180371cf60d34012859d001e0d740538dc5062a025c09340a79cf60d34012800f09fe13cc01085c6808700dc73d834d004a1674007801106ba0dc41b288cd0086029c18c86f90de60c0c55c94a7146a07ba053c0371cf60d34012859d00220dc41b288cd0086003c1ae8dc5226a0c5404b81e51b79025e008835d01f23fe489f85ec80870094008835d06360c841828f8b157237149598203015e3034119403780220d7401b906300860c846e288a68087003c05f80d101de004404b836515ae064c5688e9b1016205c0538583006e010c1ae84e70332051c0a181e303de3714125823b18e907be3ce912883c700441ae909310ca0f420ccc01115a2142c00785b715e20d742ab85590bba177c2158adb077a17240cc4097814e160c0c980bf001e03bc02180d100220d744fb8a3f012e296c51c870f0a163a6c902880b0bba177c40b8a450ab2172421583bd0636066618c89810a11029e0c980bf001e004407780d1014e27dc51f8a5b147248142ee85df148a172430040a7806e0d740089063004a03bc05f83650332498477980a715c619d41754199801e02fc06880ef00220d9456b819315a23a6c40a8791021e2b34578835d20c6066427c81e2833303440088a610f6a2b240cc8095028634e20c9c03706ba004483180250b46064c08f8c09024d079611d824f1a61010e05f8037004a010c00880ef15e213fc0f140ef8022148a021c0bf006e00441ae836906ca116438588ab004a2a4c38e804301de064e48285e681df168c08f8a35181200c4879908b03ce0052021c0bf06ca0da40078a5b006e0d740089063004a28fc04b80d11472142c0878e9b0b12481440585dd0bbe205c52285590b9210ac07789810242444c39c80a70086120a077cdb50c763692068c0d106d20d944be40d18022262c1b88974817f00dc1ae807b9fee009201bc00f00220d741a68ff70e561b0439387110b061bc437e803706c20d944bb8a09141e281c17181ef1d3610c428587a4806f004401b807b00de0dac55a8ab3130e2b0455d80ef1d3610c4408880b0fe6205c23594910a1e0fec2ee8ab7231e2ac203dc9ed12ea27cc4f589f913ca3a6c218810f1016205440b87912922143c0c985dd108227ba01bc0110a9a279a007c01106ba07c41a68ff7001e15340f7400f86ba07c41a68ff7001e030401b90e11cf60044068813500f61c9c388844f05fa21ec54980bf01de0dac4f9866705e21b644fa40ef93ca19bc55d40bf86ba0d841b28a0f0cce0bc436c8a10806f07c41a6835d2985003e008807b03e20d341ae8e7b1fee1cac3608727001e1c4422786f30de217f42ea872f006e02240f280bf01e203bc2828da1044e0f1c07d8119063208cc11683c105124f446a8845683cb00442ea807b06ba07c41a68ff70e561c9c397803722c2022473d86c1001e1c4422786f301ae05d412281a910b607941e390310d6608e417e41e586ba004436f81e5044e08cc0f7828908ad09161ae819b063500de0d2847f01d600da007c5d5078a0efc9d781750e5e003c6c841f186ba0f4c1ec82bb216201ec2ea801101e2349406b8e1b1dee070c0d282930e5d01ee03d80d301aa03244b7802480f701ec27880d501a6030c008835d069a39ec49781350e4e1bcc38882f5044e08cc43d83190636013c0f8822d954e0a3435392a083e300441ae8289012101ee06a80c901a625bc061807a83df00444a28a0283cb447463b841e83c71ce405341c1841a00320cfc9bb086226aa0c6c2ff063d00e601c840883130d74395834c82ef078c98f415183620caa072c5d30baa0082070cd492445037e1ec8e4507a5029e576836514ad026600694af219d01c615c8ee080af00dc20d803b89aa00dc43d80a6806f12f40ab91b8806b12d42e8841e801f0c94397400d9d8a)))) (q (q (q (ReplayFast.packedGroup 6 0x73498494c9034502169d685ab001e13b45ed85d5010a52d40d18aed02c60e9c3e9408581d642c42ea810d0092066c09480a907a6352c1b980370399020e5ed837d0baa06a4086812907aa0f4c078835d0106021418b880b29661f2c8178aec810717540d493ad0bda14cc041815b8546141a0a3c4f3004904a61cd811917b62594012809d001e021440587cb0f8617cc5764119a75a1674012411387aa03c42f690fb20620b7c1418326810b2f6c4918bc6810740c490c408185fe0dcc38d874b1d1501fe03f873f010a044c094811900fe1a9404181df028e0044a59820f06e652d4040872e825301dc0894083822601dc041411380fe1cdc089411980fe1cdc44281138e7a25a2041c07f0e6e2532040c08101061754725926125423aa2052c1f5255d021603f873711f501fe10d815b025223cc08c815b043601fc47185a5111a044c459807721de23ac214827d26ba3a1203fc15b04360294040807f021e065c3c3878b101e0464042902122e2239c74d870711c9056e089828102b61cec457415b80fe020c168819502b609fa0cac1d10149056e05287bf0f1e020403f8194827f01dc12540a584360294439873b1105044e09f80a504360204042807f022624e444188fb1e22249428681d10b69044e10d811300ee1cec96188f2822704fc10d815b034e1cec10d8081010a01fc47581130349069e355821b0e763f6447041a584363c44471415b8e76239a09fc13f043641f49618968827f1cec10d812920fa23ca094c21b2585046610d8118814b086c052811991ea1cec4b84113a2e210048d640a5a78a086c43d81130d52029408c859f0716106208cc87b0aee056c08c813f01ce04a487782dd284600748a5413f814a3e02094c5d5220a22b208cc119083d044e10d80a51e72086c27982c30b5202941e5887b0baa01fc0418113034e00048b08129027e1a446bd413f80fe020c09f86911af104fe10d852711c61cec4924129810a01fc6cd813f1a6d044e8dc8afd03fe1bcc98a40a58226029408e887b02321aa420f41198c5239ec1c594c2814b047443d85d50226421c08c819b02b604a405281a522660bba094c8af0e762232052c07f10361a9c052812900de0ffc60941a5810a01fc0418d810d2235d20adc8df0e76244a08cc5d5034a52b408c91b8822713cc2d485d50cd6046408991b9034a1804882815b038a0f5c2dd83f5035a42f4180877682b7021403f8d9b1abe056c60b42818e7622ea10dc07b043509f603f80830be1086e4b8821b0d4a0da210dc21b116e25c4454807f01061cbc2e8892106d61efc39c828112c607e403b8946843709f478886ab12420dac3ec828511ae3f6c9858917010a01fc10d8ba10c0618240fa894708024c5a142c27d010201fc041837d070e0e241cd82fb11964c2c1b99149296a392c1e89077050a35021b5c081010a207c8b8930b126909f69e288a9116e07544a385d500fe020c0fc881b12c60b4c33a827d0f760274066882f1242084448b43698e72258a1b0d361087213fc01291d686b3009c01789c3061d0c9618082c486170ed441e425b87ca4c9a062c69d16e61a8205ac8590a22505c30a861705fe1b0c05a86ab022e38e412d90050176031406390ad10e2325490a83170bea467a10ad41f042a0c92160c51d0616193c16041bf803e021c0458089037e362c458434d882a101c68d84430c0e0a8428d4345a70616dc5ef423599da3d5c11a8f82865b309c1188c2486575394300432598b2056c71a43218cc64ada18acfcb03d61d3a17ec75d08c61d7a0a1cf0b02850bce200935b06dd019639d8b4a807b019401e883b03fa10120f9c73d0e6e07ca11cc375262a08e2178c1a920ae06ba14bd4df052d07061b281c085db081418c42ad841a0032105c20b040a1152116c5a704590aae10682e28457056c0a28c4e82933b9463f81491c5d076e0ed822b1d860904764422b846208ac76741db9d763adc11b8ec0833b0dd498a859f00a9063e7178c7f0276375a0b5c053220503de396819c807b20ec232401380223e7c2a480890116021c75a8f731b3a004c73f833d06723d747d581db007a0d6470a403d80223e7c2a480131cfe022c7b9833d06720aac04493ef010e367419183171eba3c8424d87b32375004e0438d9d01163dcc0448eb500223e7c191921f0ee641a40098e15007a0cdc7d593ef055a46ec18b8f20807b022475a921f0ef2413c0458f731eba433418b849a80270c8c0448eb5243e1de4827877301ee02347e280871b3a022c7b980111f3e063c01e816b27de0cdc7ae80131d5e0f841ef86351f823fb47dc42eb8ba210142a342e38cc60b440fc8472801b2a4c00642c3823a21d215cce7b071508ee11d8dce856b1d0412542af86ea0fca0e4c1c90c0e1a62153c5a32141025e783809685231b7c14842a38b92382212ec02704b90a863098b7c852b00a421d400b8d9a002a147c04921650a1e07c85c084eb19cc236425b8c1e287a127c4530c21092e3a3824580f61a12121c075015501ee1bc807a84770dd49be82399cf6015208dca25004a046a116c3750fb60152113c5e302d9084e5c3802510f907c687183832205034606892ae83df06c414a41e59a8632ba05fc2a1017d078e78581348357101c903419f991e29620ccc2d305aa28520c9c1af0672267a0c2c29b1235) (ReplayFast.packedGroup 6 0x183c30482a504f2351c8ff401b805a006c99f840b0849012600d88d907ca0bfc225844910420874288856d263610941ba81b500d100ee46c82ff006632dc015c0510daa4fa2009c013006200bc17f802b07de007485b83f118de1e5a00bc1b1241e4fa2009c0d906ea0bfc886914b0076012c00b8013043e35cc2b685710c9201a47328600802f0bfc2b285630c8e35ca009c057221a03648a5816509aa192c01d804b00920dd439680131b5e035a009ce2b0052022c00b8087003e004c094820900ee20a42834057a296059426a805720a6035a02bc0d9221a452c01d92a905fe04b46b9864724220dd403482cb0551012626a837505fe00940ab836d01ae04b46b9821d0c8e146c101817f00924fa2025c02501b2192c88683750522012c0448087003e3eec85680b5062e0684941801305fa0442025c02522964aa4025930d05de087c4aa404b804a00ec06c914b0c9644340b2837505fe02d4025941727c6158c2b4856d069600cc6b994790406087c5d282f5226613e407288630292023c1158fb7253e33aa025c0250522452c88684d505fe184c3238d73025604b40198d0d1a26080c0c280a1053900ee01280d9229644340b28c95066e0ce401d82bb05ea0a4436e8cb5276e4a0c7fe403b82ca13540128c95077203648a5910d05fe00ec02b804b038601cc0518175005a184c9089438814700940ab817080e713540b2804b0fc2009464a805701b2452c1ba8309006603ec9f4404b81b2059401d84d5004a32541dc914b221a012c03983170ea60c242ea945680e7042c601404b80ae03640128c950672452c325910d05fe01cc18b8a2d0ac6012a039c0d90146059426a8025192a0ee406c803b02fe0ce419b914b0c9644341ba82ff00961dbc273807280af03640b2803b09aa009464a83b906720cdc32583750036015c051807302ff055c14f4073a03201cc0c8890e81470cdc1ba802512860176740827680af009406c83370672192c1ba83170096015c1cc83f704ed015e1cd819280970ce4055403b89aa009464a83b905fe015c0e1803b0032012c0ff817e8077443402b81c300ba13540128c950772452c1ba82ff007612ec25793e9099200b40ba80a3030505d628d86070411015e0128c950672452c325910d05fe015c0ba81950092195a0cac2ff06ea192c012910d0672015c0ba8c95021600cc02593e882eb137c8a54057a296443426a86430ac6015c02480aa82cb03641ba850500d104a6375824e81b30364954914b221a04a40128c9505820bfc10e86470c9e00cc4358fd515510366954914b221a04a40128c9505820bfc98d856d01b20094629412985fe467c094835282c731c45b5415b8e762bba0a3c7390079042639d803c817702ec06382f48203169445e403d82b62fb49b08a4702122dfc49d8add06ca051c5ac8163151e05945f3803d041a1be437986f7060a0c0c180800d294e2c4c1df8311073a04043a18be482cb056c11d8bec807b058c5478add148e0d940a38b59007a537c95992bb05321ac49bb403d948e2b745f3820d06ca051c5ac803d16260efc1ce874117d63d4c3318174807b058c5478a4715ba0d945f3820d001a051c5ac815b17da04245bf893b15f206545f28165177608b417582a7007a0c320cac163151e291c56e8be7041a056c5f6810916fe468c2d0820504162f448478125188a39441238e3682c72b745238365028e2d640ad8bed02c608ec5f3820d05c605d603b8be482e707f410e82652469056e38f873d16ae056c5f58be503be0dcca59820f02e64984547417384e23ab4950820903ce1a9406680c4821304245f68453004a1cfc5ac41098476291c037810908a600940b1410982122a3c0b98a4717ce19bc229936115ba08340f781e4821304245f28a4717ce19bc0fc8e85106a1eb40ba8add0022095416883ac82eb0d9431f417397ce04245f2860502e605d4547417382e61ac435b8beb04ea2e720bacbe702122f943028a470cde05cc0ba8beb0d5e11b45ce41759d0a20d43d681f905a6003c12a4109948e01bc22986a70c6639ec5238be70cde114c5e8810924cd05ce2ca858b17da39ec5e84165948e06540b2817503f22a3c5bf8fdb173a39ec5e8833102e62f9a0cad3790336065420084f91739066e0b28a470cc64dfa0cad37902ca16845e8850b033614a44088831032a498c5f3419b82ca16842c48bd0832b1c4474e417587922d5c52393790a4a18640ca8b7f07fe19ec0ba89c116fe01bc88e841f1e3e06c46774195a6f2065420084f5173906562d08bd10b5243bc5f386050cc6204c3104175948e0ffc33d817526b6160c1ff94c082eb19ec877917917ce2b74302820d06be188441a87ad00de094a0b2c3c916ad058e9bc8b58828f291c191816317da43140a3820d17cd058e19181df17ca056e03b90da828f0de4862800c802b0fb4046846f0956051c028825b104600549574147895651ba094c56d0c9d044e6578cf70c7a341a041c083163e02a685880250966021628084ed02c9020e9d680a9004a30042ce84f3010a020a054c5d5022604a40868f81034603ac054411386fa051c08940a98bda4eb42cb837d02c6051c054945902b5058e6008147010602142f6903081530df490c80eb1802051c1b38f11010b03ac9d690b10baa16ac2768085163e34941ea8d3f02ea)) (q (ReplayFast.packedGroup 6 0x5c2ce8002802f004c03b871b06e61ebc27c8021041e0204288910280271114008839900ee07cc39086fd29660bfc1b994d7061e509a002c851080e004c00f84151a361c64303800505424abc0eb91850c523bfc08280fd114d001638c92af03ae101c009801f082a346c8c2834d0c0e11c400b800511f1004e009801b0c0e1c6421f864d108a376c50e92ae8037181c38c8653254e137c10f843f0c0e194c20786a71bb6464405c80e10a3e15fa00bc10501fa02ba009d2af0022181ca2d81d719b2087c15087190d4e376c42880b90356038468a810501fa399c09d8df48017067c0cc8a7705ae2782001c003004a4d843fb4003800617fc40d801306ea01a2001c01306ea009400b800b00060b72009c0270016006c0088003051640cc011811d002622d42d54013a29240cc027800b0022000c00d828b1aaa00a4947801280531c6c17f81f08047008c013c0110036002c001828b0d4e4a0a011c00300164524008801b20660a2c2ff9283004622d40094023809e0bfc00880770db245cc7f290e3013238ac17c8360802705b4009401b83624522009cf951cda3e62005c00b0006009401387190026006c19e923c8037181c38c82ff230a40cc17f90ab093a004429a91591a4e236464a8fbb037d004e0138719008e000c17f80110542006c8558029003e0c64009890b06b2471a00dc02b004e305400182a10e32002c17f833d28b60fac01a801b004500d6013800300160cf4a2d83eb006a05bc37a871905fe00ee0b5831e806b009c001800b067a1954a2d83eb005630541508719008e0bfc01286dd0036008c3fe8695217201cc0948d828057009c60a806880533e6466c845d1f3e05bc18d4027804e4d840344027804e01dc15b800b00ee0bfc551893f0a7a13e414383a919ea1c6c009402780ee002c17f9033068242ac013931f063d009e0059033067a0d049b0800305fe21648559445004e460c2ec847702ed009e01385d10f621802013d445008e42ac012853722e6006c27c802129c6449421c8131014e4164077401b80a605da009d0ab1c72127a005c01305fe006c38c800b21560c7c0238051194214ec10a4023a156009465d93e9093e4c9c71c86b72159002e00d871900260bfc005918303fe42ac650400b803e006c38c801300160dd4011802702da494430386b31839009e028801b00260bfc9a2893f022e14d485b401b80260bfc00d80270a760c7a013c01b0026002c17f831f06ea16ac38d82ff093e07749ee401b8026002c1ba804700060bfc012801b192a0cec01384d100521d9c95780470ffe127c1594029991a01440554027805249740134029804a325437a831f00a2045c43740279d321bec1f4831e8037000c009800b06ea0bfc1918023004e0d6c03c86ef003601fc02382d9004a00a43b380b300561d4c1f392af0ffe3d74a2a8fab1f82340c73f8f211f8a0ac403681bb19ce131c825402b927e3ef4a3a4029804a14f4014816706c500a60238b8f0ffe085200dc0290062006c03590e5264d009e011800b05fe0cfc0138223005200c40f6801b0a6a1bea013c00b00460cfc00982ff018e08648558e39255e451a011c18d0027002c1ba802500261c6c38c8023239e009c16485aa804f1ffc0238214804718a40058317008e02ac005837500261c6c48e85aa80270bfc01386270df6009c0128035192a011c005801306ea00ac04d85ab0ece008a01ac013004e18a431382ff015a0d6a015c2010c4e014c17f840d00560d6c8f580c712c20d3a015c20105fe32544b086fa804f0bfc8e3805321564394211401380a60bfc00991190026000c013805305420822013c013004e0bfc0fe8b211b95009e029802907522c84104401385fe004c35f91848027189c001945b043e19443148013011602340648077224d004e10082ff196e404c314810680170bfc012800b0e324c6c1aa8c95063222d410e87190022011c00182ff000a004c13c81c90ece16ac7b38f9e80270bfc58e835880170bfc009835506a247cc702805323d6030406a82c70016526c8714013916a0bfc18c82ff10920d5c38d8047024e229c29d85aa80170bb40ab80350e5d000e024803b00260f9495482ff004a000c0058c95196e00cc028831e8017004c1f2802505fe4aa4005803b0092009c02b844b00060d6c1aa864706ea21ac0158ddd1bb6471a015c3e508960094650805127d1009e00183e525520bfc012912100a600aa001c3e500164aa417f8025004e006402580032756035406984a506b60d5432383751d1e13ac210404b80160f9495482ff004a012c02bc0d5094a111c484404b87ca4f8c01382ff0896181c82482788093004c1f292a905fe012ca0480490ada505a025c6f50026002c1f292a905fe0094025800327560124252864f0c0e4f4ca71837509f2473a025c565002600ec095804b07ca112c30382ff0dea193c02392a9004a015c8bc86070dea02d40b5807380e638e49f440739f76274202bd17905fe00948a391c727d1012e1f292a905fe00940649005196e01448bc93e88077004c1f2803b0c26452a024c00301a604c201dc02907ca0bfc01d844b08921b0c00d403b8052030c06984db08c21fd43548cf48017002c30b804904da138a005c8d907ca4aa4012803b0032496c0258aa127c63a3c001800b220d012e92d801907ca) (ReplayFast.packedGroup 6 0x4c2c01e93c5170213fc0218077014e0b9ca4084f9260a13c42828171083e0f541c681cb0d2e1b140c186611145004600880a2814f0044053405180220142041c0110105061600883448307004421c4181802207ea0bfc011289d05f6008834882f3004434941778022125a0bac01109d105c6008889082df004497e416b802229220b3c01118910596008896482af00444b94151802225b20a4c01117b5051e0088b00825b004459b412b80222ea2094c01112f9046e00889c8822f0044343411380222afa088c01114b5042e0088a988213004453a410780222a72082c01116d903fe0088c0081fb00445d640ef80222c8a065c01117bd03160088af0817f00445e5408b80222c7a02cc01115d9008e0088998804300444e640178cc2010a009c5130079004639e80170026004439b805f17ed005e0ea80138046005c00980590d4e18241c980cd004208048e683af06e61a7c1da83d280b313fc02c40138e6e004a03cc0d5011500fe1688abc8027008c9578201007e376c02c807700f221849d980230726225400b8b83255e004c38f873d18d2410c97791d51396025408781c1062e0002011c05909fe008a039c60f0931008e0088e16802f004400b862f00b1005e02c840f0d4e183c0d58451018a481c1c992af00e609ac6ed803f040200cc38f80130046005c05f817d12dd02fe0328ddb0d4e06ac10082ef06f6348c019831b046603ec848881c80471b1405f8059081e005c065802281cb0dcc00240ada04a07840db40a1805a0064017831c80f313cc02c40138022004c0f440538b3a02b42ea80a1275a10dc18b84f3034646e4029403f840e4aba009c0770c89004603c8013002200fa068d1af0d05004e0098f1100f1004e03c8013007f4f1416d401381ca004c42b882d0732034403c803f042207d49e28020807f00fc0688c6881cb19b401fc03f0e3e4b341cc801310ae20b407281f5007e084439f80d11f61039603c80d1251e008201fc0d1007e01e41738c9c81c32ec401e40d19fb601e603c80d103be1864a59820f1d5a082495081e70d4a033444280c480f301e482140d98b7e00f203cc0d103be004c42b880d105a186439b873d12d652cca5a820f048a07d4756810d1d0a2ff40668683175603fc03c8bc881af52cc1b982ff07a2535c18783511e1617d2068c05909fe4732064c323139e05e2063cbc5041a28ea011c6a729360344135802281872d6c39d8bf281670fec02140af8b0a010a056c59d0f5d029e5fc892b16be009439c84ff17e9028e191800f055a10e2018c031052902862ce8a7a813700b470540998e820236007808d169a02649b08ab5141208ec01a820d001a13fc1c540598006016204ccdc3169d025e9be8034811b1ce45a8408b84d6025a043c2ff041e52cc1b990e3263501fe37a85ea80e71a9c304808680b31cdc02c802500ee472a02cc73f00e60b6c012871f00b20dec9e28cf880b3009402c804300e60094014858f00fe19dc2ed88fd1f6101fe37f8705158101ce0128ed280cb1a9c0c5806480d30114768403d807a0424034814700be2d5201ec02500e616a445e803d09fe01fa044c6670085021e062818104d20922039c07300d2175401e873910362fa202ac00300a902061ff804280f310047ef836e80d301e403485a9117a020427f806880f301cc034803d0e7213fc5f44069804a2d5c0128087007a01e40348089001e00940018043010e01bc084899700522adc1ff8591021e5304408881510621df49b8816114de04947ed86ab1692107c2cf815119d501a62d28068810f01cc01e8077270a021c03b891101010226012803d0e76282a043c077004a020601e807f82124dd203cc73b16a501ce39b803c80db355c3078dc080d730d40014065a9be355a02dd0571f01015e39d80288087015c02d8d55004a010c198806c80b70ae402b4043808601dc02d40438086174c03940438426046c331800f004a000c302806500d62dc459a8ac510ba0aac53e907d007a21ec5c089ad00862dda035c2130236198c00780250006181402b87390e760f0c5928aaf041a01e44998321105620d403387cb106e1eb41c284f704a22bcc0398731059a01ac2e8841f0fba17ec11a40798236009403281f914d641f45958b8110f600a4021899480e70194397406d97161cec597406ba6c20c92034c7250e561c4c1c5406580ca01a401289e880d31ce4032c6a50785015e02b8213085e000c0ef8e1280af01dc5824053a12e06b2028ca5b03f22fe2025c8db0225012639d8a3a808f1ce45b3403597b2019403d84390e6e2f62015c68b07f900a69698035168a00ac01481f501ca2002014c035168a011c559801310ae20b403b8b3f0052523c5a04047806a2d1401586b100ee2cfc1918552806b01dc59f80291682281c331802b0d6239ec59d907d055e2d1c59e8ab31a86177c10681251ebe5394728402b80ee4e7c5a28a6d167e00a45a08a07168e003c33181f91d0a20ac41a87cb106e1eb427f8b2700062acc10683850c8217bc95c825115ee2cec215845d059a0c0416582c50b3e107c7aa4029804e132c5a240278c1e213c48c86c521de373c4ad92dd29be0ccc23a855a80474c34370401b8e762f2200bc077000600141b991cc8027004c27f800280274734009837307a60edc1da87fb12de000a009c4450026))) (q (q (ReplayFast.packedGroup 6 0x17402f8077014e014402b80af025a0424011803b02ee142c04a8401016a060c302866327721e8205ac84f09fe121425380e8815f1cec028c05f00ba041c01080fd012a02fc08282d100ee029c028817d0dda371c3dd86e7007605dc407852909fe02ba044c1ad1035010e0df80890085028e05191ce815713ec57c406b860201aa03cc0ab239e00940a1830111b201e2055cac70077044c05540158fb6005405380b5004a044a00ac8590fb600ec7158015062e078201dc0f3007602d407c853b037a50fa07cd34301e71f6c8e780b5004900ee0798319007602d43ed82be81e738ac20e803b228a03e42068d450de614441a740b589fe1f6c3a480b50022473a05ac8590b3200ec288815480d7253c4138396807701ac38d80b50a22000c01d8599023e45e488194b3014e000c2cc9179022503ae028810680771c6c05a851105fe000c01d8a5e81d300a40bf80b30a51039e2ea8183035a03a4073805d0a1a18143318171042d03a62e9816e81cf1744966406da9be1c5c307806d0d421b3c3668c55244502a605485d51031037e4a7839701f6209a06ec01103ba004430486a70ed61cbc2e881ad1a22010400881d5112a006489780c3000103660d6872e80830e4c008c0cd0302004478880a7039e00440208067835a2002020c1830c0a006461592ee80233a1c0538183008200440fc810b0d76041a020c00f039e029c0c1804100ce00cc0c1819301c5019e302810b00b23c14742404181ae0dcc1da81d91f4100460c181cf014e24cc41a87c10f5a20ac3e5801901b2059407f80dd0082016431e8011034a06ac060808b00ce0b3418a84a9062e3c0206ec0250be6035a06cc00f014e1aec08380fd05a60304067820d0042031404e94b3296a0dcc0be91671f29010608580590bde092a009c00f01c602c400985e709e609bc0ca8041014e34cc0fc83171a55030e02080b0810b0ebc0d6881b004a170c0a1808480f301e44b740ab80ee029a023c7cb205e1ce40a4404181c602540c040338e72031200fced50282398a00cc0251222007c54f802509fe00944888019021e02c200cc10d00be17547c0803306f2175400c810d1f024f1443d84bd15fa415c08c90b9034651140d780410452029a020c041008e04e463f861b18e5011e621861b189d0106086814d0276063c30d8e24803304342fe804707aa3e042ea81a3038a441443d90dd0082006407590b11a7e02ac0da803d2889011e7c080eb0baa44140d181c5278a42c41858d25008e13cc07391b9003206d401e81370155011e3d788bd057d00ce1ec872f01d20a4c06f401f821a21642e88025296a32242d1832b0485007600a89570065005600e8015082610740b64015803e10440128003001e0dec00a401f814e007400f86751d0d007e0238f11003a092c279812b08de11ec23e80a700660fe485c810b03f2030c00f811a81870d0c04a88090f82033c166824d01ba438c605404782da007627f801c803f007c08a900f008e0a847f1401d80ee029c0e580c300b9005600e8014818701dc019850509e2030c7b581990a31030e3528d7e808f047407940338066104427f81cf0202011c19a8101018619a412f40c38e822d6a023c0c30e82197408080468187040406c80c316c5036639d8bfd0187198c125404d839e4c5438a804d13e62b9c33a8ade809b0134334866315c10136125865d13e100ce0198101009a026c49381bb17fa1cec5b1409b81120734125404d80ee013400b81cd0321013606181cb124d00ce0c187ff0112073409f401d8d82165c29d8075114e01340c1809b0032007409987190065026e360801f0b2e14ec03a88a7009a060c6cf80d90206029c0db85310ba2049c27c842301360fac09990b7068e516a093c075114e5114093809b206204c2081c077082e2c74838404d8d82022400b81cd027e029a019c5970a7601d436088a7288a367c29880d900661074026946b014e074c0e581288067007c01981030df6181c05389d7036e13e4093c4b903a6068408d40d9805a0a840994015801e01d40f0801519aa077c7cb8d9f024e15c44744015801e01d40f0801f0ba2070c0e88cd109aa0f946cf906f201a21644268511024e15c407c857b002a208406c8cd322c208820f0c00f00ea33640f085f71f3d0786007807519b23b6429d814d1be9045e2298116808711a402141df88be010a0e8c45b008501be0378042839b19bc02141cb8cf6010a0e4c5910085070e2338042837f10c402141bb8d02010a0dbc673008506d62d683c0807b17a401e41ad8b9200f203fc07f0abd06ae0078320833b1c8c0ce41a78b460baa0d2c00f0709018e0078062833f003c3e440c1801e094203cc0c100f101960328b828337006412e41998e8a05b20cac28f0f69064e334848882f750640bd40a3814651f20c8c8c3149d063627f864a83170e3c0d7818b029a04e462182311889062e19682470ee9044e8e7818b0d4a4c2c089418b8cfe010c1fc83ff1631044e0898e212599044e29286a50cfe1864001805d044e062c0c18d4309f2107c7ac820d0225062e362884f0c1e2464a6f92f509f215fa089cb61022505c608792fe8147028c0b886b110f645cc1708fdb045e4c120b8c0a31fb6099c2c940a382e20eec17480a300724d8a0b8c6b110f645cc17080a3078a0c1c68f40a38d62) (ReplayFast.packedGroup 6 0x8402b4025808a313200bc0170d79008e31c82312462224c08b40199bfe09346174013804a000c1df400f80023fdc0098021003e000c3258289001e01bc00c89370396336200cc0010026007c0108003051201bc007864b003201dc102823b05de2974959886719820704169803e8027004c010c07b0001004e000801f00260efc7fb80028027004c00fd3610001004e0008d55002604f406d815927c1004ea6480130b52192c04840138026057c0a580688033530c000401383123e32008c04500e1003673d80008007000473d8001003200441808003004a2be4009838b01ea08ec007800d003e312c668863b006a04944f9401f83be007a00cc00100421c4c1c5943d241e000400180210e260e2c00c8025064a08cc07880388043000400c8021047250f2010c001062e1c9a00cc0010572401a009c001057200046aa800106020c64a1e804f004a000c19288d900261c44227844d27560354069802f154e20741d8828d183e1cba009d14f0746152c97980d31ec23c9a008d20f0362001a002c7930003001400091ce800b38840024001804a13fc0028025186a0054000801300a20042009cf11000900060108001000a0274012801909e63c4427f80b10026003c00280150e72038c0c0817900b223040238786802700140128f11013a13fc00080150b4617441958e870e72004c0a4812500b10086002809d004a23640d3802d00420214136806a8043001446c81a7060200841534001800a005401285a30ba20cac0b58f110001008613180df00cd0006002809d0042009427980fd0032003c61a87b5020e03ac04a80011a560c5c6994005804600ec019802500a6041c05f811105a6003c00286690cea060c053840f01fa006402f80c500820614065816b12461624408880b102a1ef43e5877d02c2091c11e80cf065e008417d80a901dd017e0728024800b014c05f80050196017c088803b0066041c0118019124620443a686d6800b00140308053004600ec3698011019a03f408880c503060834019810705a601940ea889501ba00849998bcc80c3008c0198053017e00640028025008201b405380eb05e6033407e405f80c6008c012805f00c2001402080530222003c01d8033020e0b4c369816b00f201cc18b906a80f3006401140739bde078c6da406380a60014011802500be018402080cb02ae2ef405f9349063e53240b5858908f639fa030c05f0d72014c00280c5022200cc083803b03060834a4d8257014a0b4c060837704f5017e0298005018a044401981070076029c02f81930305017e029803301d6029c05f8023004a00640668060800b008c1b994b3004a00cc01d86d300be4ccc031800504020ebc7f994472935018e019803b0da6017c9998023296a0434a5981f500a602fc01280a7019a0374030c06d05e603f202fc02306e6014c088800f007600cc08382d31ef1010605692ae806700ec3698e87019a008c012803b006652cca5a820f03ea08140fe810d014e19d4020805302ae03f417986e70a1a142c5e180cb0b0600f403f40338066010602980be806700ec06686d3030200ec0198205014e19d40fa8023004a00ec369801900820bcc39c806c806700ec019803b0e72017c06680bf01fa008c65d80a702fa054401d8675004a09c400c93c50c3a018401087cd00da0bcc1b7821703ee202c40a86e920421f443c88b1b0d5603bc06c8063206a05a48b885b3032e0e2424381b301261d8a036c50d0a16038406540618dc61b9410b405f80761b4c020802280a71ce401dc053007501762c48153107d014e56380228077033401d40518cbe52ca01dd2ef0046006402f803b1246052201dc023007601b403c808b00a2060c085824b003204ac07f816500a601640d287cd03aa1e2408d88c100b9014e01180530049017e0288183004600ec036824b004a03fc0b2880b0f96017c03c808b034a0164029d4b3296a0dcc10780530142048202fc8150f22202c40b902100a2008c01d806d001e03fc0958149154a017402f92eb107e121402c81d50c121a9c44a84e506e6030c6c4405d835a0962028c023007601b4007802501fe017440580610f9603840a48085011640bc028405da5de008c012805d0c0e00640b2852d0a560fe49a48aa50d3202b2030c023004a00ec977805d00da04ac07f880b102a408440b879100be16c424292af00c205ec0a48aa5075e20fc02c406d9976010201dc03b00460044053801901fe04ac977802500ba003c1b7880b0f9601b40708149010a022c817805901ae1634043406d814e00ec085824b03f205d409592ef00460064008802500ba0dbc40888310c461b8c40a87911016205c07f805f00c20524552883f0aae0164091808680c3042c00c807900c2022c460811a80bf042c00c85dd0bbe020c0a4811b00f22304045403b804600440958019014e4bbc01280ff278a046c02e836f10164084033805f0292110c38b81650d5600ec039806d0d9e1b348a8405f8bbe4bac2d984850c1e05a405b808a80bb142c28680e1029100ee107803a80a3039402c403b85fe03440b986568047473c01180a3259a3f6c0b780510e764b5403b80a70076206c04493c501ce4bfc27f884f02d2059c463405180464b347ed816f00ee029c01d80a3028e206c04493c501ce4bfc27f884f02d205fc46340238596)) (q (ReplayFast.packedGroup 6 0x42fc03f40138496002c00f8013002a0c0402380a500320e6c1c88261004602540dc8007017a0f340138de1065200ba011c00b002a0c0400c839b07220984023824b0122008a00cc015003e011c1258019004602b403e80a901e2344a011c4a901861ff200cc0470602007c00c808d214a007683980068033002c1c8804504c202540384015803e092c005806d0036005400c9057008a3754061829703b50056007801f003601b4056807d016e005467e8e73211e437c15e8dff1bca38040118dde802b01f4007801f003601b40068087026a023a009c00d000a007c0338061005200cc03c812500ba162400a8087035a01b400d832b1cd5002e025801d002a004c39d800a80270194009801f003a000c043800d0075007600f804b00da006c00e4013803e00340258065002600cc0008087009a0124006803900f1012e009800f003e0194006808700a602ec01d804d007a012609280410b1237aca648e5a80830014045403d801a012432e8669147900ee6f78f89299239740a28ece8027003c00280650026013c01d802900f2162401e801700160004043805f0cd23e2201ec739002500ee3a08012804f391c6d38e5d018608c471d401d8496019400c80451baa030c75e8ecb04823b8200cc23f018600646f4401b803a009a009c01f002600540ad8013001a00cc0028015001a021c032824b008e032401c81250056162400d4039801a318a015ce7f1cb608dc7274015800a00340148079003e00cc00080470192092c2c48067010e217c0344013800a0034007808700a6015c036824b002a00a4030806700f201a400980b9041a16247d694c71e9d00560078057002a00761cf93cc802b00140078057049601940368015003a030c05f8de8803b003c0438057049601940368015018637ec6f480b10199005604380a100ea08fa002c03d0056241c03a80050106005405194c9003a0852015c6f10009009e05c8066801f003c05a401380261aec31a86b9003e019c3528d43031a13fc31a806f00aa012a009c6bb0e7600ac01d80b300ee00cc00a8029001e192c1918013000600e404f80af03921a9402080271fc202ac039810f1bf500e600a8029064618d41068039010201bc0e48ceb019e32aa01cc015007200a201dc64b0646004c001824b013602e401d402b8e760c8c35d86350d7213fc125820d019601b405c8059033e1f34416802b1706089403589931d0a018a015c6350d723d4c015866300d6013ca6c91908197092c1918301008e029410686350d72032c331863700d6013c8c8807929b2049472640cb9ca2049406540cf91120892066c0770b1207240278a88807301bc01c40cb801a01e202ac4d50926112c1f8869a801f015400740ab8156003a05ac0b5001d02ce059800e8193342c00740c583d6003a042c085001d030e18b800e8183007c1de82e5087e00ca05fc02901621e6a05ec1d713b902ee39c800a81630b440584021838e00840364051815a019468980f700a102c616a824a814f01f4058402f82b6019a016c02f005a26da03fc0bb014e2b2a02ac07f00a902ae189849e8103024c0408098811311e40444021804202aa05dc0210191000611d8000817300840b140b7804202ea05ac2390001002e010800a8167067400040b180424e72057c0210a4102b6010829a80fb008403e40a980421022053c021139d02960108af8814721d400040a199d2000204fc02113c5027601084e08133008449b40978042219a04ac0212549024e01088b88123008496f408d80424eba045c02125a502268008000810f16a400040858e460002041c715000101fe389800080f700844c3407980420232014c021005101ce010897680db00841df406b80422d72034c02116c5019e0108abc80cb00841774063804229ca030c02116d5017e0108b6680b3008457f4057a70e0002029d37d000101469e781a90e5e027c828404f8b420002024c0011cf6025a023c021003e0c92004c0210011010e1258739002d00fe0108098807b1694000403380aa003a00bc021142a003c00b8a3b002a00fc02a4017800200f400f8033149e005c51985250802010c0208589008d010e0008033149e00f400b801f147628cc200804126fa295430289f90086280417d9357008f16845204043804200040218033149e00f400b801f147628cc200804126fa295430289f906021d5c57c80bd084e1c4c1f28a41024a1e8473b863b1c9d010e0008021003e27e401e8017006628ec5278a330802009c1808af91ce2049473d8a40804f00841df80268083008400180130392107c013c2891f49005e000803d1466160c2cf85a90b4a290451d80b31282204441887f3100a005c52780770d4e182412584a30086121452a869b0e22481c72c8dcf233602e4883814e802f00840008a15002e295401382b4806700840198a14807b008450a803d007f13fc15a403d8002008401e8a3b003e003c2e981c90716000c009859f05123f6c39786af2956002c7bd403d8002003c00a84f3071500ee0378ce480730724670402f804200b401785490052003c02a874109fe2f2201ac0010d6a003c02a82050b5246c2019c077056900be01080290092008401492d10042000400783750052167c017873b004200040148ad30b4243bc0018bc50f322c32017c0010b3e06b401e8600805b) (q (ReplayFast.packedGroup 4 0x40018301008e001c0528009002601ec039800d010e01e400281250055004e021800b021a000400383010012000c023801f0025000602180190016007c00d8041021e0274086801f001a00042ea8097006e19a417840198022002c00680b5000a021400c8ce1029a3b7200cc005008a3b7200bc01f0041005600f806d011a0072008c0430e820042009c0a50029004600f8013002e006c008801f001604340328031212601f403689590032008c17b8187074204e40a680248047007c0c5819b025d006603e905701da437c02881a08023007c00d806d003200440ae4019803e002c0868019063e08fc06283bd0c96030422080888033007c00092b2802f000c005810d0026011c00f8301014a001c0048015810e016c1394009803e0024054401380160104087873b1395001600280290b1201e2005c0130e72009c00b801900160054009801f00060c0402380a5001a021c01a8bd517e62b943348022804f004c00c80150016003400f8301014a011c00180871fb600fc00280170cea008c5758ad31596162485f4023800a049473f8e510b12031a00cc01500a6000a00ac00f0026002c00a800d0032162401f4019800a4f14016401580163f6c0068035010e000400f806d002600546fd8fab2992013439a803c802b001404980970132) (ReplayFast.packedGroup 1 0x84ff001d0006005810d003e00040538043003e01b40238017002a0b3a000c01100160104087801f021a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30425 : (runProg 6 (evenMask 217) (s30425,get4 s30425 0) p30425).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1.H4 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h12 h64 h76 h80 h84 h90 h94 h104 h112 h116 h117 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u40 := (R u104 Z2030 104)
  have u48 := (R u112 Z2454 112)
  have u53 := (R u117 Z2719 117)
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
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s30425 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3671,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u90 Z899 90),(R (R Z5114 u84 84) u127 127),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1729,(R Z5872 u127 127),Z1729,Z1729⟩,⟨(R (R u112 (R Z2503 u80 80) 112) u128 128),Z7144,(R (R u112 (R Z2503 u80 80) 112) u128 128),(R (R u112 (R Z2503 u80 80) 112) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4116,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5267 u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u104 Z1862 104),(R Z6786 u80 80),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2685,(R Z7293 u80 80),Z2685,Z2685⟩⟩,⟨⟨(R u65 Z424 65),Z4484,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5519,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u112 (R u104 Z2074 104) 112),Z6878,(R u112 (R u104 Z2074 104) 112),(R u112 (R u104 Z2074 104) 112)⟩,⟨(R u57 Z3020 57),(R Z7499 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z647,Z4928,Z647,Z647⟩,⟨Z1461,Z5693,Z1461,Z1461⟩,⟨Z2241,Z6986,Z2241,Z2241⟩,⟨Z3445,Z7708,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3750,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z964 u84 84),(R Z5135 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1760,Z6732,Z1760,Z1760⟩,⟨(R Z2584 u58 58),Z7185,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨Z292,(R Z4172 u84 84),Z292,Z292⟩,⟨Z1129,Z5420,Z1129,Z1129⟩,⟨Z1931,Z6807,Z1931,Z1931⟩,⟨(R (R u117 Z2770 117) u125 125),Z7323,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R Z488 u76 76),Z4583,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5585 u127 127),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u121 Z2128 121),Z6897,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3095 u58 58),(R Z7562 u116 116),(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z4993,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1560,Z5741,Z1560,Z1560⟩,⟨Z2276,(R Z7038 u80 80),Z2276,Z2276⟩,⟨Z3501,(R Z7768 u116 116),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3822,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z983,(R (R Z5164 u84 84) u127 127),Z983,Z983⟩,⟨Z1797,(R Z6749 u80 80),Z1797,Z1797⟩,⟨Z2637,Z7211,Z2637,Z2637⟩⟩,⟨⟨(R u71 Z321 71),Z4322,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1169 71),(R Z5442 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1969,Z6829,Z1969,Z1969⟩,⟨Z2850,(R (R Z7409 u80 80) u116 116),Z2850,Z2850⟩⟩,⟨⟨(R u12 Z551 12),Z4682,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1377,Z5612,Z1377,Z1377⟩,⟨(R Z2185 u122 122),Z6920,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u64 (R u62 Z3279 62) 64),Z7591,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R u71 Z742 71),(R Z5035 u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1602 u127 127),(R Z5778 u127 127),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R Z2344 u125 125),Z7060,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3534,(R Z7828 u116 116),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3866,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1051,Z5220,Z1051,Z1051⟩,⟨Z1832,Z6766,Z1832,Z1832⟩,⟨Z2669,Z7249,Z2669,Z2669⟩⟩,⟨⟨(R u7 Z339 7),Z4427,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1212,Z5496,Z1212,Z1212⟩,⟨(R u71 Z2021 71),Z6852,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z2926 u116 116) u128 128),(R (R Z7459 u80 80) u116 116),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u12 Z570 12),Z4722,(R u12 Z570 12),(R u12 Z570 12)⟩,⟨(R u12 Z1400 12),(R Z5642 u127 127),(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨Z2222,(R Z6942 u80 80),Z2222,Z2222⟩,⟨Z3375,(R Z7632 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5072 u84 84) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1672 1),Z5825,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2423 u48 48),Z7096,(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3679,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z913 u84 84),(R Z5118 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1743,(R Z6716 u80 80),Z1743,Z1743⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7152,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4132 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1106,Z5282,Z1106,Z1106⟩,⟨Z1893,Z6793,Z1893,Z1893⟩,⟨Z2692,(R Z7297 u80 80),Z2692,Z2692⟩⟩,⟨⟨(R u65 Z431 65),Z4496,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1276 121),(R Z5541 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2083,Z6884,Z2083,Z2083⟩,⟨(R u57 Z3031 57),Z7508,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z652,Z4954,Z652,Z652⟩,⟨(R (R Z1472 u30 30) u61 61),Z5700,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u12 Z2246 12),Z6998,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3452,(R Z7728 u116 116),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3763,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z969,(R Z5139 u84 84),Z969,Z969⟩,⟨Z1764,Z6736,Z1764,Z1764⟩,⟨Z2605,(R Z7191 u80 80),Z2605,Z2605⟩⟩,⟨⟨Z296,(R Z4183 u84 84),Z296,Z296⟩,⟨(R u7 Z1139 7),Z5426,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z6811,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u126 (R u117 Z2806 117) 126),Z7333,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨Z531,Z4603,Z531,Z531⟩,⟨Z1358,Z5589,Z1358,Z1358⟩,⟨(R (R Z2157 u46 46) u58 58),Z6901,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R (R Z3120 u122 122) u128 128),Z7572,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z4999,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1568,Z5750,Z1568,Z1568⟩,⟨(R u112 Z2285 112),Z7043,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3509,(R Z7780 u116 116),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3829,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z987,(R Z5178 u84 84),Z987,Z987⟩,⟨Z1813,Z6753,Z1813,Z1813⟩,⟨Z2656,Z7217,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z326 71),Z4362,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1175 71),Z5462,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1992 7),Z6836,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u117 Z2855 117),(R (R Z7421 u80 80) u116 116),(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R u12 Z555 12),Z4688,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1384,Z5617,Z1384,Z1384⟩,⟨Z2189,Z6925,Z2189,Z2189⟩,⟨Z3326,Z7596,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z749 71),Z5054,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1606,(R Z5787 u127 127),Z1606,Z1606⟩,⟨(R u126 (R u112 Z2377 112) 126),(R Z7066 u116 116),(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,Z3550⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3927,(R u12 Z155 12),(R u12 Z155 12)⟩,⟨(R u117 Z1062 117),(R Z5234 u127 127),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1839 u40 40),Z6770,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨Z2673,Z7257,Z2673,Z2673⟩⟩,⟨⟨(R u71 Z363 71),Z4440,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1224,Z5501,Z1224,Z1224⟩,⟨(R u112 (R u104 Z2058 104) 112),Z6857,(R u112 (R u104 Z2058 104) 112),(R u112 (R u104 Z2058 104) 112)⟩,⟨(R u57 Z2946 57),(R (R Z7466 u80 80) u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z609,(R Z4727 u127 127),Z609,Z609⟩,⟨(R u12 Z1404 12),Z5650,(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨Z2226,Z6955,Z2226,Z2226⟩,⟨Z3385,Z7643,Z3385,Z3385⟩⟩,⟨⟨(R u65 Z849 65),(R Z5091 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1694 65),Z5835,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u112 Z2428 112),Z7119,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3712,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z940,(R Z5124 u84 84),Z940,Z940⟩,⟨Z1752,Z6720,Z1752,Z1752⟩,⟨(R u121 Z2547 121),Z7160,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z261,(R Z4142 u84 84),Z261,Z261⟩,⟨Z1115,Z5300,Z1115,Z1115⟩,⟨(R u117 Z1900 117),Z6797,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2755 117),(R Z7303 u80 80),(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R Z465 u26 26),(R Z4510 u127 127),(R Z465 u26 26),(R Z465 u26 26)⟩,⟨(R u90 Z1316 90),(R Z5558 u127 127),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u121 Z2112 121),Z6888,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3046 121),Z7518,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z663,Z4977,Z663,Z663⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5707 u127 127),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u12 Z2257 12),(R Z7007 u116 116),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3458,Z7741,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3780,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z974,(R Z5146 u84 84),Z974,Z974⟩,⟨Z1773,Z6740,Z1773,Z1773⟩,⟨(R Z2611 u122 122),(R Z7195 u80 80),(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u7 Z306 7),Z4200,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1146 7),Z5432,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1955,Z6817,Z1955,Z1955⟩,⟨(R u126 Z2813 126),Z7367,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R Z541 u76 76),(R Z4619 u127 127),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1368,Z5595,Z1368,Z1368⟩,⟨Z2164,Z6906,Z2164,Z2164⟩,⟨(R u64 Z3219 64),Z7579,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u7 Z713 7),(R Z5011 u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1581,Z5758,Z1581,Z1581⟩,⟨(R (R Z2316 u46 46) u61 61),Z7049,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3519,Z7799,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3840,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z992,(R Z5184 u84 84),Z992,Z992⟩,⟨Z1817,Z6757,Z1817,Z1817⟩,⟨(R Z2660 u116 116),(R Z7225 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 Z330 71),Z4372,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1193,Z5471,Z1193,Z1193⟩,⟨(R u7 Z1997 7),Z6841,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2876 u127 127),(R Z7444 u80 80),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u12 Z559 12),Z4698,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1388,(R Z5624 u127 127),Z1388,Z1388⟩,⟨Z2206,(R Z6932 u80 80),Z2206,Z2206⟩,⟨Z3351,Z7602,Z3351,Z3351⟩⟩,⟨⟨(R u12 Z770 12),(R Z5060 u84 84),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5795 u127 127),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u126 (R u112 Z2386 112) 126),(R Z7071 u80 80),(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,Z3589⟩⟩,⟨⟨⟨Z164,Z4064,Z164,Z164⟩,⟨Z1076,Z5241,Z1076,Z1076⟩,⟨Z1846,Z6776,Z1846,Z1846⟩,⟨Z2677,Z7268,Z2677,Z2677⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4458,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R Z1231 u84 84),(R Z5508 u127 127),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u112 (R u104 Z2064 104) 112),Z6863,(R u112 (R u104 Z2064 104) 112),(R u112 (R u104 Z2064 104) 112)⟩,⟨(R u121 Z2956 121),(R (R Z7486 u80 80) u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z625,(R Z4731 u127 127),Z625,Z625⟩,⟨(R u12 Z1414 12),(R Z5662 u127 127),(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨Z2233,Z6967,Z2233,Z2233⟩,⟨Z3415,(R Z7665 u116 116),Z3415,Z3415⟩⟩,⟨⟨(R u65 Z856 65),(R Z5096 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1701 65),Z5855,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u112 Z2434 112),Z7128,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3733,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z954,(R Z5128 u84 84),Z954,Z954⟩,⟨Z1756,Z6727,Z1756,Z1756⟩,⟨Z2560,Z7174,Z2560,Z2560⟩⟩,⟨⟨Z269,(R Z4160 u84 84),Z269,Z269⟩,⟨(R Z1124 u94 94),Z5310,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u117 Z1911 117),Z6803,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2764 117),Z7311,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u90 Z483 90),Z4548,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5576 u127 127),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u121 Z2121 121),Z6892,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3059 121),Z7531,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4989,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1499 u125 125),(R Z5724 u127 127),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2270,(R Z7020 u116 116),Z2270,Z2270⟩,⟨Z3472,(R Z7752 u116 116),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3799,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z978,(R Z5155 u84 84),Z978,Z978⟩,⟨Z1790,Z6745,Z1790,Z1790⟩,⟨Z2620,Z7203,Z2620,Z2620⟩⟩,⟨⟨(R u7 Z317 7),Z4248,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1161 71),Z5437,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u104 Z1963 104),Z6823,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2825,(R Z7399 u80 80),Z2825,Z2825⟩⟩,⟨⟨(R u12 Z547 12),(R Z4647 u127 127),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1373,(R Z5607 u127 127),Z1373,Z1373⟩,⟨Z2175,Z6913,Z2175,Z2175⟩,⟨(R u64 (R u62 Z3266 62) 64),(R Z7586 u116 116),(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R u7 Z720 7),Z5021,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1590,Z5766,Z1590,Z1590⟩,⟨Z2334,Z7055,Z2334,Z2334⟩,⟨Z3528,(R Z7813 u116 116),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3860,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1025,(R (R Z5191 u84 84) u127 127),Z1025,Z1025⟩,⟨Z1822,(R Z6762 u116 116),Z1822,Z1822⟩,⟨(R Z2664 u116 116),Z7241,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z334,Z4416,Z334,Z334⟩,⟨Z1203,(R Z5480 u127 127),Z1203,Z1203⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z6846 u116 116),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u104 Z2907 104),(R (R Z7451 u80 80) u116 116),(R u104 Z2907 104),(R u104 Z2907 104)⟩⟩,⟨⟨(R u12 Z563 12),Z4703,(R u12 Z563 12),(R u12 Z563 12)⟩,⟨Z1392,(R Z5631 u127 127),Z1392,Z1392⟩,⟨Z2213,(R Z6937 u80 80),Z2213,Z2213⟩,⟨Z3357,(R Z7610 u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u1 Z817 1),(R Z5064 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R Z5810 u127 127),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨(R u126 Z2393 126),(R Z7075 u80 80),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3595⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4102,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1088,Z5248,Z1088,Z1088⟩,⟨Z1853,(R Z6782 u80 80),Z1853,Z1853⟩,⟨Z2681,(R Z7276 u116 116),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z415 65),(R Z4466 u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1235,Z5512,Z1235,Z1235⟩,⟨(R u112 (R u104 Z2070 104) 112),Z6868,(R u112 (R u104 Z2070 104) 112),(R u112 (R u104 Z2070 104) 112)⟩,⟨(R u121 Z2963 121),Z7492,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z632,(R Z4909 u84 84),Z632,Z632⟩,⟨(R u90 Z1433 90),Z5678,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2237,Z6974,Z2237,Z2237⟩,⟨Z3428,(R Z7695 u116 116),Z3428,Z3428⟩⟩,⟨⟨Z877,(R (R Z5101 u84 84) u127 127),Z877,Z877⟩,⟨Z1712,(R Z5862 u127 127),Z1712,Z1712⟩,⟨(R u112 Z2481 112),Z7138,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3674,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u90 Z907 90),(R Z5115 u84 84),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1736,Z6713,Z1736,Z1736⟩,⟨Z2507,Z7145,Z2507,Z2507⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4119 u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5274,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R Z1868 u116 116),(R Z6789 u80 80),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2686,(R Z7294 u80 80),Z2686,Z2686⟩⟩,⟨⟨(R u65 Z427 65),Z4490,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5530,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u104 Z2075 104),(R Z6879 u116 116),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u57 Z3021 57),Z7500,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z649,Z4935,Z649,Z649⟩,⟨(R (R Z1469 u30 30) u61 61),Z5695,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2242,Z6988,Z2242,Z2242⟩,⟨Z3446,Z7709,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3754,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z966 u84 84),(R Z5136 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1761,(R Z6733 u80 80),Z1761,Z1761⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7186 u116 116),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨Z293,(R Z4178 u84 84),Z293,Z293⟩,⟨(R u7 Z1132 7),Z5421,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z6808,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R (R u117 Z2771 117) u125 125),Z7325,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨Z493,Z4584,Z493,Z493⟩,⟨Z1341,(R Z5586 u127 127),Z1341,Z1341⟩,⟨Z2131,Z6898,Z2131,Z2131⟩,⟨Z3107,(R Z7566 u116 116),Z3107,Z3107⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z4994,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1563,(R Z5742 u127 127),Z1563,Z1563⟩,⟨(R u112 Z2279 112),Z7039,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3503,Z7769,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3823,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z984,(R Z5167 u84 84),Z984,Z984⟩,⟨Z1799,Z6750,Z1799,Z1799⟩,⟨Z2651,(R Z7213 u116 116),Z2651,Z2651⟩⟩,⟨⟨(R u71 Z322 71),Z4340,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1171 71),Z5452,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1975,Z6830,Z1975,Z1975⟩,⟨(R Z2851 u53 53),(R Z7412 u80 80),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u12 Z552 12),Z4684,(R u12 Z552 12),(R u12 Z552 12)⟩,⟨Z1378,Z5614,Z1378,Z1378⟩,⟨(R Z2186 u122 122),Z6922,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3318,Z7593,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z745 71),Z5044,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1603 u127 127),Z5781,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R Z2345 u125 125),Z7061,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3545,(R Z7830 u116 116),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3868,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1054,(R Z5221 u127 127),Z1054,Z1054⟩,⟨Z1833,Z6767,Z1833,Z1833⟩,⟨Z2670,Z7250,Z2670,Z2670⟩⟩,⟨⟨(R u7 Z340 7),Z4431,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1217,Z5497,Z1217,Z1217⟩,⟨(R u71 Z2022 71),Z6853,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2939 57),(R Z7461 u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z599,Z4723,Z599,Z599⟩,⟨Z1401,Z5644,Z1401,Z1401⟩,⟨Z2223,Z6947,Z2223,Z2223⟩,⟨Z3376,Z7634,Z3376,Z3376⟩⟩,⟨⟨(R u65 Z843 65),(R Z5088 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1675 1),Z5826,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2425 u48 48),Z7097,(R Z2425 u48 48),(R Z2425 u48 48)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3707,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z922,(R Z5119 u84 84),Z922,Z922⟩,⟨Z1744,Z6717,Z1744,Z1744⟩,⟨(R u121 Z2541 121),Z7154,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4136 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1108,Z5283,Z1108,Z1108⟩,⟨(R Z1895 u53 53),Z6794,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u117 Z2746 117),(R Z7298 u80 80),(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨Z436,Z4502,Z436,Z436⟩,⟨(R u121 Z1277 121),Z5549,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2086 57),Z6885,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3032 57),(R Z7510 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z653,Z4964,Z653,Z653⟩,⟨Z1484,(R Z5701 u127 127),Z1484,Z1484⟩,⟨(R u12 Z2251 12),(R Z6999 u116 116),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3454,Z7734,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3775,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z971,(R Z5140 u84 84),Z971,Z971⟩,⟨Z1765,Z6737,Z1765,Z1765⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z7192 u80 80),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩⟩,⟨⟨Z297,(R Z4184 u84 84),Z297,Z297⟩,⟨(R u7 Z1141 7),Z5428,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u104 Z1951 104),Z6814,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z7341 u116 116),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨Z535,Z4614,Z535,Z535⟩,⟨Z1363,Z5590,Z1363,Z1363⟩,⟨(R (R Z2159 u46 46) u58 58),Z6903,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R (R (R Z3123 u116 116) u122 122) u128 128),Z7575,(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z705,Z5000,Z705,Z705⟩,⟨Z1574,(R Z5751 u127 127),Z1574,Z1574⟩,⟨(R Z2292 u76 76),Z7044,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3510,(R Z7792 u116 116),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3830,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z988,(R Z5180 u84 84),Z988,Z988⟩,⟨Z1814,Z6754,Z1814,Z1814⟩,⟨Z2657,Z7218,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z327 71),Z4363,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1177,(R Z5463 u127 127),Z1177,Z1177⟩,⟨(R u7 Z1993 7),(R Z6837 u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2858,(R Z7435 u80 80),Z2858,Z2858⟩⟩,⟨⟨(R u12 Z556 12),(R Z4690 u127 127),(R u12 Z556 12),(R u12 Z556 12)⟩,⟨Z1385,Z5620,Z1385,Z1385⟩,⟨Z2194,Z6926,Z2194,Z2194⟩,⟨Z3328,Z7598,Z3328,Z3328⟩⟩,⟨⟨(R u71 Z751 71),(R Z5055 u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1611,(R Z5788 u127 127),Z1611,Z1611⟩,⟨(R u126 Z2380 126),(R Z7068 u80 80),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3572⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z4052 u84 84),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R u117 Z1064 117),Z5235,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1842,Z6772,Z1842,Z1842⟩,⟨Z2674,Z7261,Z2674,Z2674⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4447,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1228,(R Z5502 u127 127),Z1228,Z1228⟩,⟨(R u104 Z2059 104),Z6859,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u57 Z2947 57),(R (R Z7472 u80 80) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z620,(R Z4728 u127 127),Z620,Z620⟩,⟨(R u12 Z1411 12),(R Z5651 u127 127),(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨Z2228,(R Z6957 u116 116),Z2228,Z2228⟩,⟨Z3386,(R Z7650 u116 116),Z3386,Z3386⟩⟩,⟨⟨(R u65 Z851 65),(R Z5092 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1695 65),(R Z5836 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u112 Z2429 112),Z7124,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3713,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z941,(R Z5125 u84 84),Z941,Z941⟩,⟨Z1753,Z6723,Z1753,Z1753⟩,⟨(R u121 Z2548 121),(R Z7161 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z262,(R Z4144 u84 84),Z262,Z262⟩,⟨Z1118,Z5301,Z1118,Z1118⟩,⟨Z1902,Z6799,Z1902,Z1902⟩,⟨(R u117 Z2757 117),(R (R Z7305 u80 80) u116 116),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u90 Z472 90),(R Z4511 u127 127),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u90 Z1317 90),(R Z5565 u127 127),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u121 Z2115 121),Z6889,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3047 121),(R Z7520 u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4978 u127 127),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5715,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u12 Z2258 12),Z7009,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3469,Z7744,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3782,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z975,(R (R Z5147 u84 84) u127 127),Z975,Z975⟩,⟨Z1787,Z6741,Z1787,Z1787⟩,⟨(R (R Z2612 u116 116) u122 122),(R Z7198 u80 80),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z314 7),Z4203,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1148 7),Z5433,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1957,Z6818,Z1957,Z1957⟩,⟨(R u126 Z2815 126),(R Z7375 u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R Z543 u76 76),Z4631,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1369,Z5596,Z1369,Z1369⟩,⟨Z2166,Z6907,Z2166,Z2166⟩,⟨(R u64 Z3221 64),Z7581,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u7 Z714 7),Z5012,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1582,Z5759,Z1582,Z1582⟩,⟨(R (R Z2318 u46 46) u61 61),Z7050,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3521,(R Z7801 u116 116),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3854,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z994,(R Z5185 u84 84),Z994,Z994⟩,⟨Z1818,Z6758,Z1818,Z1818⟩,⟨(R Z2661 u116 116),Z7227,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z331 71),Z4392,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1195,(R Z5472 u127 127),Z1195,Z1195⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6842,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z2878,(R Z7445 u80 80),Z2878,Z2878⟩⟩,⟨⟨(R u12 Z560 12),Z4699,(R u12 Z560 12),(R u12 Z560 12)⟩,⟨Z1389,Z5626,Z1389,Z1389⟩,⟨Z2207,(R Z6933 u80 80),Z2207,Z2207⟩,⟨Z3352,(R Z7603 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R Z782 u48 48),(R Z5061 u84 84),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),Z5805,(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨(R u126 (R u112 Z2388 112) 126),(R Z7072 u80 80),(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,Z3591⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4071,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1077,Z5244,Z1077,Z1077⟩,⟨Z1848,(R Z6779 u80 80),Z1848,Z1848⟩,⟨Z2678,Z7269,Z2678,Z2678⟩⟩,⟨⟨Z387,Z4459,Z387,Z387⟩,⟨Z1232,Z5509,Z1232,Z1232⟩,⟨(R u112 (R u104 Z2067 104) 112),Z6865,(R u112 (R u104 Z2067 104) 112),(R u112 (R u104 Z2067 104) 112)⟩,⟨(R u121 Z2957 121),Z7489,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z626,(R Z4732 u127 127),Z626,Z626⟩,⟨(R u90 Z1421 90),Z5663,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2234,(R Z6969 u116 116),Z2234,Z2234⟩,⟨Z3424,(R Z7683 u116 116),Z3424,Z3424⟩⟩,⟨⟨Z859,(R Z5097 u84 84),Z859,Z859⟩,⟨(R u65 Z1703 65),(R Z5856 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2438,Z7133,Z2438,Z2438⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3737,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z956,(R Z5129 u84 84),Z956,Z956⟩,⟨Z1757,Z6728,Z1757,Z1757⟩,⟨Z2576,Z7175,Z2576,Z2576⟩⟩,⟨⟨Z270,(R Z4166 u84 84),Z270,Z270⟩,⟨(R Z1126 u94 94),(R Z5311 u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u117 Z1914 117),(R Z6804 u116 116),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z7318 u116 116),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨Z484,(R Z4552 u127 127),Z484,Z484⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5579,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u121 Z2123 121),Z6893,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3060 121),Z7535,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z683,(R Z4990 u127 127),Z683,Z683⟩,⟨Z1553,Z5730,Z1553,Z1553⟩,⟨Z2271,Z7023,Z2271,Z2271⟩,⟨Z3489,Z7753,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3800,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z979,(R (R Z5156 u84 84) u127 127),Z979,Z979⟩,⟨Z1791,(R Z6746 u116 116),Z1791,Z1791⟩,⟨Z2623,Z7204,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z318 71),(R Z4251 u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1163 71),Z5438,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u104 Z1965 104),Z6825,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z2830,(R Z7400 u80 80),Z2830,Z2830⟩⟩,⟨⟨(R u12 Z548 12),(R Z4648 u127 127),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1374,Z5608,Z1374,Z1374⟩,⟨Z2177,(R Z6915 u116 116),Z2177,Z2177⟩,⟨(R u64 (R u62 Z3268 62) 64),Z7588,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R u7 Z722 7),Z5027,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1591,(R Z5767 u127 127),Z1591,Z1591⟩,⟨Z2336,Z7056,Z2336,Z2336⟩,⟨Z3530,Z7814,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3861,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1044,(R (R Z5192 u84 84) u127 127),Z1044,Z1044⟩,⟨Z1826,Z6763,Z1826,Z1826⟩,⟨Z2665,Z7244,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z335 7),(R Z4420 u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1205,Z5486,Z1205,Z1205⟩,⟨(R u71 Z2016 71),Z6848,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2908,(R Z7453 u80 80),Z2908,Z2908⟩⟩,⟨⟨(R u12 Z564 12),Z4704,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1393,Z5638,Z1393,Z1393⟩,⟨Z2217,(R Z6938 u80 80),Z2217,Z2217⟩,⟨Z3359,Z7614,Z3359,Z3359⟩⟩,⟨⟨(R u1 Z823 1),(R Z5067 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1659,Z5814,Z1659,Z1659⟩,⟨(R u126 Z2394 126),(R Z7078 u80 80),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3609⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4103,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5256,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u104 Z1855 104),(R Z6783 u80 80),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2682,Z7277,Z2682,Z2682⟩⟩,⟨⟨(R u65 Z418 65),(R Z4467 u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1248 57),Z5515,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u112 (R u104 Z2071 104) 112),Z6870,(R u112 (R u104 Z2071 104) 112),(R u112 (R u104 Z2071 104) 112)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7494,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z635,(R Z4912 u84 84),Z635,Z635⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5679 u127 127),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2238,Z6978,Z2238,Z2238⟩,⟨Z3430,Z7701,Z3430,Z3430⟩⟩,⟨⟨(R Z885 u26 26),(R Z5102 u84 84),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1723,Z5866,Z1723,Z1723⟩,⟨(R u112 (R u104 Z2482 104) 112),Z7141,(R u112 (R u104 Z2482 104) 112),(R u112 (R u104 Z2482 104) 112)⟩,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3675,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u90 Z908 90),(R Z5116 u84 84),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1740,Z6714,Z1740,Z1740⟩,⟨(R u57 Z2509 57),Z7148,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4120 u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1103,Z5275,Z1103,Z1103⟩,⟨Z1871,(R (R Z6791 u80 80) u116 116),Z1871,Z1871⟩,⟨Z2689,(R Z7295 u80 80),Z2689,Z2689⟩⟩,⟨⟨(R u65 Z428 65),Z4494,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5531 u127 127),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u112 (R u104 Z2076 104) 112),(R Z6881 u116 116),(R u112 (R u104 Z2076 104) 112),(R u112 (R u104 Z2076 104) 112)⟩,⟨(R u57 Z3022 57),Z7501,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z650,Z4952,Z650,Z650⟩,⟨(R (R Z1470 u30 30) u61 61),Z5696,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2244,(R Z6990 u116 116),Z2244,Z2244⟩,⟨Z3447,(R Z7710 u116 116),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3756,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z967 u84 84),(R (R Z5137 u84 84) u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1762,Z6734,Z1762,Z1762⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z7188 u80 80),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨Z294,(R Z4179 u84 84),Z294,Z294⟩,⟨(R u7 Z1135 7),Z5422,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z6809,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u126 (R u117 Z2800 117) 126),Z7326,(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨(R u12 Z503 12),(R Z4587 u127 127),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1346,Z5587,Z1346,Z1346⟩,⟨Z2136,(R Z6899 u116 116),Z2136,Z2136⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),Z7568,(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z4996,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1564,Z5745,Z1564,Z1564⟩,⟨(R u112 Z2280 112),Z7040,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3505,Z7772,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3824,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z985,(R Z5170 u84 84),Z985,Z985⟩,⟨Z1805,Z6751,Z1805,Z1805⟩,⟨Z2652,Z7215,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z324 71),Z4348,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1172 71),(R Z5453 u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1977,Z6832,Z1977,Z1977⟩,⟨(R u117 Z2852 117),(R Z7413 u80 80),(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R u12 Z553 12),Z4686,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1379,Z5615,Z1379,Z1379⟩,⟨(R Z2187 u122 122),Z6923,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3319,Z7594,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z746 71),Z5045,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1604 u127 127),(R Z5782 u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2346 u125 125),Z7064,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3546,(R Z7838 u116 116),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3875,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u117 Z1056 117),Z5222,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1834,Z6768,Z1834,Z1834⟩,⟨Z2671,Z7253,Z2671,Z2671⟩⟩,⟨⟨(R u7 Z342 7),Z4435,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1222,(R Z5498 u127 127),Z1222,Z1222⟩,⟨(R u71 Z2023 71),(R Z6854 u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2940 57),(R Z7464 u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z602,Z4724,Z602,Z602⟩,⟨(R u12 Z1402 12),Z5645,(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨Z2224,Z6949,Z2224,Z2224⟩,⟨Z3382,Z7639,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z845 65),(R Z5089 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1689 65),(R Z5827 u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2426 u48 48),Z7098,(R Z2426 u48 48),(R Z2426 u48 48)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3708,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z926,(R Z5121 u84 84),Z926,Z926⟩,⟨Z1746,Z6718,Z1746,Z1746⟩,⟨(R u121 Z2542 121),Z7155,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4139 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1109,Z5290,Z1109,Z1109⟩,⟨(R Z1897 u53 53),Z6795,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u117 Z2748 117),(R Z7299 u80 80),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z440,Z4506,Z440,Z440⟩,⟨(R u121 Z1279 121),(R Z5550 u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2089 57),(R Z6886 u80 80),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3033 57),Z7513,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z654,(R Z4965 u127 127),Z654,Z654⟩,⟨Z1487,Z5705,Z1487,Z1487⟩,⟨(R u12 Z2252 12),Z7001,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3455,Z7737,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3776,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z972,(R Z5142 u84 84),Z972,Z972⟩,⟨Z1770,Z6738,Z1770,Z1770⟩,⟨(R (R Z2608 u116 116) u122 122),(R Z7193 u80 80),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩⟩,⟨⟨Z298,(R (R Z4186 u84 84) u127 127),Z298,Z298⟩,⟨(R u7 Z1143 7),Z5429,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u104 Z1953 104),Z6815,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u126 Z2809 126),(R Z7360 u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z538,Z4616,Z538,Z538⟩,⟨Z1364,Z5592,Z1364,Z1364⟩,⟨(R (R Z2161 u46 46) u58 58),Z6904,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 Z3207 126),(R Z7576 u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z707 7),(R Z5001 u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1579,(R Z5752 u127 127),Z1579,Z1579⟩,⟨Z2295,Z7046,Z2295,Z2295⟩,⟨Z3515,Z7793,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3833,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z989,(R Z5181 u84 84),Z989,Z989⟩,⟨Z1815,Z6755,Z1815,Z1815⟩,⟨Z2658,Z7220,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z328 71),Z4364,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1182,Z5464,Z1182,Z1182⟩,⟨(R u7 Z1995 7),Z6839,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u117 Z2863 117),(R Z7440 u80 80),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u12 Z557 12),(R Z4691 u127 127),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1386,Z5622,Z1386,Z1386⟩,⟨Z2198,Z6928,Z2198,Z2198⟩,⟨Z3335,Z7599,Z3335,Z3335⟩⟩,⟨⟨(R Z754 u80 80),(R Z5056 u127 127),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1614,Z5793,Z1614,Z1614⟩,⟨(R u126 Z2382 126),(R Z7069 u80 80),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3574⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4054,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u117 Z1067 117),Z5237,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1844 u40 40),Z6773,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z2675,Z7262,Z2675,Z2675⟩⟩,⟨⟨(R u71 Z366 71),Z4448,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1229 u84 84),Z5506,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u112 (R u104 Z2061 104) 112),Z6860,(R u112 (R u104 Z2061 104) 112),(R u112 (R u104 Z2061 104) 112)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7477 u80 80) u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z621,(R Z4729 u127 127),Z621,Z621⟩,⟨Z1412,(R Z5652 u127 127),Z1412,Z1412⟩,⟨Z2230,Z6960,Z2230,Z2230⟩,⟨Z3388,Z7652,Z3388,Z3388⟩⟩,⟨⟨(R u65 Z853 65),(R Z5093 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1698 65),(R Z5837 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u112 Z2431 112),Z7125,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3715,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z942,(R (R Z5126 u84 84) u127 127),Z942,Z942⟩,⟨Z1754,Z6724,Z1754,Z1754⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7168 u116 116),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z267,(R Z4146 u84 84),Z267,Z267⟩,⟨Z1121,(R Z5302 u127 127),Z1121,Z1121⟩,⟨(R u117 Z1903 117),Z6800,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2758 117),Z7307,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z473,Z4535,Z473,Z473⟩,⟨(R u90 Z1322 90),Z5574,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u121 Z2117 121),Z6890,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3048 121),Z7522,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4979,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5716 u127 127),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u12 Z2262 12),(R Z7014 u116 116),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3470,(R Z7746 u116 116),Z3470,Z3470⟩⟩⟩,⟨⟨⟨Z35,Z3783,Z35,Z35⟩,⟨Z976,(R Z5151 u84 84),Z976,Z976⟩,⟨Z1788,Z6742,Z1788,Z1788⟩,⟨Z2613,(R (R Z7200 u80 80) u116 116),Z2613,Z2613⟩⟩,⟨⟨(R u7 Z315 7),Z4235,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1149 7),Z5434,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u104 Z1961 104),Z6820,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u126 Z2816 126),(R Z7393 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R Z544 u76 76),Z4643,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1370,(R Z5597 u127 127),Z1370,Z1370⟩,⟨Z2171,Z6909,Z2171,Z2171⟩,⟨Z3231,Z7584,Z3231,Z3231⟩⟩,⟨⟨(R u7 Z716 7),Z5019,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1584,(R Z5760 u127 127),Z1584,Z1584⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7051 u116 116),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3522,(R Z7806 u116 116),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z88,Z3858,Z88,Z88⟩,⟨Z996,(R (R Z5186 u84 84) u127 127),Z996,Z996⟩,⟨Z1820,Z6760,Z1820,Z1820⟩,⟨(R Z2662 u116 116),Z7234,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 Z332 71),Z4400,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1197,Z5476,Z1197,Z1197⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6844,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨Z2885,(R Z7446 u80 80),Z2885,Z2885⟩⟩,⟨⟨(R u12 Z561 12),Z4700,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1390,Z5629,Z1390,Z1390⟩,⟨Z2210,(R Z6934 u80 80),Z2210,Z2210⟩,⟨Z3353,Z7608,Z3353,Z3353⟩⟩,⟨⟨Z811,(R Z5062 u84 84),Z811,Z811⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z5806 u127 127),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R u126 (R u112 Z2390 112) 126),(R Z7073 u80 80),(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,Z3593⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4074,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1079,Z5245,Z1079,Z1079⟩,⟨(R u104 Z1849 104),(R Z6780 u80 80),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2679,(R Z7270 u116 116),Z2679,Z2679⟩⟩,⟨⟨(R u1 Z392 1),Z4463,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1233 u84 84),Z5510,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u104 Z2068 104),Z6866,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u121 Z2961 121),Z7490,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z628,(R Z4906 u84 84),Z628,Z628⟩,⟨(R u90 Z1424 90),Z5670,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2235,Z6971,Z2235,Z2235⟩,⟨Z3425,Z7688,Z3425,Z3425⟩⟩,⟨⟨Z864,(R Z5099 u84 84),Z864,Z864⟩,⟨(R u65 Z1704 65),Z5860,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2440,(R Z7135 u116 116),Z2440,Z2440⟩,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3738,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z958,(R Z5132 u84 84),Z958,Z958⟩,⟨Z1758,(R Z6729 u116 116),Z1758,Z1758⟩,⟨(R (R Z2581 u54 54) u58 58),Z7179,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨Z287,(R Z4168 u84 84),Z287,Z287⟩,⟨(R Z1127 u94 94),(R Z5312 u127 127),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1919,Z6805,Z1919,Z1919⟩,⟨(R (R u117 Z2767 117) u125 125),Z7320,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u90 Z485 90),Z4570,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z5580 u127 127),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R u121 Z2125 121),Z6894,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z3069 u127 127),(R Z7537 u116 116),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z687,Z4991,Z687,Z687⟩,⟨Z1554,(R Z5731 u127 127),Z1554,Z1554⟩,⟨(R u112 Z2273 112),(R Z7032 u116 116),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3498,Z7763,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3818,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z980,(R Z5159 u84 84),Z980,Z980⟩,⟨Z1793,Z6747,Z1793,Z1793⟩,⟨Z2632,Z7206,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z319 71),(R Z4252 u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1165 71),Z5440,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u104 Z1966 104),Z6826,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R Z2848 u53 53),(R Z7402 u80 80),(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u12 Z549 12),Z4675,(R u12 Z549 12),(R u12 Z549 12)⟩,⟨Z1375,Z5609,Z1375,Z1375⟩,⟨Z2180,Z6918,Z2180,Z2180⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7589,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u7 Z723 7),Z5033,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1600,Z5776,Z1600,Z1600⟩,⟨Z2339,Z7058,Z2339,Z2339⟩,⟨Z3531,(R Z7815 u116 116),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3862,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1046 u53 53),Z5208,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1827,(R Z6764 u80 80),Z1827,Z1827⟩,⟨Z2667,(R Z7246 u116 116),Z2667,Z2667⟩⟩,⟨⟨(R u7 Z336 7),Z4422,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1207,(R Z5487 u127 127),Z1207,Z1207⟩,⟨(R u71 Z2018 71),Z6849,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u104 Z2914 104),(R Z7457 u80 80),(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R u12 Z565 12),(R Z4707 u127 127),(R u12 Z565 12),(R u12 Z565 12)⟩,⟨Z1394,Z5640,Z1394,Z1394⟩,⟨Z2219,(R Z6939 u80 80),Z2219,Z2219⟩,⟨Z3372,(R Z7628 u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u1 Z825 1),(R Z5068 u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u1 Z1663 1),(R Z5815 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2401,(R (R Z7080 u80 80) u116 116),Z2401,Z2401⟩,Z3610⟩⟩,⟨⟨⟨Z194,Z4110,Z194,Z194⟩,⟨(R Z1099 u54 54),(R Z5257 u127 127),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u104 Z1857 104),(R Z6784 u80 80),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2683,Z7279,Z2683,Z2683⟩⟩,⟨⟨(R u65 Z421 65),Z4474,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1251 57),Z5516,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u104 Z2072 104),Z6871,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨Z3018,Z7497,Z3018,Z3018⟩⟩,⟨⟨Z637,(R Z4919 u84 84),Z637,Z637⟩,⟨Z1447,Z5685,Z1447,Z1447⟩,⟨Z2239,(R Z6980 u116 116),Z2239,Z2239⟩,⟨Z3439,(R Z7703 u116 116),Z3439,Z3439⟩⟩,⟨⟨(R u90 Z895 90),(R Z5107 u84 84),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1724,(R Z5867 u127 127),Z1724,Z1724⟩,⟨(R u112 (R u104 Z2485 104) 112),Z7142,(R u112 (R u104 Z2485 104) 112),(R u112 (R u104 Z2485 104) 112)⟩,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3677,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u90 Z910 90),(R Z5117 u84 84),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1741,Z6715,Z1741,Z1741⟩,⟨(R u121 Z2535 121),(R Z7150 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4124 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1105,(R Z5276 u127 127),Z1105,Z1105⟩,⟨Z1873,(R Z6792 u80 80),Z1873,Z1873⟩,⟨Z2691,(R Z7296 u80 80),Z2691,Z2691⟩⟩,⟨⟨(R u65 Z430 65),Z4495,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1274 121),Z5540,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u104 Z2079 104),(R Z6883 u116 116),(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨(R u57 Z3030 57),Z7503,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z651,Z4953,Z651,Z651⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5697 u127 127),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2245,Z6992,Z2245,Z2245⟩,⟨Z3451,Z7714,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3757,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z968 u84 84),(R Z5138 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1763,Z6735,Z1763,Z1763⟩,⟨Z2596,(R Z7189 u80 80),Z2596,Z2596⟩⟩,⟨⟨Z295,(R Z4180 u84 84),Z295,Z295⟩,⟨(R u7 Z1137 7),Z5425,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6810,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 (R u117 Z2803 117) 126),Z7329,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨Z519,Z4592,Z519,Z519⟩,⟨Z1349,Z5588,Z1349,Z1349⟩,⟨Z2151,Z6900,Z2151,Z2151⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),Z7569,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R Z703 u94 94),Z4997,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1566,(R Z5746 u127 127),Z1566,Z1566⟩,⟨Z2282,Z7042,Z2282,Z2282⟩,⟨Z3506,(R Z7774 u116 116),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3825,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z986,(R (R Z5171 u84 84) u127 127),Z986,Z986⟩,⟨Z1808,Z6752,Z1808,Z1808⟩,⟨Z2655,Z7216,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z325 71),Z4358,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1174 71),Z5461,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1990 7),Z6835,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u117 Z2854 117),(R Z7414 u80 80),(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨(R u12 Z554 12),Z4687,(R u12 Z554 12),(R u12 Z554 12)⟩,⟨Z1381,(R Z5616 u127 127),Z1381,Z1381⟩,⟨(R Z2188 u122 122),Z6924,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3322,(R Z7595 u116 116),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z748 71),(R Z5046 u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1605 u127 127),Z5786,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R Z2347 u125 125),Z7065,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3547,(R Z7849 u116 116),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z141,Z3881,Z141,Z141⟩,⟨(R u117 Z1058 117),Z5233,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1838,Z6769,Z1838,Z1838⟩,⟨Z2672,(R Z7255 u116 116),Z2672,Z2672⟩⟩,⟨⟨(R u71 Z361 71),Z4439,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1223,Z5500,Z1223,Z1223⟩,⟨(R u104 Z2057 104),Z6856,(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u57 Z2945 57),(R Z7465 u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z605,(R Z4726 u127 127),Z605,Z605⟩,⟨Z1403,(R Z5646 u127 127),Z1403,Z1403⟩,⟨Z2225,Z6950,Z2225,Z2225⟩,⟨Z3384,(R Z7641 u116 116),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z847 65),(R Z5090 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1692 65),(R Z5831 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2427,(R Z7105 u116 116),Z2427,Z2427⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3710,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z938,(R Z5122 u84 84),Z938,Z938⟩,⟨Z1750,Z6719,Z1750,Z1750⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7156 u116 116),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z247,(R Z4140 u84 84),Z247,Z247⟩,⟨Z1114,(R Z5291 u127 127),Z1114,Z1114⟩,⟨Z1899,Z6796,Z1899,Z1899⟩,⟨(R u117 Z2749 117),(R Z7300 u80 80),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u12 Z453 12),Z4508,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u121 Z1280 121),Z5557,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2095 57),Z6887,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3034 57),Z7515,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z657,Z4966,Z657,Z657⟩,⟨Z1490,(R Z5706 u127 127),Z1490,Z1490⟩,⟨Z2256,Z7005,Z2256,Z2256⟩,⟨Z3456,(R Z7739 u116 116),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3778,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z973,(R Z5145 u84 84),Z973,Z973⟩,⟨Z1771,Z6739,Z1771,Z1771⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z7194 u80 80),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4187 u84 84) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1145 7),Z5431,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u104 Z1954 104),(R Z6816 u116 116),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u126 Z2812 126),Z7366,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4618 u127 127),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1365,Z5593,Z1365,Z1365⟩,⟨(R (R Z2162 u46 46) u58 58),Z6905,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z7578,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u7 Z710 7),Z5010,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1580,Z5755,Z1580,Z1580⟩,⟨Z2310,Z7047,Z2310,Z2310⟩,⟨Z3517,(R Z7794 u116 116),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3837,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z990,(R (R Z5182 u84 84) u127 127),Z990,Z990⟩,⟨Z1816,Z6756,Z1816,Z1816⟩,⟨Z2659,Z7223,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z329 71),(R Z4366 u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1183,Z5470,Z1183,Z1183⟩,⟨(R u7 Z1996 7),Z6840,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u117 Z2864 117),(R (R Z7442 u80 80) u116 116),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u12 Z558 12),(R Z4692 u127 127),(R u12 Z558 12),(R u12 Z558 12)⟩,⟨Z1387,Z5623,Z1387,Z1387⟩,⟨Z2200,(R Z6930 u116 116),Z2200,Z2200⟩,⟨Z3337,Z7601,Z3337,Z3337⟩⟩,⟨⟨(R u12 Z759 12),(R Z5058 u84 84),(R u12 Z759 12),(R u12 Z759 12)⟩,⟨Z1637,Z5794,Z1637,Z1637⟩,⟨(R u126 Z2384 126),(R Z7070 u80 80),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3575⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4056,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1070,Z5239,Z1070,Z1070⟩,⟨(R u104 Z1845 104),Z6775,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2676,(R Z7263 u116 116),Z2676,Z2676⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4452,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R Z1230 u84 84),(R Z5507 u127 127),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u104 Z2062 104),(R Z6861 u116 116),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u121 Z2955 121),(R (R Z7484 u80 80) u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z623,(R Z4730 u127 127),Z623,Z623⟩,⟨(R u12 Z1413 12),Z5661,(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨Z2232,Z6961,Z2232,Z2232⟩,⟨Z3390,(R Z7658 u116 116),Z3390,Z3390⟩⟩,⟨⟨(R u65 Z854 65),(R Z5094 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1700 65),Z5854,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u112 Z2432 112),(R Z7126 u116 116),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3716,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z943,(R Z5127 u84 84),Z943,Z943⟩,⟨Z1755,Z6725,Z1755,Z1755⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7170 u116 116),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z268,(R Z4148 u84 84),Z268,Z268⟩,⟨(R Z1123 u94 94),Z5305,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u117 Z1905 117),Z6802,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2761 117),Z7308,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u90 Z476 90),Z4547,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u90 Z1328 90),Z5575,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u121 Z2119 121),Z6891,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3058 121),(R Z7529 u116 116),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4983,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5723,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u112 Z2269 112),Z7018,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3471,Z7750,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3784,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z977,(R Z5154 u84 84),Z977,Z977⟩,⟨Z1789,Z6744,Z1789,Z1789⟩,⟨Z2619,Z7202,Z2619,Z2619⟩⟩,⟨⟨(R u7 Z316 7),Z4247,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1158 71),Z5435,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u104 Z1962 104),Z6822,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u126 Z2818 126),(R Z7398 u80 80),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z545,Z4644,Z545,Z545⟩,⟨Z1372,Z5606,Z1372,Z1372⟩,⟨Z2173,Z6911,Z2173,Z2173⟩,⟨(R u64 (R u62 Z3265 62) 64),Z7585,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u7 Z719 7),(R Z5020 u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1585,Z5765,Z1585,Z1585⟩,⟨Z2330,Z7054,Z2330,Z2330⟩,⟨Z3524,Z7812,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3859,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1023,(R Z5190 u84 84),Z1023,Z1023⟩,⟨Z1821,Z6761,Z1821,Z1821⟩,⟨(R Z2663 u116 116),Z7239,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z333 71),Z4415,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1200,Z5479,Z1200,Z1200⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6845,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R (R Z2901 u40 40) u54 54),(R Z7449 u80 80),(R (R Z2901 u40 40) u54 54),(R (R Z2901 u40 40) u54 54)⟩⟩,⟨⟨(R u12 Z562 12),Z4702,(R u12 Z562 12),(R u12 Z562 12)⟩,⟨Z1391,Z5630,Z1391,Z1391⟩,⟨Z2212,(R Z6936 u80 80),Z2212,Z2212⟩,⟨Z3355,Z7609,Z3355,Z3355⟩⟩,⟨⟨(R u1 Z814 1),(R Z5063 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1657 u80 80) u128 128),Z5809,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u126 Z2391 126),(R Z7074 u80 80),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3594⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4084,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1082,(R Z5246 u127 127),Z1082,Z1082⟩,⟨(R u104 Z1851 104),(R Z6781 u80 80),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2680,Z7274,Z2680,Z2680⟩⟩,⟨⟨(R u1 Z398 1),Z4464,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1234 u84 84),Z5511,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u104 Z2069 104),(R Z6867 u116 116),(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u121 Z2962 121),Z7491,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z629,(R Z4908 u84 84),Z629,Z629⟩,⟨Z1427,(R Z5671 u127 127),Z1427,Z1427⟩,⟨Z2236,Z6973,Z2236,Z2236⟩,⟨Z3427,Z7693,Z3427,Z3427⟩⟩,⟨⟨Z868,(R Z5100 u84 84),Z868,Z868⟩,⟨Z1706,(R Z5861 u127 127),Z1706,Z1706⟩,⟨(R Z2453 u127 127),Z7137,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3739,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z961,(R Z5133 u84 84),Z961,Z961⟩,⟨Z1759,Z6731,Z1759,Z1759⟩,⟨(R (R Z2582 u54 54) u58 58),Z7184,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨Z290,(R Z4171 u84 84),Z290,Z290⟩,⟨(R Z1128 u94 94),Z5419,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1924,Z6806,Z1924,Z1924⟩,⟨(R (R u117 Z2769 117) u125 125),Z7322,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u90 Z486 90),Z4571,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z5584,(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R u121 Z2126 121),Z6895,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3071,(R Z7544 u116 116),Z3071,Z3071⟩⟩,⟨⟨Z696,Z4992,Z696,Z696⟩,⟨Z1557,Z5740,Z1557,Z1557⟩,⟨(R u112 Z2274 112),Z7037,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3500,(R Z7764 u116 116),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3821,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z982,(R Z5163 u84 84),Z982,Z982⟩,⟨Z1794,Z6748,Z1794,Z1794⟩,⟨Z2635,Z7207,Z2635,Z2635⟩⟩,⟨⟨(R u71 Z320 71),Z4316,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1167 71),Z5441,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1968,(R Z6827 u116 116),Z1968,Z1968⟩,⟨(R Z2849 u53 53),(R Z7407 u80 80),(R Z2849 u53 53),(R Z2849 u53 53)⟩⟩,⟨⟨(R u12 Z550 12),Z4676,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1376,Z5611,Z1376,Z1376⟩,⟨(R Z2183 u122 122),Z6919,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7590,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R u7 Z725 7),Z5034,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1601 u127 127),Z5777,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R Z2342 u125 125),Z7059,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3533,Z7827,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3863,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1049 u53 53),Z5209,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1828,Z6765,Z1828,Z1828⟩,⟨Z2668,Z7248,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z337 7),Z4423,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1210,Z5494,Z1210,Z1210⟩,⟨(R u71 Z2019 71),Z6850,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u104 Z2920 104),(R Z7458 u80 80),(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨(R u12 Z566 12),(R Z4708 u127 127),(R u12 Z566 12),(R u12 Z566 12)⟩,⟨Z1399,Z5641,Z1399,Z1399⟩,⟨Z2220,(R Z6940 u80 80),Z2220,Z2220⟩,⟨Z3373,(R Z7630 u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u1 Z827 1),(R Z5071 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u1 Z1666 1),(R Z5816 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2413,Z7086,Z2413,Z2413⟩,Z3611⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4112,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5266,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1859,(R Z6785 u80 80),Z1859,Z1859⟩,⟨Z2684,(R Z7288 u116 116),Z2684,Z2684⟩⟩,⟨⟨(R u65 Z422 65),Z4478,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5518,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u112 (R u104 Z2073 104) 112),(R Z6872 u116 116),(R u112 (R u104 Z2073 104) 112),(R u112 (R u104 Z2073 104) 112)⟩,⟨(R u57 Z3019 57),Z7498,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z646,Z4925,Z646,Z646⟩,⟨Z1459,(R Z5686 u127 127),Z1459,Z1459⟩,⟨Z2240,Z6983,Z2240,Z2240⟩,⟨Z3443,Z7705,Z3443,Z3443⟩⟩,⟨⟨Z897,(R Z5113 u84 84),Z897,Z897⟩,⟨Z1726,(R Z5868 u127 127),Z1726,Z1726⟩,⟨(R u112 (R u104 Z2491 104) 112),(R Z7143 u116 116),(R u112 (R u104 Z2491 104) 112),(R u112 (R u104 Z2491 104) 112)⟩,Z3670⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30425 ok30425)
