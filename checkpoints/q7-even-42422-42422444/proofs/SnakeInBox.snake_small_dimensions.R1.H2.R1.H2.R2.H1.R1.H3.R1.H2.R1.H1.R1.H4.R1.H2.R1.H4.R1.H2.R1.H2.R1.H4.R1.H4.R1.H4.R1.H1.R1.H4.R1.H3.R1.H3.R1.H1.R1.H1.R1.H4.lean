import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s25227 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1035913685531148316) (lf 90117) (lf 90117)) (node (lf 12416589961) (lf 1008916275210747976) (lf 12416589961) (lf 12416589961)) (node (lf 42336231399437) (lf 6789068428839538032652) (lf 42336231399437) (lf 42336231399437)) (lf 1067481769849749676)) (node (node (lf 7527046286980976582794) (lf 125352782102539) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3691405347) (lf 1008926170815397978) (lf 3691405347) (lf 3691405347)) (node (lf 1008921229322190992) (lf 6789122479731647971354) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 1117028512710705334)) (node (node (lf 1237141) (lf 1116987274044571692) (lf 1237141) (lf 1237141)) (node (lf 104466222563482) (lf 1103473178103300116) (lf 104466222563482) (lf 104466222563482)) (lf 990912328639266970) (lf 3277083)) (node (node (lf 12953329823) (lf 9150503894947532996662) (lf 12953329823) (lf 12953329823)) (node (lf 125907840311429) (lf 1103509465208782916) (lf 125907840311429) (lf 125907840311429)) (lf 130307766132933) (lf 3490125))) (node (node (node (lf 1597603) (lf 963869282075574283) (lf 1597603) (lf 1597603)) (node (lf 129204361715875) (lf 9150548943038434689100) (lf 129204361715875) (lf 129204361715875)) (node (lf 121510062301325) (lf 6125039685380314759180) (lf 121510062301325) (lf 121510062301325)) (lf 131407076245678)) (node (node (lf 10805715085) (lf 7896026204447548293148) (lf 10805715085) (lf 10805715085)) (node (lf 9002857885867424759972) (lf 123153758945376) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1531270608053633044) (lf 6789149506826970382372) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 14093884494345342271550)) (node (node (lf 10404368996933625331722) (lf 8486367063997741006900) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 174826644299830) (lf 1103473178908606496) (lf 174826644299830) (lf 174826644299830)) (lf 69825498701911) (lf 3326247)) (node (node (lf 12013838499) (lf 1026920779055136822) (lf 12013838499) (lf 12013838499)) (node (lf 126458200178882) (lf 6124949611188743929864) (lf 126458200178882) (lf 126458200178882)) (lf 16577847527) (lf 3359067))) (node (node (node (lf 13221601413) (lf 109958679560203) (lf 13221601413) (lf 13221601413)) (node (lf 97318390243469) (lf 1008922872280514644) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448523) (lf 7453340366678639755276) (lf 14027448523) (lf 14027448523)) (lf 1666396739890462770)) (node (node (lf 12013707411) (lf 9150593952646429409308) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925158) (lf 1117019159881777254) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16577650839) (lf 8191183124523274141738) (lf 16577650839) (lf 16577650839)) (lf 3318163)) (node (node (lf 88521223397517) (lf 963869284760207412) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691323553) (lf 1103483074916057126) (lf 106115691323553) (lf 106115691323553)) (lf 6510338129) (lf 3326257)) (node (node (lf 12148056197) (lf 963875880890449984) (lf 12148056197) (lf 12148056197)) (node (lf 14027399305) (lf 7231844327605877866504) (lf 14027399305) (lf 14027399305)) (lf 13282196226605860044872) (lf 3228009))) (node (node (node (lf 614411) (lf 1117009263874179083) (lf 614411) (lf 614411)) (node (lf 16040452267) (lf 9150566962934502342742) (lf 16040452267) (lf 16040452267)) (node (lf 62128917192777) (lf 7231844334202947633172) (lf 62128917192777) (lf 62128917192777)) (lf 2023543)) (node (node (lf 12147925125) (lf 9150404810258172526636) (lf 12147925125) (lf 12147925125)) (node (lf 16711622839) (lf 1103492968507588616) (lf 16711622839) (lf 16711622839)) (lf 2040033) (lf 3211535)) (node (node (lf 10805829783) (lf 98964503134260) (lf 10805829783) (lf 10805829783)) (node (lf 1859779) (lf 1103489672657010736) (lf 1859779) (lf 1859779)) (lf 15369789635) (lf 3350935)) (node (node (lf 11879637157) (lf 918844282663174216) (lf 11879637157) (lf 11879637157)) (node (lf 113813212455107) (lf 8781478916191355863048) (lf 113813212455107) (lf 113813212455107)) (lf 131407546245291) (lf 3506547)))) (node (node (node (node (lf 286731) (lf 900814488306286603) (lf 286731) (lf 286731)) (node (lf 828759099600830600) (lf 1026930673720262728) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1495237412451287052) (lf 7674512144379207122956) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 69826572574823)) (node (node (lf 1187979) (lf 1117021358502264843) (lf 1187979) (lf 1187979)) (node (lf 12148170899) (lf 1117012562409291866) (lf 12148170899) (lf 12148170899)) (node (lf 5839167571) (lf 7453223280784909303834) (lf 5839167571) (lf 5839167571)) (lf 16712016057)) (node (node (lf 1515671) (lf 7896026217641687826484) (lf 1515671) (lf 1515671)) (node (lf 1581245) (lf 1103509461987557396) (lf 1581245) (lf 1581245)) (lf 14832853197) (lf 3490077)) (node (node (lf 106113677893777) (lf 9150539923744552026166) (lf 106113677893777) (lf 106113677893777)) (node (lf 8412670170696942895236) (lf 1103509465611436106) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 9003056068993060733092) (lf 3260753))) (node (node (node (lf 1409359877) (lf 1116991672963498036) (lf 1409359877) (lf 1409359877)) (node (lf 26941055131685) (lf 9150593979034708475980) (lf 26941055131685) (lf 26941055131685)) (node (lf 8117504253868195217548) (lf 7674566187574735667212) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 7584210993)) (node (node (lf 11879456905) (lf 864776897878818844) (lf 11879456905) (lf 11879456905)) (node (lf 31339772796967) (lf 9150621013826612281444) (lf 31339772796967) (lf 31339772796967)) (node (lf 1761367) (lf 7674728330355460833316) (lf 1761367) (lf 1761367)) (lf 1040449)) (node (node (lf 120407060603027) (lf 8265042163909842763828) (lf 120407060603027) (lf 120407060603027)) (node (lf 12953575607) (lf 1103509462792863776) (lf 12953575607) (lf 12953575607)) (lf 123710025195735) (lf 3260715)) (node (node (lf 15235080355) (lf 9150639002936354357302) (lf 15235080355) (lf 15235080355)) (node (lf 57729259970569) (lf 7674476113383164837896) (lf 57729259970569) (lf 57729259970569)) (lf 1908841) (lf 3490139))) (node (node (node (lf 1122313) (lf 1008918473160097803) (lf 1122313) (lf 1122313)) (node (lf 6936768500368374268044) (lf 1026937270790029396) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1695947) (lf 8781559983183671934988) (lf 1695947) (lf 1695947)) (lf 2007219)) (node (node (lf 14161207443) (lf 9150611967044938924060) (lf 14161207443) (lf 14161207443)) (node (lf 35737953558581) (lf 136347898544240) (lf 35737953558581) (lf 35737953558581)) (node (lf 16711950551) (lf 7674728341350577111096) (lf 16711950551) (lf 16711950551)) (lf 3178761)) (node (node (lf 103914386186381) (lf 1008905280094470196) (lf 103914386186381) (lf 103914386186381)) (node (lf 869299194036617376) (lf 1103503965637296166) (lf 869299194036617376) (lf 869299194036617376)) (lf 15101321425) (lf 3473717)) (node (node (lf 8412526040113556504708) (lf 9150593972437638709312) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14027399365) (lf 7231862342004387381256) (lf 14027399365) (lf 14027399365)) (lf 16712016103) (lf 3441003))) (node (node (node (lf 1663115) (lf 1026938369496236043) (lf 1663115) (lf 1663115)) (node (lf 1450033) (lf 1008923971792142422) (lf 1450033) (lf 1450033)) (node (lf 12396716473473078771784) (lf 8560117993903508357140) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 8523800679)) (node (node (lf 152835740327954) (lf 9150539918246993887276) (lf 152835740327954) (lf 152835740327954)) (node (lf 1515701) (lf 1103512759717183496) (lf 1515701) (lf 1515701)) (lf 52232909840411) (lf 3326223)) (node (node (lf 12819095707) (lf 7822284278442500816950) (lf 12819095707) (lf 12819095707)) (node (lf 55530505183301) (lf 1103512762401538096) (lf 55530505183301) (lf 55530505183301)) (lf 15504007331) (lf 3227973)) (node (node (lf 12416589991) (lf 9150539933640156676168) (lf 12416589991) (lf 12416589991)) (node (lf 120410416439491) (lf 7674755336560062316552) (lf 120410416439491) (lf 120410416439491)) (lf 129207851638955) (lf 3408249)))) (node (node (node (node (lf 1204357) (lf 1008900880973791243) (lf 1204357) (lf 1204357)) (node (lf 1044936280432230536) (lf 9150620998433449492552) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 130306155323595) (lf 6051225687487578062860) (lf 130306155323595) (lf 130306155323595)) (lf 13503584177088541540430)) (node (node (lf 1302667) (lf 8456634379) (lf 1302667) (lf 1302667)) (node (lf 1466515) (lf 1026943867859796064) (lf 1466515) (lf 1466515)) (node (lf 14295916739) (lf 6789149504627947126816) (lf 14295916739) (lf 14295916739)) (lf 2007229)) (node (node (lf 1220745) (lf 819754095744565300) (lf 1220745) (lf 1220745)) (node (lf 12953559221) (lf 1103478675795738646) (lf 12953559221) (lf 12953559221)) (lf 15101304989) (lf 3244321)) (node (node (lf 15101075617) (lf 9150566945342316298294) (lf 15101075617) (lf 15101075617)) (node (lf 15503909065) (lf 1103509466953613406) (lf 15503909065) (lf 15503909065)) (lf 61029942616103) (lf 3391829))) (node (node (node (lf 2483134469) (lf 1008911876090232843) (lf 2483134469) (lf 2483134469)) (node (lf 1351106279510458404) (lf 9150639015030982262860) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 8707854109071898083468) (lf 7453232280287582666764) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 7583965233)) (node (node (lf 14027202705) (lf 918820094346887196) (lf 14027202705) (lf 14027202705)) (node (lf 34638307680279) (lf 1053967665586847844) (lf 34638307680279) (lf 34638307680279)) (node (lf 1827031) (lf 7010591501604692099110) (lf 1827031) (lf 1827031)) (lf 925793)) (node (node (lf 1286173) (lf 918833287546896436) (lf 1286173) (lf 1286173)) (node (lf 106115691372703) (lf 1103483074781839396) (lf 106115691372703) (lf 106115691372703)) (lf 122610245099679) (lf 3457325)) (node (node (lf 55528894341157) (lf 7527172407557188288576) (lf 55528894341157) (lf 55528894341157)) (node (lf 1477237857751474184) (lf 8559955857719852957704) (lf 1477237857751474184) (lf 1477237857751474184)) (lf 66528037642343) (lf 3342687))) (node (node (node (lf 17717329929) (lf 112157702848523) (lf 17717329929) (lf 17717329929)) (node (lf 8707709974640019669132) (lf 1035944470044786772) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1958095) (lf 6125012668180596998164) (lf 1958095) (lf 1958095)) (lf 1859795)) (node (node (lf 1220629) (lf 1116978477548830748) (lf 1220629) (lf 1220629)) (node (lf 1405158271937331252) (lf 1103469878763061256) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 15101239497) (lf 8191264197013148352568) (lf 15101239497) (lf 15101239497)) (lf 3293449)) (node (node (lf 103914386137229) (lf 1026919678603984948) (lf 103914386137229) (lf 103914386137229)) (node (lf 5570601027) (lf 1103483075184492586) (lf 5570601027) (lf 5570601027)) (lf 15101206689) (lf 3211577)) (node (node (lf 1324114369164140578) (lf 9150620994035402981440) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 15638077641) (lf 8191102041038283653128) (lf 15638077641) (lf 15638077641)) (lf 15638241481) (lf 3162479))) (node (node (node (lf 9887797112474035109892) (lf 119855223881739) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 167133284139057) (lf 9150611998930776129622) (lf 167133284139057) (lf 167133284139057)) (node (lf 123709085573321) (lf 7231844335302459260950) (lf 123709085573321) (lf 123709085573321)) (lf 7986798647)) (node (node (lf 1252047979033059346) (lf 9150593961442522431532) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 16711688377) (lf 1103475376589717516) (lf 16711688377) (lf 16711688377)) (lf 1558295504352788506) (lf 3211543)) (node (node (lf 14966841503) (lf 8486367065097252634678) (lf 14966841503) (lf 14966841503)) (node (lf 97926681079912863791333380) (lf 1103503966845255736) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 57731139264581) (lf 3162443)) (node (node (lf 15637880999) (lf 963880278936961096) (lf 15637880999) (lf 15637880999)) (node (lf 8043708269824413548682) (lf 8781695088973470040072) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1062978719843958954) (lf 3219847)))) (node (node (node (node (lf 1335435) (lf 94566456066059) (lf 1335435) (lf 1335435)) (node (lf 10994736873683535806474) (lf 1117002667207360584) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 121509793849485) (lf 7010456379322219577356) (lf 121509793849485) (lf 121509793849485)) (lf 131407344877774)) (node (node (lf 1695903) (lf 7895981168451274506268) (lf 1695903) (lf 1695903)) (node (lf 1387139475112869908) (lf 1035951068054077536) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 14698569875) (lf 7674674284960909033504) (lf 14698569875) (lf 14698569875)) (lf 134156258083004)) (node (node (lf 1515657) (lf 7822284277342989189172) (lf 1515657) (lf 1515657)) (node (lf 12685058205) (lf 1103509462121775126) (lf 12685058205) (lf 12685058205)) (lf 8265136760400524181660) (lf 3211559)) (node (node (lf 2885984291) (lf 1008906380545622070) (lf 2885984291) (lf 2885984291)) (node (lf 117661570236610) (lf 5534653800828964536328) (lf 117661570236610) (lf 117661570236610)) (lf 16577798375) (lf 3539285))) (node (node (node (lf 9463472261) (lf 954873077803057163) (lf 9463472261) (lf 9463472261)) (node (lf 97318390292645) (lf 8265105231896812109908) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449747535) (lf 7453313345080875483148) (lf 7449747535) (lf 7449747535)) (lf 974899)) (node (node (lf 1812111379) (lf 963856089681149980) (lf 1812111379) (lf 1812111379)) (node (lf 105015642841239) (lf 1053968764158951526) (lf 105015642841239) (lf 105015642841239)) (node (lf 14967038163) (lf 8191183122324250886182) (lf 14967038163) (lf 14967038163)) (lf 3187075)) (node (node (lf 18143888187405) (lf 8265105214304626065460) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738356228129) (lf 1103503965503078436) (lf 35738356228129) (lf 35738356228129)) (lf 1008928926708908190) (lf 3211569)) (node (node (lf 125906229436579) (lf 8412634137495366893632) (lf 125906229436579) (lf 125906229436579)) (node (lf 15638012101) (lf 5903651732698609958920) (lf 15638012101) (lf 15638012101)) (lf 62129454227529) (lf 3424613))) (node (node (node (lf 1646729) (lf 1008922871206674443) (lf 1646729) (lf 1646729)) (node (lf 12819243183) (lf 1053958869493825620) (lf 12819243183) (lf 12819243183)) (node (lf 62128917192783) (lf 6051252713483388846100) (lf 62128917192783) (lf 62128917192783)) (lf 2040053)) (node (node (lf 10537312403) (lf 9150395803058917769260) (lf 10537312403) (lf 10537312403)) (node (lf 12953526455) (lf 1103478674856214536) (lf 12953526455) (lf 12953526455)) (node (lf 1745097) (lf 8781695115361749106744) (lf 1745097) (lf 1745097)) (lf 3244301)) (node (node (lf 8117414157133615939724) (lf 9150620987438333214772) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 14161584323) (lf 1103509463463952426) (lf 14161584323) (lf 14161584323)) (lf 7181475939) (lf 3162431)) (node (node (lf 15503581351) (lf 1116998269160849472) (lf 15503581351) (lf 15503581351)) (node (lf 1663051) (lf 7231952413996934955016) (lf 1663051) (lf 1663051)) (lf 61030076604459) (lf 3457393))) (node (node (node (lf 112711552966797) (lf 1117015860944044043) (lf 112711552966797) (lf 112711552966797)) (node (lf 12953460881) (lf 9150639020528540401750) (lf 12953460881) (lf 12953460881)) (node (lf 123709085524113) (lf 7674728322658879438870) (lf 123709085524113) (lf 123709085524113)) (lf 16712130743)) (node (node (lf 14429708439) (lf 1035922479812231212) (lf 14429708439) (lf 14429708439)) (node (lf 12819259547) (lf 1103503963892465676) (lf 12819259547) (lf 12819259547)) (lf 122610245001371) (lf 3326231)) (node (node (lf 158336117375009) (lf 7527172402059630149686) (lf 158336117375009) (lf 158336117375009)) (node (lf 125908377182403) (lf 1103509464806129726) (lf 125908377182403) (lf 125908377182403)) (lf 13134550210374361710628) (lf 3342667)) (node (node (lf 15637815461) (lf 981894678385999944) (lf 15637815461) (lf 15637815461)) (node (lf 8634058124478159274122) (lf 6051198665889813790732) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 15906726061) (lf 864776899690758172))))) (node (node (node (node (node (lf 155653) (lf 85769423388683) (lf 155653) (lf 155653)) (node (lf 15637881009) (lf 9150593976835685220424) (lf 15637881009) (lf 15637881009)) (node (lf 44535388872717) (lf 7010429357724455305228) (lf 44535388872717) (lf 44535388872717)) (lf 62129856929895)) (node (node (lf 7527046286980775231620) (lf 126451354222603) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12282405043) (lf 1008926171754922074) (lf 12282405043) (lf 12282405043)) (node (lf 1008921229322158224) (lf 7010483408616565243930) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 2039929)) (node (node (lf 1319063) (lf 7379517383576880857140) (lf 1319063) (lf 1319063)) (node (lf 104466222497946) (lf 1103478675661520916) (lf 104466222497946) (lf 104466222497946)) (lf 999919527894007962) (lf 3326235)) (node (node (lf 10805813393) (lf 918834387998048310) (lf 10805813393) (lf 10805813393)) (node (lf 8412670172896167502018) (lf 1103512763743715396) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 128108474179749) (lf 3539277))) (node (node (node (lf 873787397950750852) (lf 1026919677798285323) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 15771984035) (lf 963882478899740748) (lf 15771984035) (lf 15771984035)) (node (lf 130306155323533) (lf 6789122472035066576908) (lf 130306155323533) (lf 130306155323533)) (lf 62129856913489)) (node (node (lf 11879456909) (lf 819740901605031964) (lf 11879456909) (lf 11879456909)) (node (lf 9002857885867424759956) (lf 1117015861346893920) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 186922681532436) (lf 7453250307880231714852) (lf 186922681532436) (lf 186922681532436)) (lf 1040505)) (node (node (lf 1270064574753816586) (lf 864790092018352180) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 1432213955031851062) (lf 1103483074513403936) (lf 1432213955031851062) (lf 1432213955031851062)) (lf 52232909938767) (lf 3162411)) (node (node (lf 15235063971) (lf 9150620988537844842550) (lf 15235063971) (lf 15235063971)) (node (lf 1646665) (lf 6789032397843495747592) (lf 1646665) (lf 1646665)) (lf 16040911015) (lf 3391835))) (node (node (node (lf 11074183301) (lf 1117002666804314123) (lf 11074183301) (lf 11074183301)) (node (lf 130304007577741) (lf 9150593983432754987092) (lf 130304007577741) (lf 130304007577741)) (node (lf 1712335) (lf 7674728317161321299980) (lf 1712335) (lf 1712335)) (lf 2023669)) (node (node (lf 14161191059) (lf 1008892086894460956) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925142) (lf 1117021358502314090) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101255893) (lf 8560118005998136262698) (lf 15101255893) (lf 15101255893)) (lf 3350935)) (node (node (lf 86322065875085) (lf 9150566944242804670516) (lf 86322065875085) (lf 86322065875085)) (node (lf 869299194305118384) (lf 1103486373450989606) (lf 869299194305118384) (lf 869299194305118384)) (lf 53332689952801) (lf 3375413)) (node (node (lf 15369412773) (lf 9150548936441364922432) (lf 15369412773) (lf 15369412773)) (node (lf 1908937) (lf 7674566185375712411656) (lf 1908937) (lf 1908937)) (lf 136904835916005) (lf 3309929))) (node (node (node (lf 1155211) (lf 1117009265149542484) (lf 1155211) (lf 1155211)) (node (lf 12819226791) (lf 8412724221582542372950) (lf 12819226791) (lf 12819226791)) (node (lf 12396644407632502292552) (lf 6789149498030877360148) (lf 12396644407632502292552) (lf 12396644407632502292552)) (lf 8523817079)) (node (node (lf 14295670933) (lf 819749698637578284) (lf 14295670933) (lf 14295670933)) (node (lf 12953526453) (lf 1103496267042521096) (lf 12953526453) (lf 12953526453)) (lf 2040009) (lf 3244303)) (node (node (lf 12819112095) (lf 1116991672091082804) (lf 12819112095) (lf 12819112095)) (node (lf 14161633475) (lf 1103496269726875696) (lf 14161633475) (lf 14161633475)) (lf 15369789603) (lf 3547567)) (node (node (lf 12416508069) (lf 9150503904843137646664) (lf 12416508069) (lf 12416508069)) (node (lf 120410416455883) (lf 7453367386077380771848) (lf 120410416455883) (lf 120410416455883)) (lf 130307900137643) (lf 3539315)))) (node (node (node (node (lf 286739) (lf 918828887084204043) (lf 286739) (lf 286739)) (node (lf 1044936280432230564) (lf 9150611991234194735176) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1495239061920055308) (lf 8191020978444014092300) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 69826438324327)) (node (node (lf 1302673) (lf 128651317035019) (lf 1302673) (lf 1302673)) (node (lf 1499315) (lf 119855224062042) (lf 1499315) (lf 1499315)) (node (lf 6107603027) (lf 6789149501329412243482) (lf 6107603027) (lf 6107603027)) (lf 1121531563521933496)) (node (node (lf 10805747849) (lf 8043600170231632674868) (lf 10805747849) (lf 10805747849)) (node (lf 1548469) (lf 1103469879702585366) (lf 1548469) (lf 1548469)) (lf 14832853149) (lf 3522845)) (node (node (lf 123705863938193) (lf 8265105215404137693238) (lf 123705863938193) (lf 123705863938193)) (node (lf 8412670172895966150788) (lf 1103512764146368586) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 9003074083391570215076) (lf 3293521))) (node (node (node (lf 2483101701) (lf 98964502642699) (lf 2483101701) (lf 2483101701)) (node (lf 26941055131661) (lf 1008918475173527628) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707800064226900869260) (lf 8560009903114404757516) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 62129856716849)) (node (node (lf 14026940553) (lf 9150449837458353291292) (lf 14026940553) (lf 14026940553)) (node (lf 34638441930791) (lf 1035953267077333092) (lf 34638441930791) (lf 34638441930791)) (node (lf 1540295950055694418) (lf 8781559996377811468324) (lf 1540295950055694418) (lf 1540295950055694418)) (lf 991345)) (node (node (lf 14698127515) (lf 8412616116499787612212) (lf 14698127515) (lf 14698127515)) (node (lf 12953575599) (lf 1103473179177041956) (lf 12953575599) (lf 12953575599)) (lf 123710025195727) (lf 3309867)) (node (node (lf 12013887651) (lf 1116992771199991862) (lf 12013887651) (lf 12013887651)) (node (lf 57729796874249) (lf 8190984947447971807240) (lf 57729796874249) (lf 57729796874249)) (lf 62129454243941) (lf 3539291))) (node (node (node (lf 17716813828) (lf 1026932871938015243) (lf 17716813828) (lf 17716813828)) (node (lf 8707709976289488486564) (lf 9150611997831264501844) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14966972619) (lf 8191291194421656813580) (lf 14966972619) (lf 14966972619)) (lf 2023651)) (node (node (lf 12013756563) (lf 1026906485403975708) (lf 12013756563) (lf 12013756563)) (node (lf 66524279136309) (lf 1103458883646619656) (lf 66524279136309) (lf 66524279136309)) (node (lf 1843415) (lf 8191237175415384080440) (lf 1843415) (lf 1843415)) (lf 3211529)) (node (node (lf 88521223348365) (lf 9150593965840568942644) (lf 88521223348365) (lf 88521223348365)) (node (lf 869298094524989600) (lf 1103509463195516966) (lf 869298094524989600) (lf 869298094524989600)) (lf 15101321377) (lf 3506485)) (node (node (lf 161631833481250) (lf 1008911878103760960) (lf 161631833481250) (lf 161631833481250)) (node (lf 114912455598217) (lf 7674584199774221926408) (lf 114912455598217) (lf 114912455598217)) (lf 15638257865) (lf 3457387))) (node (node (node (lf 1155085) (lf 1117010363385823243) (lf 1155085) (lf 1155085)) (node (lf 62126769446957) (lf 9150593984532266614870) (lf 62126769446957) (lf 62126769446957)) (node (lf 12396716473473078755400) (lf 7674728321559367811092) (lf 12396716473473078755400) (lf 12396716473473078755400)) (lf 8523800663)) (node (node (lf 152837887811602) (lf 9150566939844758159404) (lf 152837887811602) (lf 152837887811602)) (node (lf 16711622837) (lf 1103463281961631756) (lf 16711622837) (lf 16711622837)) (lf 1558297154224275530) (lf 3195157)) (node (node (lf 14966579355) (lf 7896071254737473241142) (lf 14966579355) (lf 14966579355)) (node (lf 55531042054213) (lf 1103489673193881656) (lf 55531042054213) (lf 55531042054213)) (lf 15772442819) (lf 3408201)) (node (node (lf 11879637129) (lf 954873080621727816) (lf 11879637129) (lf 11879637129)) (node (lf 129206509461699) (lf 8191264170624869285896) (lf 129206509461699) (lf 129206509461699)) (lf 1071986469458690250) (lf 3449251)))) (node (node (node (node (lf 1335429) (lf 1053936877918584843) (lf 1335429) (lf 1335429)) (node (lf 1044936280432214152) (lf 1053952271484534856) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 114912724082829) (lf 6125012663782550487052) (lf 114912724082829) (lf 114912724082829)) (lf 13503584176538450182222)) (node (node (lf 1433739) (lf 9329164400) (lf 1433739) (lf 1433739)) (node (lf 1482805) (lf 1026943868799320160) (lf 1482805) (lf 1482805)) (node (lf 14698602707) (lf 7231871362397781671968) (lf 14698602707) (lf 14698602707)) (lf 1941725)) (node (node (lf 1515669) (lf 9150404814656219037748) (lf 1515669) (lf 1515669)) (node (lf 12953559213) (lf 1103486372377247766) (lf 12953559213) (lf 12953559213)) (lf 14832804045) (lf 3277089)) (node (node (lf 123708011454609) (lf 8412724203990356328502) (lf 123708011454609) (lf 123708011454609)) (node (lf 15503843523) (lf 1103512765488545886) (lf 15503843523) (lf 15503843523)) (lf 15638257891) (lf 3424597))) (node (node (node (lf 4630618117) (lf 1053947873035026443) (lf 4630618117) (lf 4630618117)) (node (lf 1351106279510458380) (lf 1117004865827897420) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1695823) (lf 7453250294686092181516) (lf 1695823) (lf 1695823)) (lf 13577312605488242360368)) (node (node (lf 7674638256168252833928) (lf 954848890426392604) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 34638307581975) (lf 1117018059967430756) (lf 34638307581975) (lf 34638307581975)) (node (lf 14967038103) (lf 7231952430489609371686) (lf 14967038103) (lf 14967038103)) (lf 925761)) (node (node (lf 18143888236565) (lf 9150503893848021368884) (lf 18143888236565) (lf 18143888236565)) (node (lf 864796144030826654) (lf 1103486373316771876) (lf 864796144030826654) (lf 864796144030826654)) (lf 1008928926708973774) (lf 3506477)) (node (node (lf 11611185315) (lf 900825486107148352) (lf 11611185315) (lf 11611185315)) (node (lf 12101532530700077006856) (lf 5903633718300100444168) (lf 12101532530700077006856) (lf 12101532530700077006856)) (lf 62129454243913) (lf 3514795))) (node (node (node (lf 1122437) (lf 1117004865827602443) (lf 1122437) (lf 1122437)) (node (lf 8707709976289488437388) (lf 1035944470984310868) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16040845519) (lf 6789095454835348815892) (lf 16040845519) (lf 16040845519)) (lf 1859763)) (node (node (lf 46732801187861) (lf 85770363600924) (lf 46732801187861) (lf 46732801187861)) (node (lf 1405189058732695606) (lf 1103472077786349576) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 16711950549) (lf 8560199078488010473528) (lf 16711950549) (lf 16711950549)) (lf 3326217)) (node (node (lf 6936696433977169445004) (lf 9150611980239078457396) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 6644342851) (lf 1103489672254357546) (lf 6644342851) (lf 6644342851)) (lf 1013431976714698912) (lf 3227961)) (node (node (lf 11745419427) (lf 9150639008433912496192) (lf 11745419427) (lf 11745419427)) (node (lf 14027399305) (lf 7453250292487068925960) (lf 14027399305) (lf 14027399305)) (lf 16712016073) (lf 3285391))) (node (node (node (lf 9887797121270128132100) (lf 1026943867054456843) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1369155863667154988) (lf 1026938371241181270) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 123709085556937) (lf 6789149499130388987926) (lf 123709085556937) (lf 123709085556937)) (lf 7986667575)) (node (node (lf 12282159251) (lf 1008900882987483180) (lf 12282159251) (lf 12282159251)) (node (lf 16711688377) (lf 1103478675124649996) (lf 16711688377) (lf 16711688377)) (lf 12765570287405265141786) (lf 3227927)) (node (node (lf 1318945) (lf 864791191529979958) (lf 1318945) (lf 1318945)) (node (lf 125907571876035) (lf 1103509464403476536) (lf 125907571876035) (lf 125907571876035)) (lf 57731139018789) (lf 3195211)) (node (node (lf 15637733513) (lf 9150548940839411433544) (lf 15637733513) (lf 15637733513)) (node (lf 8634004080183119200394) (lf 5534689831825006821388) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1071985919098699946) (lf 3416479)))) (node (node (node (node (lf 1597579) (lf 900818886352863243) (lf 1597579) (lf 1597579)) (node (lf 1342130965958639626) (lf 8486457149184428113996) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 130305886871693) (lf 7231817308207136849932) (lf 130305886871693) (lf 130305886871693)) (lf 131407344877742)) (node (node (lf 1695919) (lf 8486276978811053899804) (lf 1695919) (lf 1695919)) (node (lf 1387137825643986964) (lf 1053965465624068192) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1744981) (lf 8781478929385495396384) (lf 1744981) (lf 1744981)) (lf 8523735103)) (node (node (lf 828750302433935496) (lf 7896071253637961613364) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 12684992669) (lf 1103469879971020826) (lf 12684992669) (lf 12684992669)) (lf 1826911) (lf 3227943)) (node (node (lf 2886000675) (lf 8486529194683838267446) (lf 2886000675) (lf 2886000675)) (node (lf 126457663258818) (lf 5682227753418909384712) (lf 126457663258818) (lf 126457663258818)) (lf 15638257831) (lf 3359063))) (node (node (node (lf 13221568645) (lf 1008916274136809483) (lf 13221568645) (lf 13221568645)) (node (lf 97318390292621) (lf 9150548947436481200212) (lf 97318390292621) (lf 97318390292621)) (node (lf 6375989323) (lf 7674674273965792755724) (lf 6375989323) (lf 6375989323)) (lf 811091)) (node (node (lf 1812127763) (lf 9150548916650155622428) (lf 1812127763) (lf 1812127763)) (node (lf 100617327796375) (lf 9150639029324633423974) (lf 100617327796375) (lf 100617327796375)) (node (lf 14430134423) (lf 8560118003799113007142) (lf 14430134423) (lf 14430134423)) (lf 3195139)) (node (node (lf 1279039888305635340) (lf 8412679166894570913844) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 35738356162593) (lf 1103509463061299236) (lf 35738356162593) (lf 35738356162593)) (lf 1008928926440472734) (lf 3244337)) (node (node (lf 12148121765) (lf 9150503900445091135552) (lf 12148121765) (lf 12148121765)) (node (lf 13490495625) (lf 7453178234893030866952) (lf 13490495625) (lf 13490495625)) (lf 66527500738633) (lf 3457381))) (node (node (node (lf 106507) (lf 1035944471856726100) (lf 106507) (lf 106507)) (node (lf 16040468655) (lf 1117009263874408532) (lf 16040468655) (lf 16040468655)) (node (lf 53331750395977) (lf 6125039689778361270292) (lf 53331750395977) (lf 53331750395977)) (lf 2007269)) (node (node (lf 12147925139) (lf 8264961094718503436332) (lf 12147925139) (lf 12147925139)) (node (lf 12953526455) (lf 1103483072902791176) (lf 12953526455) (lf 12953526455)) (lf 2040021) (lf 3260685)) (node (node (lf 8117414155484147122316) (lf 1053941276368257076) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15235326147) (lf 1103512761998884906) (lf 15235326147) (lf 15235326147)) (lf 7181492323) (lf 3244351)) (node (node (lf 15503646887) (lf 8043699260418551283784) (lf 15503646887) (lf 15503646887)) (node (lf 58829979623499) (lf 7674674271766769500168) (lf 58829979623499) (lf 58829979623499)) (lf 1630363545429098570) (lf 3482023))) (node (node (node (lf 6346382602072256233604) (lf 123153758814219) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 864788446912544912) (lf 1117010363386036310) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1008921229322191048) (lf 8191237156723686408214) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 16577781975)) (node (node (lf 14429905047) (lf 9150620983040286703660) (lf 14429905047) (lf 14429905047)) (node (lf 12819194011) (lf 1103509461450686476) (lf 12819194011) (lf 12819194011)) (lf 999920078253867210) (lf 3162395)) (node (node (lf 1297089473536073756) (lf 7822320307239519846454) (lf 1297089473536073756) (lf 1297089473536073756)) (node (lf 125907840344261) (lf 1103492972534120516) (lf 125907840344261) (lf 125907840344261)) (lf 1603336999258325028) (lf 3375437)) (node (node (lf 12416491657) (lf 8412724213885960978504) (lf 12416491657) (lf 12416491657)) (node (lf 1679437) (lf 6124985642184786214924) (lf 1679437) (lf 1679437)) (lf 15906676941) (lf 963856087935844363))))) (node (node (node (node (node (lf 286725) (lf 1116978478823964700) (lf 286725) (lf 286725)) (node (lf 15637815433) (lf 1008916276150272072) (lf 15637815433) (lf 15637815433)) (node (lf 1495239061920104516) (lf 7231790286609372577804) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 69826572574827)) (node (node (lf 647179) (lf 126452293746699) (lf 647179) (lf 647179)) (node (lf 1482931) (lf 9150612001129799385178) (lf 1482931) (lf 1482931)) (node (lf 1008921229187940496) (lf 7231844337501482516506) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 8121032761)) (node (node (lf 12416376969) (lf 7527091336166825705524) (lf 12416376969) (lf 12416376969)) (node (lf 103366039781530) (lf 1103486372243030036) (lf 103366039781530) (lf 103366039781530)) (lf 15101305051) (lf 3440925)) (node (node (lf 12953329821) (lf 7896161326730020814902) (lf 12953329821) (lf 12953329821)) (node (lf 7822338331541218279556) (lf 1103496271471706186) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 9003074085041039229124) (lf 3178833))) (node (node (node (lf 1089541) (lf 1035926879670681652) (lf 1089541) (lf 1089541)) (node (lf 8633859947400709554314) (lf 9150566957436944203852) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130305886822541) (lf 7010483400919983849484) (lf 130305886822541) (lf 130305886822541)) (lf 62129856913457)) (node (node (lf 14026940557) (lf 9150404801462079504412) (lf 14026940557) (lf 14026940557)) (node (lf 9002857885867424645268) (lf 8634112179761805312100) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14295802005) (lf 8191120070829955956772) (lf 14295802005) (lf 14295802005)) (lf 1040497)) (node (node (lf 120407194837147) (lf 9150449850652492824628) (lf 120407194837147) (lf 120407194837147)) (node (lf 174830805057599) (lf 1103489671583268896) (lf 174830805057599) (lf 174830805057599)) (lf 69825364451415) (lf 3195179)) (node (node (lf 11476983971) (lf 1035927978309894198) (lf 11476983971) (lf 11476983971)) (node (lf 57729796874309) (lf 7231754255613330292744) (lf 57729796874309) (lf 57729796874309)) (lf 16577781927) (lf 3440987))) (node (node (node (lf 13221666949) (lf 954875276826345483) (lf 13221666949) (lf 13221666949)) (node (lf 103915460010125) (lf 1008922873220038740) (lf 103915460010125) (lf 103915460010125)) (node (lf 14966989007) (lf 8560172032700990390284) (lf 14966989007) (lf 14966989007)) (lf 2007267)) (node (node (lf 10403111059) (lf 8486529180390187106332) (lf 10403111059) (lf 10403111059)) (node (lf 9076626847213796245654) (lf 128651317084266) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1761493) (lf 8560199070791429079082) (lf 1761493) (lf 1761493)) (lf 3482023)) (node (node (lf 103914386186389) (lf 8486511179185817124916) (lf 103914386186389) (lf 103914386186389)) (node (lf 869299194305118368) (lf 1103489671985922086) (lf 869299194305118368) (lf 869299194305118368)) (lf 6510338081) (lf 3391797)) (node (node (lf 15369281669) (lf 9150566950839874437184) (lf 15369281669) (lf 15369281669)) (node (lf 1646729) (lf 8560009900915381501960) (lf 1646729) (lf 1646729)) (lf 15638257893) (lf 3342697))) (node (node (node (lf 1269899) (lf 116556688949259) (lf 1269899) (lf 1269899)) (node (lf 16040452263) (lf 8486511197877514797142) (lf 16040452263) (lf 16040452263)) (node (lf 12396716465226540220488) (lf 7231952420594004721684) (lf 12396716465226540220488) (lf 12396716465226540220488)) (lf 8121147495)) (node (node (lf 7822230220957683957892) (lf 8486367059599694495788) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12953526453) (lf 1103503963624030216) (lf 12953526453) (lf 12953526453)) (lf 1117015867253227720) (lf 3260687)) (node (node (lf 14966595743) (lf 7379562420672666271798) (lf 14966595743) (lf 14966595743)) (node (lf 1613893) (lf 1103503966308384816) (lf 1613893) (lf 1613893)) (lf 15772475619) (lf 3178821)) (node (node (lf 11208532105) (lf 918844283602698312) (lf 11208532105) (lf 11208532105)) (node (lf 129206375243971) (lf 7674728314962298044424) (lf 129206375243971) (lf 129206375243971)) (lf 131407411962059) (lf 3252619)))) (node (node (node (node (lf 9518817198302440800260) (lf 918828891312324652) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 1044931881714614408) (lf 1026930674659786824) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 114912724082885) (lf 8559955859918876213260) (lf 114912724082885) (lf 114912724082885)) (lf 61030076833871)) (node (node (lf 1433745) (lf 136347495825419) (lf 1433745) (lf 1433745)) (node (lf 12282388627) (lf 1117012562812010586) (lf 12282388627) (lf 12282388627)) (node (lf 6107619411) (lf 7453250302382673575962) (lf 6107619411) (lf 6107619411)) (lf 2007277)) (node (node (lf 12416458901) (lf 8264961099116549947444) (lf 12416458901) (lf 12416458901)) (node (lf 1548461) (lf 1103472078725873686) (lf 1548461) (lf 1548461)) (lf 15101305045) (lf 3178785)) (node (node (lf 123708011454621) (lf 963870383332311094) (lf 123708011454621) (lf 123708011454621)) (node (lf 8412670172896167501956) (lf 1103509466014089296) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 9003074085041038983332) (lf 3342673))) (node (node (node (lf 4630585349) (lf 1008906378532012043) (lf 4630585349) (lf 4630585349)) (node (lf 24741897609229) (lf 8486529206778466173004) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854109071898132620) (lf 7231862344203410636812) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 7584161873)) (node (node (lf 11879587985) (lf 9150485866255372320796) (lf 11879587985) (lf 11879587985)) (node (lf 34638441930775) (lf 1053967664647323748) (lf 34638441930775) (lf 34638441930775)) (node (lf 1540295949585891350) (lf 6789167522324991524902) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 991329)) (node (node (lf 14698143899) (lf 8486403092794760036404) (lf 14698143899) (lf 14698143899)) (node (lf 12953575583) (lf 1103475378200330276) (lf 12953575583) (lf 12953575583)) (lf 123710025162959) (lf 3375405)) (node (node (lf 8338730055520019054755) (lf 100064014762038) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1477237857751474244) (lf 8559919828922833928200) (lf 1477237857751474244) (lf 1477237857751474244)) (lf 66527500755045) (lf 3277151))) (node (node (node (lf 145140366778372) (lf 1026932874555457612) (lf 145140366778372) (lf 145140366778372)) (node (lf 8707655931444491223180) (lf 1026937271729553492) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16040714443) (lf 8560226075896518934540) (lf 16040714443) (lf 16040714443)) (lf 2023635)) (node (node (lf 14161240211) (lf 1035913683719208988) (lf 14161240211) (lf 14161240211)) (node (lf 66524816023607) (lf 1103463281693196296) (lf 66524816023607) (lf 66524816023607)) (node (lf 1761481) (lf 8560172056890246201400) (lf 1761481) (lf 1761481)) (lf 3227913)) (node (node (lf 103914654638221) (lf 1008905281033994292) (lf 103914654638221) (lf 103914654638221)) (node (lf 1597507) (lf 1103512761730449446) (lf 1597507) (lf 1597507)) (lf 123710025113761) (lf 3522869)) (node (node (lf 161635054706722) (lf 1026926275673751616) (lf 161635054706722) (lf 161635054706722)) (node (lf 15638012101) (lf 6789149491433807593480) (lf 15638012101) (lf 15638012101)) (lf 136904835899593) (lf 3506539))) (node (node (node (lf 42334217805837) (lf 1008926169741606923) (lf 42334217805837) (lf 42334217805837)) (node (lf 167130062790700) (lf 1008923972731666518) (lf 167130062790700) (lf 167130062790700)) (node (lf 114912858317001) (lf 7674755343157132083220) (lf 114912858317001) (lf 114912858317001)) (lf 8523800631)) (node (node (lf 1252047979033059346) (lf 8486511174787770613804) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 16711622837) (lf 1103472078054785036) (lf 16711622837) (lf 16711622837)) (lf 1558297154224275482) (lf 3227925)) (node (node (lf 12819095703) (lf 8043645207327418089526) (lf 12819095703) (lf 12819095703)) (node (lf 55531042086981) (lf 1103492971728814136) (lf 55531042086981) (lf 55531042086981)) (lf 15772442787) (lf 3457353)) (node (node (lf 15637815463) (lf 8043744296414825070664) (lf 15637815463) (lf 15637815463)) (node (lf 129207314800843) (lf 8560199052099731406856) (lf 129207314800843) (lf 129207314800843)) (lf 1071986469458690218) (lf 3539321)))) (node (node (node (node (lf 1597573) (lf 94565516541963) (lf 1597573) (lf 1597573)) (node (lf 1400875) (lf 1117002666804641864) (lf 1400875) (lf 1400875)) (node (lf 130305886871749) (lf 6272586616372495335436) (lf 130305886871749) (lf 130305886871749)) (lf 131407411994831)) (node (node (lf 1695883) (lf 136347898544139) (lf 1695883) (lf 1695883)) (node (lf 31339638464533) (lf 8634112177562782056544) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430134419) (lf 7453232291282698944544) (lf 14430134419) (lf 14430134419)) (lf 1941693)) (node (node (lf 1319049) (lf 819754096684089396) (lf 1319049) (lf 1319049)) (node (lf 12953559197) (lf 1103489670912180246) (lf 12953559197) (lf 12953559197)) (lf 14832803997) (lf 3293473)) (node (node (lf 1335331) (lf 1008906379606097974) (lf 1335331) (lf 1335331)) (node (lf 15503909059) (lf 1103512766159634536) (lf 15503909059) (lf 15503909059)) (lf 16040927463) (lf 3473749))) (node (node (node (lf 4630683653) (lf 105561572507659) (lf 4630683653) (lf 4630683653)) (node (lf 1351104630041640972) (lf 112158642667596) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5436465227) (lf 8191120057635816423436) (lf 5436465227) (lf 5436465227)) (lf 974947)) (node (node (lf 1204243) (lf 8265105201110486532124) (lf 1204243) (lf 1204243)) (node (lf 105015777091751) (lf 125352782200932) (lf 105015777091751) (lf 105015777091751)) (node (lf 2023639) (lf 7453313359374526644262) (lf 2023639) (lf 2023639)) (lf 794689)) (node (node (lf 18143888236557) (lf 954862084565925940) (lf 18143888236557) (lf 18143888236557)) (node (lf 1581121) (lf 1103489671851704356) (lf 1581121) (lf 1581121)) (lf 8265145767599913156766) (lf 3522861)) (node (node (lf 12148056227) (lf 9150485886046581620800) (lf 12148056227) (lf 12148056227)) (node (lf 14027399365) (lf 7674521149379438624776) (lf 14027399365) (lf 14027399365)) (lf 66527500755017) (lf 3375461))) (node (node (node (lf 13490069641) (lf 112158642372619) (lf 13490069641) (lf 13490069641)) (node (lf 11879702699) (lf 1053958868554301524) (lf 11879702699) (lf 11879702699)) (node (lf 1712209) (lf 7010456383720266088468) (lf 1712209) (lf 1712209)) (lf 1728691)) (node (node (lf 46732801122309) (lf 1116978477951549468) (lf 46732801122309) (lf 46732801122309)) (node (lf 1405189058732695604) (lf 1103473177297993736) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 1843413) (lf 8560226100085774745656) (lf 1843413) (lf 1843413)) (lf 3178765)) (node (node (lf 8117288054694580748428) (lf 1026919679543509044) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1614019) (lf 1103496269324222506) (lf 1614019) (lf 1614019)) (lf 1859683) (lf 3277113)) (node (node (lf 15503515811) (lf 1116998268758130752) (lf 15503515811) (lf 15503515811)) (node (lf 128107132035209) (lf 7674611221371986198536) (lf 128107132035209) (lf 128107132035209)) (lf 1117020816129425608) (lf 3309935))) (node (node (node (lf 112710479126669) (lf 1053965465221333003) (lf 112710479126669) (lf 112710479126669)) (node (lf 12953460911) (lf 1035945569556414550) (lf 12953460911) (lf 12953460911)) (node (lf 114912724066449) (lf 7674674279463350894614) (lf 114912724066449) (lf 114912724066449)) (lf 16712130791)) (node (node (lf 14429642899) (lf 1026915280557473836) (lf 14429642899) (lf 14429642899)) (node (lf 12819341483) (lf 1103489670241091596) (lf 12819341483) (lf 12819341483)) (lf 122610245066955) (lf 3277079)) (node (node (lf 158333969637404) (lf 9150449851752004452406) (lf 158333969637404) (lf 158333969637404)) (node (lf 117111747289283) (lf 1103512762938409016) (lf 117111747289283) (lf 117111747289283)) (lf 1603338648727339076) (lf 3244363)) (node (node (lf 12416589989) (lf 963880279876485192) (lf 12416589989) (lf 12416589989)) (node (lf 8634058124478226456714) (lf 5682263784414951669772) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 15906726117) (lf 3383707)))) (node (node (node (node (lf 1335443) (lf 918833289358835764) (lf 1335443) (lf 1335443)) (node (lf 15772000427) (lf 954875278705459276) (lf 15772000427) (lf 15772000427)) (node (lf 130306155323589) (lf 7453178237092054122508) (lf 130306155323589) (lf 130306155323589)) (lf 1076488969238724782)) (node (node (lf 927837191354318986) (lf 8486313007608072929308) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 1387139475112755220) (lf 1053965466563592288) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 186922681647172) (lf 7674728328156437577760) (lf 186922681647172) (lf 186922681647172)) (lf 8523604031)) (node (node (lf 1269787) (lf 8043645206227906461748) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 1103478676064174106) (lf 1564735) (lf 1564735)) (lf 53332690034775) (lf 3260711)) (node (node (lf 11208532131) (lf 1026920778115612726) (lf 11208532131) (lf 11208532131)) (node (lf 126458200129730) (lf 5903588682303826657288) (lf 126458200129730) (lf 126458200129730)) (lf 16040911075) (lf 3424599))) (node (node (node (lf 10000375941) (lf 1026930672914726923) (lf 10000375941) (lf 10000375941)) (node (lf 95119232770189) (lf 9150566961834990714964) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449731147) (lf 8191183108030599725068) (lf 7449731147) (lf 7449731147)) (lf 811059)) (node (node (lf 10134659219) (lf 8486511165991677591580) (lf 10134659219) (lf 10134659219)) (node (lf 105015642742935) (lf 1117019159479058534) (lf 105015642742935) (lf 105015642742935)) (node (lf 16577716439) (lf 8781478932684030279718) (lf 16577716439) (lf 16577716439)) (lf 3219847)) (node (node (lf 1279038238836817932) (lf 963869283820683316) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 35737953509409) (lf 1103512761596231716) (lf 35737953509409) (lf 35737953509409)) (lf 1004422578034032798) (lf 3260721)) (node (node (lf 11611185285) (lf 954868681635692608) (lf 11611185285) (lf 11611185285)) (node (lf 1712329) (lf 6125039683181291503624) (lf 1712329) (lf 1712329)) (lf 66528037642313) (lf 3506533))) (node (node (node (lf 221195) (lf 1053958868151468043) (lf 221195) (lf 221195)) (node (lf 11745452199) (lf 116556689178708) (lf 11745452199) (lf 11745452199)) (node (lf 62127843418185) (lf 6789122476433113088020) (lf 62127843418185) (lf 62127843418185)) (lf 2007253)) (node (node (lf 10537312389) (lf 8412535047308448284716) (lf 10537312389) (lf 10537312389)) (node (lf 136902151184567) (lf 1103486371437723656) (lf 136902151184567) (lf 136902151184567)) (lf 16711950537) (lf 3326221)) (node (node (lf 8117414157133615890572) (lf 9150639001836842729524) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1663171) (lf 1103483075587145776) (lf 1663171) (lf 1663171)) (lf 15504023779) (lf 3277119)) (node (node (lf 127005875364007) (lf 8412634141893413404744) (lf 127005875364007) (lf 127005875364007)) (node (lf 99739700883462732043010058) (lf 8191183105831576469512) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1630363545428901930) (lf 3359091))) (node (node (node (lf 7526974222789667537028) (lf 125351842578443) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1466419) (lf 117656200806486) (lf 1466419) (lf 1466419)) (node (lf 8265082710607389065360) (lf 6051252716781923729434) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 16577781943)) (node (node (lf 963870386419851410) (lf 1116987273641852972) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12013887643) (lf 1103512759985618956) (lf 12013887643) (lf 12013887643)) (lf 999920078253867162) (lf 3195163)) (node (node (lf 10805829789) (lf 9150485880549023481910) (lf 10805829789) (lf 10805829789)) (node (lf 125907571875973) (lf 1103496271069052996) (lf 125907571875973) (lf 125907571875973)) (lf 1603338648727093284) (lf 3440973)) (node (node (lf 15637880997) (lf 8486511190180933402696) (lf 15637880997) (lf 15637880997)) (node (lf 44535388921925) (lf 6272559594774731063308) (lf 44535388921925) (lf 44535388921925)) (lf 15906676909) (lf 1008892084880637963))))) (node (node (node (node (node (lf 155659) (lf 85770362912779) (lf 155659) (lf 155659)) (node (lf 15637880969) (lf 8486529204579442917448) (lf 15637880969) (lf 15637880969)) (node (lf 1495239061920104460) (lf 7453151215494289850380) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 62129856929871)) (node (node (lf 18120032266) (lf 128650377510923) (lf 18120032266) (lf 18120032266)) (node (lf 12148170915) (lf 9150639022727563657306) (lf 12148170915) (lf 12148170915)) (node (lf 1728595) (lf 6272631660065350516762) (lf 1728595) (lf 1728595)) (lf 1693419988264484920)) (node (node (lf 1237129) (lf 7822239241346715402292) (lf 1237129) (lf 1237129)) (node (lf 104465551409306) (lf 1103489670777962516) (lf 104465551409306) (lf 104465551409306)) (lf 14832853205) (lf 3473693)) (node (node (lf 15100813469) (lf 954863184077553718) (lf 15100813469) (lf 15100813469)) (node (lf 8412634141899923931268) (lf 1103503968053215306) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 9003074085041039229092) (lf 3244369))) (node (node (node (lf 872488965) (lf 98963563118603) (lf 872488965) (lf 872488965)) (node (lf 1417261) (lf 1008918474234003532) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898132676) (lf 7231844329804901122060) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 7584211025)) (node (node (lf 10805715081) (lf 7379562406379015110684) (lf 10805715081) (lf 10805715081)) (node (lf 1499191) (lf 1035953266137808996) (lf 1499191) (lf 1499191)) (node (lf 9003002017000365523092) (lf 7453340379872779288612) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1040481)) (node (node (lf 10537361555) (lf 864790092957876276) (lf 10537361555) (lf 10537361555)) (node (lf 1432213955031851062) (lf 1103496268653133856) (lf 1432213955031851062) (lf 1432213955031851062)) (lf 12913153249393756520526) (lf 3244331)) (node (node (lf 12013854883) (lf 1053942375879884854) (lf 12013854883) (lf 12013854883)) (node (lf 44535120437257) (lf 7453115184498247565320) (lf 44535120437257) (lf 44535120437257)) (lf 9076870068535266394278) (lf 3473755))) (node (node (node (lf 13221798021) (lf 963882476215304203) (lf 13221798021) (lf 13221798021)) (node (lf 130303739076749) (lf 8486529211176512684116) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040730831) (lf 8191264172823892541452) (lf 16040730831) (lf 16040730831)) (lf 2007251)) (node (node (lf 12013723795) (lf 1026906484464451612) (lf 12013723795) (lf 12013723795)) (node (lf 1515577) (lf 1117021358905032810) (lf 1515577) (lf 1515577)) (node (lf 15101255881) (lf 7453367412465659838520) (lf 15101255881) (lf 15101255881)) (lf 3514795)) (node (node (lf 121506572230805) (lf 8634085131775761973300) (lf 121506572230805) (lf 121506572230805)) (node (lf 869299194305052832) (lf 1103496269055787046) (lf 869299194305052832) (lf 869299194305052832)) (lf 6510223393) (lf 3424565)) (node (node (lf 125906229502117) (lf 1008911877164236864) (lf 125906229502117) (lf 125906229502117)) (node (lf 15638012041) (lf 6789140484234552836104) (lf 15638012041) (lf 15638012041)) (lf 136904835915977) (lf 3359083))) (node (node (node (lf 1400971) (lf 1008923970718318603) (lf 1400971) (lf 1400971)) (node (lf 16040583343) (lf 8634085150467459645526) (lf 16040583343) (lf 16040583343)) (node (lf 12396716473473078771788) (lf 7674674278363839266836) (lf 12396716473473078771788) (lf 12396716473473078771788)) (lf 8121147447)) (node (node (lf 1237015) (lf 9150449846254446313516) (lf 1237015) (lf 1237015)) (node (lf 136902151184565) (lf 1103509461182251016) (lf 136902151184565) (lf 136902151184565)) (lf 1794139) (lf 3293455)) (node (node (lf 10671579287) (lf 7527136373262611120182) (lf 10671579287) (lf 10671579287)) (node (lf 46734412161093) (lf 1103509463866605616) (lf 46734412161093) (lf 46734412161093)) (lf 15504007363) (lf 3195205)) (node (node (lf 15637733541) (lf 954873079682203720) (lf 15637733541) (lf 15637733541)) (node (lf 129207314784459) (lf 8191237149027105013768) (lf 129207314784459) (lf 129207314784459)) (lf 131407411765419) (lf 3375481)))) (node (node (node (node (lf 1138821) (lf 954857684640038923) (lf 1138821) (lf 1138821)) (node (lf 1044936279761125512) (lf 1035937872975020104) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 121510062301387) (lf 8781316788803793485836) (lf 121510062301387) (lf 121510062301387)) (lf 13503521126143666995278)) (node (node (lf 1695889) (lf 136348770959472) (lf 1695889) (lf 1695889)) (node (lf 1466531) (lf 8634103170363527299168) (lf 1466531) (lf 1466531)) (node (lf 14698586323) (lf 7674584212968361459744) (lf 14698586323) (lf 14698586323)) (lf 2007261)) (node (node (lf 1319061) (lf 8486322028001467220020) (lf 1319061) (lf 1319061)) (node (lf 1548445) (lf 1103473178237517846) (lf 1548445) (lf 1548445)) (lf 15101305037) (lf 3211553)) (node (node (lf 12953329809) (lf 9150548930943806783542) (lf 12953329809) (lf 12953329809)) (node (lf 15503843529) (lf 1103512764549021776) (lf 15503843529) (lf 15503843529)) (lf 1892455) (lf 3375445))) (node (node (node (lf 1409392645) (lf 918839882200645643) (lf 1409392645) (lf 1409392645)) (node (lf 26941055082509) (lf 9150611993433217990732) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854107422429315212) (lf 6789149493632830849036) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 62129454063665)) (node (node (lf 14027071633) (lf 9150503880653881835548) (lf 14027071633) (lf 14027071633)) (node (lf 31339772698647) (lf 9150639028225121796196) (lf 31339772698647) (lf 31339772698647)) (node (lf 1761491) (lf 6789194543922755797030) (lf 1761491) (lf 1761491)) (lf 991297)) (node (node (lf 8043492070650799079562) (lf 9150485879449511854132) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115691372719) (lf 1103478676735262756) (lf 106115691372719) (lf 106115691372719)) (lf 122610245099727) (lf 3440941)) (node (node (lf 1351717) (lf 1116992771602710582) (lf 1351717) (lf 1351717)) (node (lf 1477224663142137864) (lf 7674512142180183867400) (lf 1477224663142137864) (lf 1477224663142137864)) (lf 57731273498697) (lf 3318163))) (node (node (node (lf 145140366778372) (lf 1053954470104891403) (lf 145140366778372) (lf 145140366778372)) (node (lf 8707709976289488486540) (lf 8634112170965712289876) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1827023) (lf 6051225691885624573972) (lf 1827023) (lf 1827023)) (lf 2023603)) (node (node (lf 7748434236364146507923) (lf 1035913684658733084) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524816023605) (lf 1103464381204840456) (lf 66524816023605) (lf 66524816023605)) (node (lf 2040023) (lf 7674755362948341383224) (lf 2040023) (lf 2040023)) (lf 3260681)) (node (node (lf 121506840682637) (lf 8486529193584326639668) (lf 121506840682637) (lf 121506840682637)) (node (lf 5033730115) (lf 1103478677137915946) (lf 5033730115) (lf 5033730115)) (lf 15101305041) (lf 3178809)) (node (node (lf 161635054829607) (lf 9150611986836148224064) (lf 161635054829607) (lf 161635054829607)) (node (lf 13490495625) (lf 7674593206973476683784) (lf 13490495625) (lf 13490495625)) (lf 16712016101) (lf 3539307))) (node (node (node (lf 9887652997285959254020) (lf 119854284357643) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 167133284016172) (lf 1026938370301657174) (lf 167133284016172) (lf 167133284016172)) (node (lf 123709085573325) (lf 8560226080294565445652) (lf 123709085573325) (lf 123709085573325)) (lf 7986798679)) (node (node (lf 152837888065559) (lf 1008900882047959084) (lf 152837888065559) (lf 152837888065559)) (node (lf 1581241) (lf 1103473177566429196) (lf 1581241) (lf 1581241)) (lf 1558297154224209946) (lf 3162391)) (node (node (lf 14966579351) (lf 8265006136212335362102) (lf 14966579351) (lf 14966579351)) (node (lf 97926090784102505085681668) (lf 1103496270263746616) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1876069) (lf 3490121)) (node (node (lf 12416508041) (lf 8265105225299742343240) (lf 12416508041) (lf 12416508041)) (node (lf 129207314768067) (lf 8781587002582412951560) (lf 129207314768067) (lf 129207314768067)) (lf 1071986469458493610) (lf 3187075)))) (node (node (node (node (lf 1204363) (lf 1116987273641295883) (lf 1204363) (lf 1204363)) (node (lf 1342096881098178570) (lf 109959619412040) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 112713566560397) (lf 6789095450437302304780) (lf 112713566560397) (lf 112713566560397)) (lf 131407411994799)) (node (node (lf 1433759) (lf 136348771008632) (lf 1433759) (lf 1433759)) (node (lf 1387139475112869924) (lf 1035951067114553440) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 14698569923) (lf 7231952427191074488352) (lf 14698569923) (lf 14698569923)) (lf 1810621)) (node (node (lf 1515681) (lf 7527136372163099492404) (lf 1515681) (lf 1515681)) (node (lf 12685058221) (lf 1103496267982045206) (lf 12685058221) (lf 12685058221)) (lf 14832738461) (lf 3162407)) (node (node (lf 2617548835) (lf 9150593966940080570422) (lf 2617548835) (lf 2617548835)) (node (lf 15503909071) (lf 5460866824533992112136) (lf 15503909071) (lf 15503909071)) (lf 131407277777063) (lf 3490133))) (node (node (node (lf 4630814725) (lf 918844280247222283) (lf 4630814725) (lf 4630814725)) (node (lf 1351106279510409228) (lf 1117004866230616140) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 6376005711) (lf 7231952416195958210572) (lf 6376005711) (lf 6376005711)) (lf 974931)) (node (node (lf 1543675923) (lf 8412679153700431380508) (lf 1543675923) (lf 1543675923)) (node (lf 101717107859607) (lf 1117018060370149476) (lf 101717107859607) (lf 101717107859607)) (node (lf 1761431) (lf 7674674288259443916838) (lf 1761431) (lf 1761431)) (lf 3162371)) (node (node (lf 15944730714125) (lf 9150539922645040398388) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738356228145) (lf 1103496268921569316) (lf 35738356228145) (lf 35738356228145)) (lf 1008928926708973726) (lf 3178801)) (node (node (lf 15369281699) (lf 7822338327135587500096) (lf 15369281699) (lf 15369281699)) (node (lf 1646789) (lf 8191029983444245594120) (lf 1646789) (lf 1646789)) (lf 66528037642341) (lf 3391845))) (node (node (node (lf 13490069641) (lf 963886874261880843) (lf 13490069641) (lf 13490069641)) (node (lf 11879702695) (lf 9150639019429028773972) (lf 11879702695) (lf 11879702695)) (node (lf 53331750412361) (lf 7231817312605183361044) (lf 53331750412361) (lf 53331750412361)) (lf 1108019663920054450)) (node (node (lf 10182981046450943836164) (lf 8412526040109193527340) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 106115288719541) (lf 1103475376321282056) (lf 106115288719541) (lf 106115288719541)) (node (lf 16711852233) (lf 8781650079365475319864) (lf 16711852233) (lf 16711852233)) (lf 3195149)) (node (node (lf 8117414157133615939732) (lf 1035926877858742324) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 13624713411) (lf 1103503965905731626) (lf 13624713411) (lf 13624713411)) (lf 6913040483) (lf 3309881)) (node (node (lf 12282355879) (lf 105561572900928) (lf 12282355879) (lf 12282355879)) (node (lf 15638012041) (lf 8560054936911655288840) (lf 15638012041) (lf 15638012041)) (lf 1925227) (lf 3342703))) (node (node (node (lf 112710479093893) (lf 123152819290123) (lf 112710479093893) (lf 112710479093893)) (node (lf 12953460909) (lf 1053959968065929302) (lf 12953460909) (lf 12953460909)) (node (lf 123709085556881) (lf 7453367393773962166294) (lf 123709085556881) (lf 123709085556881)) (lf 16712130775)) (node (node (lf 12282224791) (lf 9150611975841031946284) (lf 12282224791) (lf 12282224791)) (node (lf 12819259563) (lf 1103496267310956556) (lf 12819259563) (lf 12819259563)) (lf 122610245066907) (lf 3293463)) (node (node (lf 158336117121052) (lf 864791192469504054) (lf 158336117121052) (lf 158336117121052)) (node (lf 125907840311491) (lf 1103489673596534846) (lf 125907840311491) (lf 125907840311491)) (lf 1603338648727339044) (lf 3293515)) (node (node (lf 11879620745) (lf 8265123239698251857992) (lf 11879620745) (lf 11879620745)) (node (lf 8634058123378647646346) (lf 5903624713299868942348) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 15906726093) (lf 3441023)))) (node (node (node (node (lf 1597587) (lf 954862082686615563) (lf 1597587) (lf 1597587)) (node (lf 11745452195) (lf 9150539935839179931724) (lf 11745452195) (lf 11745452195)) (node (lf 114912724033677) (lf 6051252709085342334988) (lf 114912724033677) (lf 114912724033677)) (lf 131407344681134)) (node (node (lf 9731940489) (lf 7379517370382741323804) (lf 9731940489) (lf 9731940489)) (node (lf 99517816152213) (lf 1117015860944175200) (lf 99517816152213) (lf 99517816152213)) (node (lf 186922681647124) (lf 8781695102167609573408) (lf 186922681647124) (lf 186922681647124)) (lf 69826438225983)) (node (node (lf 1270030489893355530) (lf 8265006135112823734324) (lf 1270030489893355530) (lf 1270030489893355530)) (node (lf 69823350956087) (lf 1103472079396962336) (lf 69823350956087) (lf 69823350956087)) (lf 69825498701915) (lf 3309863)) (node (node (lf 11476967587) (lf 9150611981338590085174) (lf 11476967587) (lf 11476967587)) (node (lf 126458200178888) (lf 6051162634893771505672) (lf 126458200178888) (lf 126458200178888)) (lf 15504007335) (lf 3490135))) (node (node (node (lf 11074117765) (lf 1053952271081603083) (lf 11074117765) (lf 11074117765)) (node (lf 130303739125901) (lf 8634085149367948017748) (lf 130303739125901) (lf 130303739125901)) (node (lf 7449862223) (lf 8781478918390379118604) (lf 7449862223) (lf 7449862223)) (lf 679987)) (node (node (lf 10403094675) (lf 1008892085954936860) (lf 10403094675) (lf 10403094675)) (node (lf 135801968320663) (lf 126452293828710) (lf 135801968320663) (lf 135801968320663)) (node (lf 14967038103) (lf 7453277332776530870314) (lf 14967038103) (lf 14967038103)) (lf 3252619)) (node (node (lf 88521223397525) (lf 9150548929844295155764) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115691389105) (lf 1103478676869480486) (lf 106115691389105) (lf 106115691389105)) (lf 1843297) (lf 3309873)) (node (node (lf 15369347237) (lf 9150539929242110165056) (lf 15369347237) (lf 15369347237)) (node (lf 15638077641) (lf 6789122469836043321352) (lf 15638077641) (lf 15638077641)) (lf 13282160193960349040712) (lf 3539301))) (node (node (node (lf 352267) (lf 116555749425163) (lf 352267) (lf 352267)) (node (lf 12819226795) (lf 1117009264277127252) (lf 12819226795) (lf 12819226795)) (node (lf 62128917192781) (lf 7010483405318030360596) (lf 62128917192781) (lf 62128917192781)) (lf 2007221)) (node (node (lf 12147990677) (lf 819749697698054188) (lf 12147990677) (lf 12147990677)) (node (lf 1515703) (lf 1103489669972656136) (lf 1515703) (lf 1515703)) (lf 1843401) (lf 3162383)) (node (node (lf 10805829787) (lf 1116991671688364084) (lf 10805829787) (lf 10805829787)) (node (lf 1728707) (lf 1103486374122078256) (lf 1728707) (lf 1728707)) (lf 15772459235) (lf 3309887)) (node (node (lf 1035927981531652258) (lf 8486421118188385828936) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 99740291179273090748661770) (lf 8560117987306438590472) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1630361895557480490) (lf 3424627))) (node (node (node (lf 7527046280383705464964) (lf 1117018059967332363) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3691421747) (lf 1117010363788755030) (lf 3691421747) (lf 3691421747)) (node (lf 941365585509941392) (lf 6125039693076896153626) (lf 941365585509941392) (lf 941365585509941392)) (lf 16577650871)) (node (node (lf 10805764245) (lf 94566456623148) (lf 10805764245) (lf 10805764245)) (node (lf 104466222563498) (lf 1103464382010146836) (lf 104466222563498) (lf 104466222563498)) (lf 999920078253801626) (lf 3244315)) (node (node (lf 123705863954589) (lf 918834387058524214) (lf 123705863954589) (lf 123705863954589)) (node (lf 125908377247941) (lf 1103503967650562116) (lf 125908377247941) (lf 125908377247941)) (lf 128108474425541) (lf 3457357)) (node (node (lf 15637717129) (lf 8634085142770878251080) (lf 15637717129) (lf 15637717129)) (node (lf 44535388921869) (lf 6493920523659648335884) (lf 44535388921869) (lf 44535388921869)) (lf 15906480301) (lf 1026906483658555403))))))
set_option maxRecDepth 524288 in
private def p25227 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3235bc6b7001938362218e0c9a870c2c6a1448580ce121268fc54b1a3d33ae0558cea99eb02bc67a43f180d20fc2041c063010501fe031807e8b0f196c2c343f380d20fca1fbc06907ed0896033822480fb018c03e407b80c601ea040c0630101161632d85848b1b196c2c645898cb616222c5c65b0b15129e32e84a68547197c15142a58cbe0a92150c65f05411a2e32c868a99bf019466f412f80ca04ba682c65f1a0934061ae8d00848b091434c4e3b84ce36da391c723043137366e6804a823f017405c8133023d38e62b580228e6317dc34c41558fb61cc20a9c1550d2e054a6c9c33b04d91c966c987249c6f17fc2134e3585663712719c5390a76124c280475f8f5e1d7a6c5c2af0e3d1de63b087788df71fbc37d408781d2362c03080869c6302dc0744e2f803e0e2a716c6b302f1362605b8d889c57058404e4e2980420e2a6abc0870c56355a713c3c5073538961598d9c9c4702c46b34e218d562a2a70fc44501393876265853c9c37065c0e54e1984ea027270bc62b08c9385600481cc9c270cec0ba4e1180523612707c09d014602b40ae4e0d877e166c1cf4e0b8d6209c2704c6b11515370e6e181789c0f150c6bb4e058a8605e23b9c7f10ee51b7e033825501390fd603483f4809f021c36f87ef0d92013c0028d5e9c0702ec0754e01810e362c07543f980d20fe26ffc257013937f61d38462914f0cec4534dfb839a37e6002804a9bef06546af4df580d21104058809c9be7009c0394727809e1b343934d1584e234546ae4df18f0a119235fc2a70d7d37be133861e9bdb163c6af4deb8aa2120a374c6e9010d37a6015804c99e7150c6794de78d9a1e1a6f2c22904d9355e6ab82709bc70acc38f4de1877a120a6efc3bd07313776366873a9bb70edc1cc4dd986aa0e626ebc53f0a65375608981569ba70cec1384dd180be361a6e7c54308d11c7e6cb87af0e3e072c00580051ae1365e36886f71b2d1d763e9875c9aef021c6bb81788e571ebc39547698fca1da26d0cda1010d33ce043846919e61b7a6e6cdb102e9372e3518ab49b9301bc0268dc78d9a1b626e2c0bb01d1085e02f82169b8736343884dab8f1a1d8436e4d5580c6028c1208daa8d871b0c3c647f3810e355402647a38fe61e8a689c3bf08fd1e463f987908e471c8c689826c8e371f9438d8d5c9b8306141a54dbf8d562b126dec4510139363e6c780ee8dcb1b9404346e78dce021a6ddc3a91b7300b402747d981421f626dbc4470139227604f889c9b6b1fbc3914db38fca1c6a6d8c7110d9b1f9436640f1810e362c0784d5f9abe07326d4c2291b5136be0cb81cc9b5b1c946c9826e8daf1fc436b4d658d9201423dac6411aca1ed26d5c03f00f536a602f819b1b32086438c8da78fe21c926d2c18d0695368e09a808700e2368636f87ef0da92316117826e913b018c01c807a9137226c44e81b11189367e6af8d988d87021c36186e89b3b357c0e74d599ab209c26cdcd5904dd1ae635c86df010d36660cd81cc8de7009c02546e3804e361235fc0870dbe1b8c35c86bf0d921bcc6cbc04b000603a26cac6d71b271fc439c4d9180d2110404e4d8f9b16021a39fc73f010d36363f286f29b171bcc3f286e28e7f1b9468580e88d831b0439f47d980c6052c3ec4d89852a0b44074874f0ddf1fbc3774d87805636160258d83810e35566aa86c88e031f4c3804d6b8056012a38bcd6b0e2d3606014804a9aff0cf41364d7d8fde1c5a37ec7f10df935ee38681769af3021c6bbcd550e1935d638b802b0d7235ce364804a8deb1bd43e9871c9ae303a46b7c04b1adb1bbc6b5c7ef0d9135a638786eb8fe21baa6b3c443013935963fa87dc9ac71b8c0434d618d821c7a6afc71f010e1b043734d5d8336072a6adc26d1ab3021c6abc7371aab1fbc36f4d5383f20d2a35ec6fd0d7a1b8637080868fb300f403d46c58d8a1f626a8cd511a9f1a8c6a74d5192021a9447e4d4f8d5623fa0d4c1a70352195a697c3150a2e34ba6a6c0fb0589352e03a84308e8b1fcc3a24d498cde12aa6a3c1a30045351618780df1a87196414282ed05453506245849e8fbf1f7c3204d3f8e0a1e4e3f587929a7b033406586569a771e3c3d0c7f50f4134e6255878f0f371fd43cd4d3786020c0c14782249a6b0a64363c74b0d8e1e5c24f47478fd61d1a699c48d09d934c628b807503160562697c18900ea0562696c3150d31121612e822488f711ec04784849a57122424e4d298022007c1c24d278342067c1824d2586020c14691c067033e097c1124d1f889e347a690c4bf0972033a677c35d19dd347e2588cfa9a3b01a4224835d07f1346e32f82e306220a8268cc0051a2f07341378d158e2e344e3f787369a23113c0b784bf0a691d663f787589a1f0c4c34c4d0d873619ec1cc4d0b8fa61bd2684c39b1a0f164c2cc86569a0b0c2c14282a09a07025401141a38342068c32b4d0188920e6267fc453013933f6287842c99f7059429a4cf9886a119a67bc50f086133d62a68445090533ce3f7878499e3096c3104cef80d211241f84ced88860ed429bc355073514ce29b80990a6533ae2218ce699d3110c1e0839899cf0f042414ce58a2e1a623dbc7f30f6d338e287869899c30f6c27844798b463372238c47108f2027266fc0cd025d33760d2825d03bd336e28e848d09d528a622e84611451) (q (ReplayFast.packedGroup 6 0x1fd63fa87869efb340c1cd4f7b88a20e6a7bcc35707e13dde19b827099cb0c3c6724f7589d2048a7b9c0a1028201ea7b8c0b71d3d3dbe27c8cee9def095c11d81a5044912ee06484bb01f905fe0bf8f668e870c2477b45718e861d3435d87ed0ae21a1a7b6c3090d313dae1b585590ae93da631b86391a693d9e28885529ecb058c786437d8d2a1a4c0ac8157007a01fa1b9c37306fa008a717c0111c5d3a460208082910b22143df4e459d220132414c06900c6006c0078e450851201641480d310093d8e18882a09ec3034424f4f5f8cea1a2a449c6a30d56224a7aec19106953d5603480671cae018c00d800f0bee3d527adc7dd1eb31e5c24e4f578f2e1f7262ec5170859314e62e8c53026a30027aac42f085a11cc1c44f538aee1d263dd87489ea309fc14c4f47862a018c0328f469e9f18443d786e69e9b316409a8bf89e8f14440c6815899071d343cc4c5f8a3613b2612c7bb0ae9306660c8f4718be04dc6124c199832320a76dc65f1db53d2e3ed87109e93120c2164dc7804e01346e387d098ab0c540c283449833315409c8c189e8f04cc09a8c029e8b35b40744f43808201fa7a0c05f0dcd3cfe774831b00f93cf629d808b09013cee2a5853a9d030d547404f398176380279bc3f307f214247774f3580c210ec35c4f33814608ec03f4f31815a3cbe0b2809c9e5b11441cf4f2b888611fa794c5bb0b6e283a504c5b10b6a16b45044f278d561a8c50b4f259e463c9435286a913a93c9656486b313b13c8e35586a30d5e275a790c5590af53c7e1ff83fd18093c7605780a118113c6e3158f198bb21fc278bc02707fe01c278ac4e907b93c4e2d181de9e2317641ef4f0f9bce1192786c06704be0272785c5f70bd93c2605b80bb17e91c961368725042d3c1e0cc822904313c1631582709e0712dc780c167018a03f277fc4b11dfb113c1cf4eeb88923baa263c4c3098e0e1277dc2431df3028c03f4ef786520a2c17f42ed85da0a8a77ac5570aed3bce244849e9de3037c1514eef892613f2776c25f06653bae1ae839a871b18f42bd4383870600541c64ee9814a01fa773c041082e0d5c1c24ee58c96161a442c74d052d220e44286a511053b8e14283049dc31e443db85750c761272279c52509e53b7e24784a69dbb0b941524edb86221a6276cc37f0b153b5e33f80fb05853b5630285dc9da7157c2f54ed1831a0d12767c50907ce13ea766c50b1d9704ac27e4ec98ac6008a763c7a50f26127a762c5630ac2008a0c5c30d0d3105fe0c5817f01393b0e069813c9d831cd411a4ebf8abe161a75ec19f04493ade030805b1d6d3aee030805f1d693ae613b83429d6f117c2034eb58ab2177a759c2f10d153ac624584f09d5f018421e86b89d5b018c050809c9cbf14242804ddb86aa376a037c1751cbe01ba755c04100f9387e0b280af1c3d3aa637786d49d4f0cec1904ea58aca17aa751c51102b93a8601c807c99bf096c223861c8a5f14bc24984fa89ef13dc66f4e9f855a03a274ec33b1b993a6e24985050a5213ea74cc4b301f9395e2fa8e568fe308a40cc87f09c7315b471c4e97803e030406183a11d2b16742d086569d270d841af86569d231c5c0e64e8f88860e6a746c7a509d53a2e0aa82309d13096413d4e878a3a05da742c1971ad61c5c0e5428385060a82741c44f07413a061dc839a9cff10dc35c4e7d82da027273dc027074e100c73cc04d1b8e01c273bc25b04f539d62fb85f09af71bbc6bd4e738abe1612734c333061e39a2738c3351b9939be04d847c9cdb139c0914e6b84b2028c120827a9cd30a2c1824e67865a0272732c17119fd187e310861f0aca17c2731c4b701f938ee0b68e3a9cc305dc0388e5f8dae1c3a72ec2470711396e1578dc49cb3114c6e74cff84ce33fa72bc55f0be1395637686d89ca70abc6e28e518dea073a705c6cf0da21c4c3608e0b02f1393e6d881769c9b12c4725c44f0731392620180709c8f1ad40ba4e45871217ec67e4e4388860e62720c44308f938fe1aa83849c7b196434c4d178b22189468b4df38d7235ea6f8c6b91be1373e13386209b9315242414dad8be2157c2b681c88347068c0e447f58d9a013229bc4510a6d09361338dbc8493093434a82488fe336b410c47ef86aa0ee41c447eb84ce0cca3cfc4ab0f3e1f723f2c06f0fc71f6c36c47e18d9a0142391c0050fb50d6e1aa838886b3017c11481990e45053e13786b304d905360a6814f0d31091e1ad83590cad091612382448fbf012c6b68dc48fb71b3402547d7896e0e623eac4371b9d1f4e02d8dc88fa3016c6f9407380b601ca10cc05f0431048602e812082470174091406f80b601ba1efc06107bd0f7603083dc80e3016c038421b80be086a3e0c7eb0fbd1e763f5879c8f731fac3dc47b38fca1f023a9c7e50ea51bb63f286ec8d6f1fbc35b47718fde1f423b1c7ef0ee11d363b1874c8e6b1d8c39a470b8ec61c2a3d4c7b30f511e7e3d9879e8f2f1ecc3cb47818f661e023b7c7b30edd1c263d987088f971f6c3e5477f8fb61dfa3b6c7db0ed91eee3ed87ba8d771fd435d47c78fea1f1a3b0c7610fad1f163b087c48f631d843d8478d8ec21e323d7c7af0fa91f0e3d787c28eaf1ebc3ab47ad8fa61eb23aac7d30ea91c4e3e98712801b1fc400647678fe21d9a320c7e30c811f763f086408d771f74320400d8d76) (ReplayFast.packedGroup 6 0x13e4277886e891f016c02f84d1186a150431443f5827a178c11985f510fa209c2e3805b00c2017c2fc8815036208d4399878108120da4420836d10be1cb43d085d70d2a017409d851b09de21bc27c8c871a4e08fe01f81c88277018402d85c700be205411a87330f02101c39687090f420fec02e84d10c5204ec3c1886f0a8213ba09dc05d00b6017c4018083027600fc2a18ca4827b08cc02e806100b6017c26b823f027a311c6198c1d05f6310434e8890827b08fc413823309ae221c2e383fb0d261dec40a86010aaa1c1c09e84f1100504f602e805b027604f4069817301a2217c1fa84410aa621dc2a2854718950fd61fa83f3091e0d5c25344f1889213761fa83f306c63b2a243c013002a0fde112809b07e508fe413823309ae1a4c1fb823f014a02842a988770d4e224211fc887047e171c1fd869300ba01847a1808100fe00f440a86010aaa1e9c121886f09e23ac424384a710bd0f5e2a28176848704ac27f423f8b8e1a4c346800100c2016c02f82270bfa0914121823f10fa328c65f8ebb0f9a09bc3c0873b08121b341b48573009a210466283d717a50fde413823309ae221c2e383fb07ee023c1fa83f3002a137439a878301050fde2e383fb0ef6020403f8013002a0fdc1f9809b044a1e0e34a86930efb04ac27e865506091dee44384dd89ba171a39ac08d011e089401083f289af08cc44388270466135a2efc2610139135e2e384dd07f6205426b86008aab018402d805f02aa1dfc3e582350812177c0d783650aaa156c2c485c51105135e030805b00be189c44684d70ef61e0c3e387350bbe08d42aa855b035e220c2e185890e8f113c2588dda89af189c446806100b6102420384d710be0d9c271884089af135c269884108b621da313c6a311211376030805b0bfa21f475d87cd0f0210241b6836910be210426884d710ee1ab44464233904e137411986a5111513762fa85f9104e13743c187350d4a1df226ec8270b8e17d402d8061081208cc75b8629080e11743a384dd0c4e1aac43047478b8e08cc75b87470c5113761b684dc8efb016c02f8819110206c411a44dd80c2016c26e883d08ba0d9c203877d0f2634ac265886889bb13743e447478466171c030805b09a2134c3a385f50f9217e4404880f08ba0da4203877d0f721f3a407c6ab108520262dc85b710851f3e2be81b1101d1f26355887e8e8f1aac44446298b8e018402d805f10ea17e42fa881110e606c411a87330f0210241b4836d1076136442c45dd831a3d9a119c5c70466018402f85dd1d763b5440c85fd110117762e3806100b61f343c0840708ba10243558eb704661774314884310fe21e41b684d110c118a6030805b0f9a1e04203845d08123adc313887310760db426b88588c4f1374269883d06da20e22eec5fd1012204426e88168467018402d805f0c4e17743e787cd0e6a1e047f682328c4f016c02f86270c5208ca313c06100b61ccc3c08627080d171e2e385fb10a21a9442a45c78b8e21f435288808b8f016c02f85c70e8e21442fb8887102a3aec0d88ec10f9d1d1e2ff88508b8f1f242e388130bfe20dc27186ab10a5171e3e4805b00be06c411a872f0e5a1d1c3e38ebb105618f42ab829711061aac163882f0cea1a2c2e388370bee20fa415c05f00b606c411a872d0f8e3aec39787b90aee16a42d585b7110620bc33a868b0d660bc4415482f911217dc42948138f922024271880f8d56205a405c28b05811f2641787c90bf217dc40547c9905e16e435586b1101e17fc427884910a63aec3e487b91ed6134c422480f9026205c4088ebb0f921ee47b584d3101d20be2dc805b00be06c411a872f0e5a1ee43e3857d1d760dac35586b1105e17dc444885d09a621d2417c8451092134c429482b906617dc41748279056209a7f6c631080d3fae358882690571a944154fe986160bfa7f2c2af016e3f940744fe7839e1c5c0254fe5805235ba7f1c2291b253f8622682611fbf179c30e4cd988a605c429c4cd380860392661ccd319b217646614fdd86da3c82554c5b90b6616f45544fdb860a08e46924a118b5616e42db8a10940f282c5048a068fcb009c3f24cff813e33fa750c09f1d413f6624784fc9faf0d547214fd5869e0ff41ee4fd386660c241824fd18b2a3dea242c1a509093f3e1558d9c9f9b00dc1d2857306e10f962fb856b07ca17aa7e5c16d0665186e0ce81de8c33186404d861a9f93010403d4fc78a2e05727e2c48b09393ec60178fb09f871c640e64fc189f204ba7dfc54f0d313ef635186109f77153c2414c3180b601846184fb989ce0f7266bc3fb0709330666b8cd10bb233027dbc13900e13ed602f819b00193ece37686fe9f6304e47304e55805e39527d7c651094d3eb60898acc9f5717ec2ea4e4f9c9e012a7d4c061087636127d3c22f00e53e962c785d48f6315742c246f98a4e1ec437c46c38d86119a14ec1b1053a1d242be4fa38d8209b27d0cbe908022ea27cfc5c507113e762ae85869b4701746d14e55827239527cdc6ef01d13e661598d8e9f2f065c6af4f83836215f272ac0711caa035a170c2e11f053e56016804d06e21d9c3654f93891235227c8c5091db53e3e33c82dd0d153e362fe86989f17221477a4f899bba09ba7c3c76706dd3e160e886f501d93e0e33c868a9f03142c34c4f7f9ada03ba186c30d0601))) (q (ReplayFast.packedGroup 6 0x1a622edc36d1f8a158e419857c827b215442888590ac604ac08e84e30f7204f444382f30f0620243d287a70f261f2c2e786790d1619d47e285db1a4d158e27187b9110e214418785cf0ac6193c75948098cf238cc75b86a5144d176e35285da8cf32a0c3528a808b9b09fc2458d34827b214442c8887027a215427186b10d4e28d454588451d92285a1fbc4891eb50df6047853a827b2154187812b0a160fdc653837d027a202432a85010896133c29d413d8b9a04f21bec3f710aa133c285830f1c7a04ac653853b011e06141be4381813211f218cc2e50631056e0e18588827b04ac18788550a160fdc1c0828b0cf232246df8013027a056c086868a8ac7158c6448d25002600841c285889bab193c3454809860a3bb418045cd861e04ac42883f70a1621542e6828b1012160409e810f1d75331608b8dd48bb72a045138a9707b6176a2c6c60315310e0628b85fb061e16341bd838112323312719ca2b1d6e2a0a69bc25505fd04f61878ca702b20df4031808d011e34dc734813d1c653b8622583f290130c14180825f10113b561b38d2a87ef04ac28583f709fd3b4e2ae85889d770c3c75d4ecb8fd21a1a764c48b06ce116c1ed849d080a3b063bf87949d77158c6928c890b16004c349815b82ae056c050807e9d6f122c67048099012089474cc01300420e126dfc5631a4a161a693ca2b06ce2812662c30f0ac617ec2c2858706ee349c74c4969859e25a248fc91f059a24322b1c6530ac63222653c091194d24660318069011202547a44907926e24641668906843f33146df41ad835a087c04e49a580ca006464446658cc6199c33289a483130c3c644815702b6004c0c4807e86070c041818067051d3a66187828f0046049c6444291811e14d2147c28f0522008a74bc06500c6056a6dfc997059227226b4c2550449352e06b8d6902ed33fe1ab83f290a333fc26d885099ff1a9435386a309b62a7a665c5c31ebd30f66688ccb080230f2444c55d0b8a169a405c32905b6202a2c6c58511121632662c2cb059e25ba65fc5a7195711441cc4ca7812e05c469b48878cb617ec672488587a2120a39ac5c91ebd0fde285873507ee17ec44346398c722212652c03d00f5328e3a48ef4991b028c03d4c89860a0c0412f8224990f158c0db858698970b24470480990120892183c28b060d31262448c4786d63dac620cf590f7930d62448a609867145c6a548098ac6202260ec36b0939137626e886e982b011c1c44bd386da3b82551c0a100f52a7610a8eb494a73e5c5fd4a4f81a621d479049d785161d0c194867905ba121416049cb8cf20b7416049c784fe19c435d48918b1a161c1c08ec8911709fc14b4887861e14241f1812b0e6a13f432886551a4a0c042c5841702b2221c7b248898ca63492443c07503060562440c6591ed921ce13f82c9052d1df601f80828e6b142c187877c85330a64439874a8bb7156c30585da89bb1ab439a44878d4625521fbc3f7090e04f4242806909ba0c3c0958159013602641f48d0309fa056c69b81ab0c9a03fc0868185058a0cca43fc30905160ca418043f7803a007c1fb487d807e01f243ac7bd0f7e1d343cb8875053521de0df824a90eb18fc25048738f2e128a437c9630d4e252a434c35d08920fca41ac6b50d4e20d2430c2cb1339217e42e86a50d46296a42eca5d0d56297a42cc8590d4a1a9c520485994ba1ac45224855909e214e42886a50d462a7a428c84f15421aac551484f8d4e1ac43568ac88f071e0c422c6a70d622b12420c84110872524352894c90831a9c3588960907f1ad454f4839907220f635686af0d46272a41cc8390d521ad4551483993b21a9c4e447338d5e1cca41bc8370d5a1abc48f483792961ad4492447588ea02720bec17d013920ce3cb87bc905f059c062812e90571fa43a28791053218fc24f4829815e120a3d8c5c30f61209e52a8609149d2066302860b152d205e302860b14a1205601182911027125432b481189163ac469d849c901f180c52947b9901e1acc35a87b8901f203c35386a5138d203e4eb86b1139520260cf858a90070dac69547eb91a2034c52d47d38fa61a943518ac28fa736fc56347cf82be02723e6c6a30d5625823e4c7810d4a1aac4b147c795261a9454847b995421aa44e34783953a1a9454d478192c21a8c4af477b817e039239ac6a312991cce35189268e5b16ac7c5470982de3a62383c4451e791a762288e968d37018c67f462980623e9a2f1c50f105117862d68f288b8f02c4795455582ca3cea279c48d09e5151601387d28487142c1214541886a3f5227bc16b1f810c6618c8ef089e300bc7db44ef8a1e3d5226bc5ab1de9123e1328f12881305c43f54407814a3cfa1fac2851fd108d62fa8ed2846705ac27b413d8e6a121c03f413b80ba018402d805f046604f41fa813b186630742f082fb1892101c620413b87ea04f411985f510fa209c2e3805b00c2017c2fc8815036208d4399878108120da4420836d10be1cb43d085d707f601742478c8d194604ec01f851b010613bc095886e891f0fd409e82330bea21f441380610bf220540d8805d0bc2088c11f8cab19120bec65384078d3622421fac13d046617d443e88270b8e016c030805f0bf220540d882350e661e04204836910820db442f84070e5a1e842eb805d0bc60fd460a848f0a36) (q (ReplayFast.packedGroup 6 0x8c06d82a29d7f070c2ae82a10d2a161a75dc44b07e13ad6772868a85af0c4416b4e8d8b8a161a1f7c3ef09f522fe35288be9d172a0417885cf1f1e337410542d785ae0a0a4f8c04713e127464d582c912bd268e4d189d105922562733c59b1d01392613784650f1a1d02530c029017204cc0908a61009937ee1fe8fcc9b7f019c12e809c9b6302e40904d458bea174475f4d358a0e3f623b5c7910ed534c6367804c9a5f142c095830f1989349624484aa99c305d46d8804c98bf17ec76c469b82e21a6a510c3bf0b8d14a628285288253142c094442b86162882214c42b0d2610a262ec2ab1c3531061d38db8986b1c743678dfa92ef017479c45678ace0e624b6c0450709249e12d8f30923b018c034842e922b24544bb82cb124d242e485896d123927660f282c492db0b2c4b6490b859e0b344854963935e27641648962953b027c03f4a87822a057248fc21f123d14be285852e922b0b341678914901320244834a7982a63c0408d4a618dfa1b2a52bc315031a3a8a429c11302220842297c8530a0214bc51ec16b013914a62948eee94570c3c42147ed8e9a1fb434348138cf6204a182c06500ce0c124f8c06913e12146222853a825304a4428438181160e02512c0331c91288614282a286330a1418c49f186ae008a4ebc0b701d508662ec8218934b0d8c1f8484f8116213a4ccc44f073511de23b8c351479049609284fc9323095c2d3467f8cfe204a4b4c2870512008a4a6c44508f924de094850091e719fc6a6407980f23172475c0c10186195a0bec18302f9214e28584fa90a3126427e48438a221a62419c32b1ccd20264b486830596241a208c4110d311fde4f886a513e91f7675e83f48cc7198c33389ac8f973c040ab47a98b5a16dc4ab47a78d56256a3a1c62b0d851276046808b06650f8e1aa839c8313062426a813c835b16bc55e4189835a062434187d2835b062435586a30f4e06b43a189ac835b0624341885f0d561a8c09e87a7031a144418783e30caa1924142869912c218040d6849d09162a2a1f1c1890d06217c35586a30f4e1f2c1f189610f522a2a3e5c3190f4d1d0e09e818d061e1d0a1f1c12b07c6275a3e0c25906651ea624581ad8ab206b23d3cf2303111a8635082a08d770db4421418983122144324813d0a220c3c6df813d09960a2c324827d0caa04f4288830f1e4a063434c885f093a1f4c09e818d0a220c3c2ac88f310a6253423b86bb0fba1e3c3d4849f01a23f1c0ab8423023a317c2ee449d861e04ac419850088cf36ac2334189893a06222b8c8fd0362257a24ec4cb0279085650c86a5142906264c887f71e4a08540c4857114f228c45638a8709120db4292849d0f1e1e84276811d13ad15c609e818d0a220c3c2ac857106321e9c404836d11d629844d289428f4f0c3c5128a21126611dc292866b133226043a1c32905b60d122b8c5711519062609e89910fee3c940c6830f0a2204ac0c4421593221fdc7928a3b14ae287c2ac89d7023a04ac51e847707b633843d287a70f963ad410a874313121f0418c893693af04f40c68511061e06266448305031205640098f3302260d2a4d2c489036231024c8c8510fa63c94479899108ee26943528a7a934b156409e818d0a220c3c335852510be1a9447e83190f9206c44cc89ab0e8621fc1948215023a0d1c27682691d161e9a4ccc7c104fe1e943ee84ed0f2e0474746499187c625363528a8891e704f453f8a5f1592122462384df1431214e335866d131d2146270813c909f023c29e43e3861e04ac180832b065a0c3c4d2813d025634c404e83e30a56090a26bc7b509ad21160c38f6690870dac4f147f7827a0c3c28886011c791f9e089834488ef122c2468a3a88df11dc237809c8e931d2414b47c7879a083231cc6390aed06b633381ac86eb0dd4253472f938a0b244c846a1836a070401146418a8e2cda09ec13d10a604f44274571901228da118c7630da906b613f82cb0d763d6c2b887e7052e15cc3434147835a1f1a09ec147027a1f1c0a3813d035b1a9c3588ab4828f136c26788450f72275c0d681471a6a210c3c188590cf2156424582310d4a289c534899507b62a72118c55914da23cc4cc8a2b0ce606c413f87b51fb9051e0a381ad908a1ee44eb830f0a2e1e0c42c8559035a19e42458d4510820bcc0c2834506960c7413486410d4a23bc5348995036219cc29287c10e5e1e943fb823109d61764350464194da23cc4cc894d0ce606c413f872f0c8208dc3a6806b053603440ae41ad861e1ee409588511a5e194432a89a5060234941828c89065a12140d683e3089e090a746cf6102ad211626d84cf108939a61b6836b13c121163dc89d71a8a1ac43538841108a29f452e89ad04fe156433984891eb60dac2718a169c670d9c6958ec108151d263a48f20953b149454e4c4198823f726dfc6010d31051e09e81469a6b196409e850b0c023db2693cf570941329e37287ad0a4d311e2dc8c46953b1f04746494d933229b454e894c80ef01dc7e3481986d63d6a2c6c8190b1a2a8254ec48d0f8309fc33987c08f7b04740ab476f8ede1ef2540c2f10e692146095830f1cbe3b341f18ca70a7520ce20d815888eb112c29a446d88da11d2202c3db080920261ed836d1f8a20443ca811d0f962a741824147850a196418782eb05420a8c3008d25028e) (ReplayFast.packedGroup 6 0x8440ed89b5059224ea400c3a907563edc5be47f990b6196c32c8ae315b22b4c3178a1515660dac7db8ade8b5b0e9c7e141838cb6196432f8953125e257c2dc8a6b1719003e0c1865f001e1abc48d865f0cb220da197c2c702060cba0c1c00f059e1aac0c184cd1381060e35582cf001e196c0c189cd0b7626ca0c1c6ab059e003c32e89bd0d560b3c00785ad030627022d6c2cf059625ca0c1c0d1001e0b3c06985ad0d560b1c32186491a9a3b5c1318183121116b634786911d2e1fe20c1c18311510cbe3218649129e0b12007c903113e1a4416182c706860cd432d86430c9206440c7818512563534197800f0b522824400897b0b5a218c06988bc9003196c50481db1001003e3218649058e353416189090032003c00b801b1efa168c2cd897d172924263218649058e35340b182c3013a24244a7897c925704541618691058e0d0c44f8903031e25044b2892b0cb6196419a897d0baa040c4c28ad916223f942cd8b3e930b163c4c28ae31b021b4436086ab04e1261621c862b1e0a1cdc3b88fbc92fb2d9c5c6811515ce36046ee8f0492cb196c2d4897b0b5a0b2c4b2497b82c625ec1cb809c92f71914321826304ce169a4b2ca090bc2266a4a7c65b0cb2076c2ea49418c921a44182492b9206227c34882c3058e0d0c0b186491256019403380931fa524ae1618691058e0d0c0c788331213196c32c8451172a0e5c2ea4903913e196432e88b58322139244fc191030a133435688b48f831a8c4a042c3858613344958295113e040c15387c11206078458682ad1665227e44f890912560a5416386430c92040c08a892d129e0784162893a929f2b4c5868d81016e35b4076493b8cb619644be899f0b7226aa496cb8d16762c6457380b701da342c3678c411f85227e48482c312560a5416582cf125a07dc0f5889f167524b649582cb121224b45738d810d921bbc7ea8103163124b649582cf05960b0c14a889f03c22b4c6c086c90dde3f540818b0c913f0b1c324865d0cbe24b4479897b12ca061444f492d8cb6190c32485bb0b7a35344ce47a98f52253c2d88950925724ec34289848b5b196c32f8b13125616b44964b138cb6197c2dd85b5129d26164848103022a261249dc9090586196432f895f12762e34266892f14d71184265894a9277196432d865f12a616e4266892e906f132c41b42c38586242408181151276261658c8ae70052012c49ec6c90dde275a49dc65f0cb224fc32d893b0b6e24f2161c659058625ae45d8985030e29aa161c2cf058e19744b582c306822c3e35589c08587190c3248103058526160c288ba92132c3c4c283410206242414a82c70c86192432c865d03f207b458682c5165625ac157898e92130b1c32186490cb2197c49f891b059a07b41628908930b2c3c08182c70c86192432f82c3162626144844b138c920b1c32182c30cb219744b5898f130b07b4481496b85960b3c4c2896b01a606144504b0f83da192416388f303f2081432d8659099a040c3e089031fba0cd42ea858f16263ce45958d89161d3ce60e7871d1afa342c3648f71159e35ac5864b1396862c4c7f28adc92073ce45a182af1625227e48180d3113d3f7626589d08f83058c1a087c09e730ab41558b0e94d73ce45354fd989f233ea7eac0b701d93f1e0cb81d09e731ad44e142978c7a0a5a520c6a51481297e20980a51e711ed63da857491871a9452f48bf917e230a7e2c65910a93f0e5c08fb7808e383a7dac9bf0d5626f27d3c41707153e2e20f8eaa938f155c4e34f8981a624ca464c65b0cb2197c4a980d31191274632c8838920f196432f89d09177196432f88ba901320244838989059226fa456c6590cba197c4f4892f01a622b245dc93f0cb2197451d80d31175230646080d314853dae32d865d16fa2b8c01d835a9c1f196c32e835a94a31a9455b485b8cb6196432e8a4b14b616e44f448258d66273a400c0d10d1e1a4474b865d0cbe216c40080d31049218e32d865d10c616c42db8a4690c7196c32e8a490b5a2942402c0d10d1e1a4432c865d0cbe3a5c402886294731ad453549398d1e1a4470748b58cba197c45a893901a628e275cc2f11d713d962588d0086c70d8c27a83f89d4b00f4041492788a6249a6f7c45308963a926a5c6930d2a056245ec8cf0d4e22f269cc65d0a0e1a6254ec0b71a9500e601c8a9c990b34ac2448d389903114c6f74c17990a305c09b8c80829f08bc6d9873b029d3d8628a84a69eb70aac0e74f5988e620e27aac6910d1e055a642c139182d304e09c81331825316e2f3822498af110c1cf4c1b983604dc0998c269837306c09c8c849847308c5fd4c5198ae04d46304c2398a204d462d4c17984604cc60b4f498d461aac4694f3f81760482110c617044217b279ec31502b13cee2068f289e73110423f4f33876a3f5a794c08b013211fa67fc44119fd3c4e15e82b706911c960cc82290e490d665ff8bf906b22ff26e1cdc301d1356e02f82291ab53bc635288d49ddb163c6d74ee58aba170c2c34ed988920d741d04e8d8aba3a3272fc43f0c25259e7da8fc2922f0f9c72f43f5861220cc1fa86df0685241648b8967059e241248bc2cd0596245a31cc0d31ea1038e07182a48c6b18d431c4ecd9f120132714c0471c52072275ac43508c9375602381c885d70bac0e18dd505421a5475a4ec992d2)))) (q (q (ReplayFast.packedGroup 6 0x11a43c5860e8c83190429e4b139802078c5fc4b0f83f63002535c00b0399294e054809c948738b43ea4a3b816230240568bf7011e022c6028f1f18820e9c36486d30ec61e342a0846309ce14fc2a18535181528e602f8d628e2f18740f385d706b1153621a84370872301c6058c0f00d23b64493854d17fd19f60838b97086603ec153867d181210d421c8c07181e376c76c8c050b1e168c620871717f519f60838b97086603ec15dc2a715d60ef46ed8c57073230142c7867d1d2600b415d8fe717f51c5e38b81ce9413301c4f9c3bd1a011c8639081ca848f2bac6b5804b17f200940ce802d0046091c60249d983fe2fe24e4ceff0b1e166c52949c3823230044e0c33d02f126fe0838bf2936b002c0e549b38c5e11a24cfc22904dd266e2258362932f057c5fb4239811e097c11c827a9327017c6cf44b3896614ea4bec97d0556300c4a0898f8d72357c3648df8930b017c0308bfd180e1104786497d839e36746be80011ae525ee2068cfe92df13e468e496b8b821abc13849658c4a164449c894180be24fe02e8bfd12770bec5fa49399abe1b9c6cd819503361ebc1138bfd0c1e0bd417d85d705ee3222497c591125b1554027478b8f5e1e2a25dcc090b1e15543e0804904d22bac0278439086e303c605854d016639946018de317e605bc25f84bb1a01155600080091c8915362c78165089e168c2ca8bfb181a1f042a68e1f013a30240538b97075624ac60385551ec924ae0308435009d12ee1c8858f09760a9c0e787219afa35922aac391089e15522a6c595181a168c5fd858f04c2185c5fe805f033636646af87210f1a153467a8c09086a3d94603454d82ca113c1d183910a7614fc2a68c090c5e10d42358c0707f621a225dc0fd0976031c74a491d820e2e5a48dc7c10c4618946048bff04b2388a48cc3b91fa1243660b8c52897b12d42578656897312e425e81a892132b6419d8adc915726fc45580d31249241e2608656824b142c0924903920631b42008c089207100c1fe8c0691e71fd445648db9ad61c5c6d7438b808e0e2a460c03d01c922ee020865b0cba22ea45ec04501c922ee1ab8fa6915b0ff475a48a99a161c0438980eb1d0e048244fcdab08c922460208e0e90df243446d81b1132513ae2458ec709d521ae00980210711218e24586c78d8e0a6a3e0c8930f82025400d84e3099e0e6242dc309060920de0c88344881701b4205480b9e9a313a402cc1f18fa04dc62c437b8bf624641bd891c900304dc61047f98126022413d47c1911e1a9444b420b8232082a320c53b0a0a140226ec13502ed0dfe68580ea8617019c032830b1dc50b0e2fd889085833bac747842c830717ec2c240d58a260dfc7d78c5e80f3019c0348e56801f03541618079059e0b2c0078183161e003c1618079059603540c182c10d562632160c2c70d22003c194834483070b1c06884cb0ff205ee35686ab132903560078691058e0d2c1618079059e0b2c14a80d1161e1a44163834b0cb6192426584cd01aa23cc3e0886303b62cec5978b370c5e17844e640d58d5a25ba03cc2c3052a003c16380d10d1e196c34886590cba1a3432f818301aa0d2c4e189cf137e132c06989c91156057426689b506d605ec01f82c116fa3b9c1c48021047e01e41c142c18d2219641a589b508c227520bdc641163d035616182950cb2197406a8a3b0cba19642658a43099a27a452d885b08c22e340fc8b3681ab060c00782c701a2190c32c80d503c207dc08d817b1176270c7aa880b1e0105ee16380d103ee12dc08d40d585860a5406980d50306003c16380d10d1e1a440bd815711761374160417b963e0b1c32c8801054e1fe416987530e2229fc353817a90031964160898f1e022002160cb37163e132c1608801020e37345694801858e046c58681eb055e2caa160c6590a8e265a0c1c00f01a20b1c1618801030620dc26e8f5505820a5458f8339166605a412c86910d1e057405180d5100a19643fc886b127210cc43783a300b21fcc569486f8cb2196c538868f0c8a197434689f309ca0dac2a98b351cca112c1c185eb00f20622160c1830d22003c068868f058e200426e815d066a190c32481e11cd60b0241bc2c70cb219743fc8a3a89bb03443fc88ba830720041618295001e196426e88370306133426f8a3883070b1c068868f0cb61a4432c865d10c628ec53888bb13e605741b5803f10de060c1d585ad113e0cf43f78b24913f196c32e87ef16c121be3218649020e2762431c6430c92353407d81e5023520de597833d163d200616182c90cb2263c26586b5132d0b0e32c865f058624fc265865f0cb221ba3fcc6430c92353407d81eb02351f0632186491a9a03ec0f9811a89bb2c9c19e8b6285870b0c26586590cbe1372197c2af1b850b0e32f87c083072b4419e8ad8801f0b0c0c1800f0cb219743fc880114b6034c468818513aa241c266832e9003003c0c182c30ff20a5426681150206132c4008837030a274241bc6590cba22b423088c090032b8c59b8b1703ce3f945a347f98cbe19644af87f90d6624923fcc6590cbe257c0c886b112950b0e007865912d5060e007865912d61334161800f0cb2060c14a87f9171a2cec08a810315ce24b42d682c9115a06144da47f98306045414a87f9106e0eac4008b36906f0b1c32d8659142a282c4568a11030a) (q (ReplayFast.packedGroup 6 0x1741df83270a46342c07584a91fae2216602802d1b09148e0028c0d02c2300c0b88c0b02d20efc1938d9d17e90c9e21f843b181e28246034161800a303404c808b0a462fcc0b3816f02c22fd46058bf700ba0c9c5ff899718b61c344424c5b9e6a1ae4603843f181e0efc504c35d1fa1265e19c820318010c9e2918bf302c22fdc0028c0d0132022c19d8327110b05e429f8884864f148c5f9816717ea01740b78c0b01ee2fec38687130d7230d42c783268a4703dc096cde317f500160968c0700c203dc5fd8523132e36ec0258c05000a37b4676499780c2360a096c3bd06ba03dc5fd873d0b5202647758d011a1a163c79d8c05005a0ea402686c91afa36645fe89971a3a04b479b49978aca179c2d345238132022c39e8c0b0876301c29183a3075230143efc40d08fd148e5898c0f0e7a302c29186c90876301c1ae804d004a00b41de8c051a02103426383808e7b03dc5fd816f02e233fc5f945239afa1bec37780f717f6148c2c78d99039a073c5fe800b0e7a2fcc1598c0302e2302c075843b0952282239ec09902ce05bc5fa8c0b0876301c1ae85e70c3739b41fc45238dde03dc5fd852318060c9c605816f1bc62fca291c16d02d205c45f98f09181603ac21d84a91db2301a193c43b180e0ade1de8eea81ef265c377832717fe07b40f581e9181a2e5c07b8c011ab20adc6018c0b0d9e1c4c2918bf7067205e4702853f181202640458de08a4705846b987de864f265c04b861b180207bc0f881e3172e30345fc82b71ab21b4460586c101ee300c79a8c07064e2fcc0b08bf706763f8c6c98e6b17fa089c60781a518b50c9e30d8c0103de03dc5cb82b703e230346ac8c0b0d9a265c37d86ef1cae148c5fb40f7932e1bbc07b816d02d22fcc784832701d6303c70f848e8a4705840af8bf317ea3c24075805d0246148c6b1461b8c360cf419b8bf702c6300a30dcce70e761cf43668713056e2e5c08a8bf702f214fc0f98c0d132e1dc407b8d7f0b1e168c30d8c0f064e2fcc0b6816f1806302c34f843f0c2135fe04c809703be00847134ce7858e09a407b8ce71afe2fe4109859b19ba37945fe4d7f833a079c2478c0d1cd6303a673c0f7022a07cc0f28bf7181a2fe47358c0f19ce3a1a4cbc6c90e1a1cdc15b8b97022a07bc0f58bf718022ffc19e81790a7e265a673c2291afd265e0f98c0d03d62ffc0f78c01022a2fdc19e82710c370264045862f19ce302215bc2b7181a079c76342b781ee026404b8dbb1ad630145fc861b0b46376c60784b7064e2fca07bc1db1b9e2e5c15b81e7181a03dc3648dbb00a230141d58ced181103de6e782b703ce303415386ef1eaa03da15bcdcf172e0a9c5fc802b00961b243778f551b9e2fe415b8bff03da303415386ef01ef1f7c5fb8e5701ee2fca3efc16102be3b9a15bcdcf172e00ac153804b0d921d643778f5518063d3460081f1056e30345f987df1cae265c5fa4f5582da05a4773cee717e53d3619b83209b9f076c153811503d603dc5fb8bf3064e303c02c8dcf0dee03bc2548f2c9b9f0c9c6078bff03b60a9c3af8dcf1d4e300a6e7c0991b9d3b8e1d584370fe535660b7817102ca2fcc72b8bf68a1b07c45fd44a78a1a129a589c43f087210f46058c09180e0ef47b24327864e058c6ac8bf6864f300c589811503e607ac0f78bf7181a2ffc600833b0c4a0ab4138873b0e6e36343ac8dc5064e2fd434f8ee29c8b3a7c6004b13972e300c7228bf702be05945fa8c0b087e2c4a722c0e702e6395c60681f1023535660b4817117ea302c02e8e45087e07cc0f581ef181a2ffc6008625067a356279cc6c104e139160b88c0b087e05a45fa80991c8a2e5a773cdc517e9395e72b8c0f0132025c2d186209dc705ac6054e8788f22ff272bcb9718063a1c5ff86251ba61cec72b86cd1d8f35ac5fc4e87972e3a1c5fa816b18063b1c76bc2ad1d693b1e6018c0b0d3e365c3af832706723ad60f48c009d0f300c5cb8e5717f200ac3ef804b055a1b4460086c103d22ffc19d8e6b8c4a09c272bc17301ce078c08d4b138176017439f8d85055a00ac5894e4580ba25dc6c284a9005a376c602424d8f820274786826317fa2fec02f819b049a357a715c4491812301c1d5892a9c3f168c25480211c1f11441d04df982da03f26f8c6d300a137760568e2a9ba310d41a783de9b3f188c3158c0d03da2ffa1e3c3c71819367602e86e486471a8c1914d89855a065c0e5871d1b66342c6b1800701d135ce1568bf29adb07bc6004d4d9ca203ba67fcde3180533ce1d183a907360d54602424d8f8216441268c0e8ec309745fe805f04ae2ffc1328c0f0136025c21c862b0dd21b843b086fd0c1e18442ec869f180e302c29e84e709f22fd478481228faf303c31584390b1e026c25483910fae2fcc0e88bfb04ba2ff47a087af0c221a7c62c41d1856632246b180f11b66002c0e84c89800e00247c247d7872a1f5a63ec62b1be131b6607843f18b312c46054c538452366a627c05f0d7112e60548b97005602c4604808d189e2fec62984350972301c0ef8ed9054e12a47bf804a98a702a46e88b9689732bac21a8437180e302c25c8ed8989f017c7428d871b16378c1538437087230046018c0b181e307e19f8408842f08a410b4c17886e33ca593c3bd18111e2e238878b163f10e4604478b874614fc2388c090c56) (ReplayFast.packedGroup 6 0xf646038997181e089460180c9018e02d400f8aeb13262ff409184e707f2175c2f4860f0cae246c2608c0d0b320e821ecc997181e10f40628bf500ba031c05a83d91a421ca460543d9932e303c21e83d9000a19ec0628bf5019202d439e86411815265e33d8621120f2bac06380c91d291cf602e87298dca1c047ba467b889203145fa805d08661b9438080b5180e3dd42278c0a844b089422882250192031c5758e950c42089218ece0f0e7a241a181c4bf1c1d08966078303096e03145fa805d01e62fec18686e90ef21b9c3d7801f063a302c1128591181a3b641ce85b1180e0ee460484e90a823012112c69f1cbe175c112431d803e3a0a186c0c7018a10fc21e8c0b180e348476c4303981e031400f8017000a163c186867b044a0c0c219843f0872302c604853b08e2390a181c5d70b1e303c5fa831d00ba007c00886e70dca1ebc38086130d3e302c3948def0d2a0c0a394c0b5000a39b429e4225818a2fd418e80f317f6031c00e8224861b163c60780c517ea0c740798bfb0192031c00e8aeb0cae1594112c22517fa066c186821b0bb2301c4c983f3818e031400f8017000a10cc21f843907e6302c604846d1a42390a186c05d016a1ca46d387010dc2048c21e84e71a3a301a112c30d044903ce07980c9018e007457581df0cff167c2d286568bcb007c00e848f0b461794146867e923b00ac6b8467f8cfe383a3d6c0170156359a3b2cc0b1eea301a39fc4a91bb51cf622685e51e6d16c61df8e428a4f163c29381d517f5149e0ca8019000a149c02f806117fa301c12a819f08922fe45298b971aea0732293c4391bed12ce21c843d181237d460343398056012400281ed181a1f041d58451009a37fc36780ad04f21c4c19c852717e50ce66008bf7000a16c460183391c0a05e4605853f096516c615e849c8a4f039c08d43238d9e1d54364875906720c8c169452383da303222bcbfd00be360a105c451000a096c3e08a5282df04545fb8451078a05bc2c7839b1dd63bfc1a68355180e302c6028f351e3e081c3b28fcd181905be0cb81cd0e321c746b087670f5a05bc60584370dce150c4c9806117fa301c2f38d011a3a12a4273852682df11442588eff1eca1d1c1cc8595180e30141a68dfb1819059e12d8db682c30cd41a08e0717ed046622280ab1b9103e602f8c5281ef393407c8c0d01ee0d746038061181210d44e489d881f339341ae8c0706aa301400d844f000a03dc6048429120610d41d28eff0b1e03e40548dff0dbe04165fd899317f903e66048bff0c5e278207bc54919d5001607b8bfb000a302407c8105172e04545fb8119181605bc0b8816b17e6300c5fa8f090566017439f845702c104660028c09020a2e5c08a8bf70a8610dc08c8bf302da059c6018bf500ba1b943898996823300146048437020a2e5c07c83a301ee2fec04c811902d2300c159891d0b1e0e7c77584a9180e01846c7411997ea01747848005181210dc0828b9701ee2fec39f82af02323002082c0f90746001460480f717f602641d383ab180a30347408ddb0e8e163c25484b718162fcc19381d1020903e60028c0901f210dc605820b0e7a2e5a105c005181203e421a8c07086e302c1e28f6482c305846e140f9800a302407c820b17ee148c5cb85b1180605b45f981711816150c0b48f0917ea03dc5fd811918020abc72d8dc30dee0cf46b08bff03ee3f1c5fc45b1800a302407c8523172e16c41058bf70dca1c4c48e8bf302de302c2a1899782f2058619d833902c22ffa48ec0f717f638942d8c0f717f60264030805d180e2fd41ae816702d22fcc60181d109520f141cc452384162fdc0028c090e7a302c2a180510d9e1b4c389878d1485140e35987d4841703e407b8bfb022a057c5cb8bf500ba013a07cc58f04162e5c1e28005181203dc5fd809907360e7c775835506be12a4603842900c23c7c07c8bf31f32300c0b4817117ea140c60584e913b5082e2c780990a460e6c7758355180e3014030820a8a47163c07b8bfb0132025c1e183b7181a3014497802d181e1fcc02f806117fa3f7c603420b805a1fca082cc0302d225dc5fa4005841604145ff8005172e03dc5fd820103ee30045fc8c5d180605b45f982af1c350cbe2658482841704145ff8005172e04545fb80f717f61c74685875d04162fcc1008c011cb60abc5fa81690643300c19c83208417001448e416184023002082c005172e0f4c0028b97022a2fdc0b08c0d01ee2fec04c808b090614fc1058523065e300c19d81790e221d4c2d88c0103f604145fc8bf30566386a2d8c2ab1eb616c4169432f8a7e04545fb80f717f605b40b48bf31e120464600833d065d148e08a8bf70e3a1c4c4e1420b81ee00145cb81610a4609a41054523822a2fdc07b8bfb03f6300419e82710e7636346d9810717e60abc4da80e882c300145cb83d501ee2fec5048c0b064e058402e800717ea059c0b48bf31806148c1598996941328240b78bf2941305ac5fa8171180603dc5fd82b31c6a265e37a80f717f600145cb81ff1c362fe20b0c005172e07fc5fc86e50dce342c6b0899702c22fca4cbc0f717f605b4601820718ba30020b0c005172e07fc5fc80f717f6148c7848169180636240b04523800a2e5c07b8bfb01d20abc0b0c207180100160028c0d02c2300c0b6816902e22fcc5fa8f091816))) (q (q (ReplayFast.packedGroup 6 0x301a181c55f0b1504166068303020a07f4046844707a21a242ca8e811fa218742ea83610bea162a186c0f1181504161818c0d0a1a3034181820703fa2e5c5fc844707a2120c2a48c0b020a04245f98de31b0e25046014303981a0f44600830d17fe303422384550606022478e80ab17ee2e5c18f8bfb067e2ff41b1833d07e630140168e0b00950fce1538e8517f2067c00b83d9808e0f1e1aa802286c730045cb8bfb1b162fcc00b80051cc50cfe1868bff1802115460683031e3a2fdc0558b97088e0c7c5fd8d8b17e60cf400b800500be0cfc153870901fa302c26781051ab636144be8bf9005a163c60285830ba90cfe1868bff067a357468a871d0eaa1aac169431f811a165c31043038606300218ec35512310c0e223848308fe2ffc00285490aa2302c5fb8105067a0c7c5fd831d0b1e0c0c133826118062ff4155871b14710c0e30e830301390c9e6c58bf2863f001413285971b7e1c5a18ec00513262ff403385de861b30342ca8005181a111c0588cdf07a211fc24180f9060701e427784d30ba908e600286c90f8202741328eaf181d059e19d8178820b0efc19340f98162059a078c433000a1524258853a818b09941338cff17f5021e27c853c80af112c7ec404f9bc62e5a00bcaeb010e03c42c78057009e2fec2d1859b181e30340628bf500ba1b9c36087af002e300c1818bff0c4a39ac079c31f0c21005e02b8aeb01e2013c5fd80c517ea017437387af0dc21bf42cd8c0d0b46303c2d2859f0b1e02d400f8011002e0074002891b051e205433f84990246183c11285d71a3a14f43b240cd88863022062c0cb019a19fa027c01f002e00440628bf3010e0acc60180f10b1e015c0798b97055e300407c8bff067e0a3c4c98bfd05f62fd4067805d092a357c027819707462fe411c839881f303145f980f3172e015c078858f016a007c07c8451186a342c07584a907320e8c49640f980ae03c42c7899317fa03145f980870566300c6078965181a03e418e893881f303c42cc8593181e007c0088017003a2bac3158c09102a16c2079c087018a2fcc186811517ee015c078800501e61eb4604810517f6168c0f781e503d6303c6008bf917fe367c19e80f9127e355a18ec05d127504160788057018a2fcc2c7808715d60abc600820103f6081c5ff8bf9181a3e5c4b2805d181e2fd42d0859d1a7903ce2c781d904be041202bc0f3172e021c0628bf300ae0c3660182b3055a35b45fd405781e62e5c219801f002e001402b809d04ce31b46078ce9163d015e02b80ab01ee302421b8c0a81e703cc21980f10b1e03145f980b5003e01441d18399095203ac6858c3517f6168c146cb13181d03ce0248433010e0a9c0628bf3016a1b243778d7d01d612a41868c09086a10e421b854d180e303c605828d17f60acc15780f31806300460f80b2861b007c21980b5018a2fcc36486ef01d612a46ef40f381e2163c04380c517e600141598d9918063c345fe40f1803e03c41cd8b27003e03c41d08c59003e03c41cd843701e60f145cb40f3803e03c41cd83a3074212a40628bf3016a03ac7008d0b000234c2078c0c517e602d42198449180e01847008443181210cc2248c0700c21ae4364801f09520e741db83c5180a31045cb408781e203145f98433016a11240438c0681e303145f9801f000a03cc1cc839b0952163c0788c09061a2e5c3d681d91a9a2fea186c01f01e60e6424a84a9073603145f980b50962302c0768d0b0b1e03145f98aeb186a2fec33f85a30196303c5fa843f12ed03c600f80f30732316400f80f30736163c1cc8495095203145f980b515d610dc078805d19122fd45fd80cb0cfd03ce1868d0b0d9e0f145cb83b7078603cc602428d818a00745758439086e303c605848f0bca0a344b78363019d0c360628bf3016a03a2181c0c51dae2fca112c44f0892302c2748c0681e736ec60640c98566072a062c0b5003e2bac06280c701922fd402e80f3181e08941818c0b063a301c7ba843b0d7908960798907181d03ce079822517fe095412b8bfd17f60f1c38c830d0b1e3662186c0c517ea01741e3830d0dc10f1e0628bf501e608945ff825517fa095c5fd819b013602d400f8da70dfa086c09185d70bb2139c1fc8c06844b08945fd80f30136007c0ec84b707410896079809b018a2fd402e801f044a302c21f83d9172e0fcc2c78591078e0e6a1f9cf9713262fe45fe825f18063f3c58743d9818a2fd402e8d630d9a03cc04d801f01ea01441d18398844b2c4c079809b018a2fd402e80c9018e007c57586e70d82089460183d9172e04545fb8dd30c4a18ac6068c0907aa34221ecc0c517ea0174079809b003e12fc1d083990b1e0e8c0274225813602340028aeb049a12fc6068d07074103ce00b80050cf602741ec8bf71e3a265c6078ddd17fe18ac21c8225180603cc5fd80c517ea01742f4893887b30f646038997181e005c002801f0bd2130421f843909660fcc6058c0917fe175c25f8e430f1611b438344c1818a2fd42f483d9180e265c607867b00ba02d400f86e50dce1c043d784c10c26175c30d45e987b2301c2c784b71db113060628bf500ba19ec0798bfb0dd21e341ec8c07132e303c063801f0982163c2c886091db20e6c6068d2107460efc60587d5181113060798bfb018a2fd402e80050cf61b9c3d786e50e02) (ReplayFast.packedGroup 6 0x3340f48c0904ba2ff40428b97181a0eac0f981d917f23bac0f7409382de099460780cd03d23024315843904ba2ff402f82631806024c0428b97002e00141d181f317f206741e18c0d020a302c183858f0722077407e876117e504160428b97002e3b8c35c80250f0a04120fdc307181507a60b780cd03d2099460781fb0c4a0efc6064207989e35920fdc265181e09745fe8263180602145cb83a303e62fe41df83b5181a30146dd86d10d823ddc0f18c0083e7017c015804d0d921b446da86c11e0e267c30386b883d305bc12e8bfd04ca303c0668085172e07a4606862503e62fe43f8899f0bae176439d8c070d9a25ec6dd8c0483e705bc0f48c0d03de076477541ef833a02145cb816f0136024c00b8c07047236ec1ec8c0483d305bc12e8bfd04c6300c1328c0f019a166c7758c0704d217640f881e718020cdc1ac41a9810a2e5c0f881e7009a30045fc86d1066e08a47d1416f82de302400284430f8202720b7c0cd04d200140b78c0d0f820c8c04e416f810a2e5c2cd81e7060e2fe4605802b086e0f0c7758c0702c301846c240f7805a0e9c47940cd97fe03dc0668c0d010a2e5c0fc81ed17f2236c5fd40f782c20334606858f01ee302422183bd144233b462b84831dd610bc2648faa81ef02145cb80cd181a07e45fc802b0406300407b8bfb0b1e05bc219844908a2301c60783c3035230141aa839d096e0c9a0f2c4b717e506a622a83a7120623cc1a7804d0c061b243b183de82df02145cb80cd181a07e45fc802b01ee2fec1018c010b1e00147408c05074e01343648d7d18ba300c12c83c302dd05860668c0d03f22fe41018c0101ee2fec2c780050d2e0a940f2827504ee06a460481611d0205bc04e8c050ba201a44818429101a21340d8881c82c310cc22784491816301c03081611806358c6d98c5c83cb033460681f917f207940428b97005611246038061086602146c28b9683cb079460486970d2602145cb80cd181a07e45fc802b0b1e001474086df180a09441d38e77009a303c21c845683cb033460683bf1f7505be0b7809c8353163c60680050886388c1df816f80360e6a07bc523019b02145cb87c101ee163c0b78bfb03d2095c0428b97035203320b7c0f70f8200142c88119181d03de0b78c0f000a07bc5fd81e50dbe03dc5fe41ef83de05bc60787c1000a37fc21982570f82005c0028e2308920e4c6048c0703e600942938d0283e701840428b9704ae1f040028e2318120eac3f941ef8f8202145cb800503de2fec12b8e23035230220f7c00503ca1b7c5fe8d991afa1b240428b9719e602145cb804d005a30141aa83b7073507963e08085172e001404d8e231c5505be3e080050233096c6de410580460d541ae8c05180e0e944564085810a2ffc082820b181d04160828c0d0f8200140428bff0232294c21981eb17f607dc5fc85911b5e36cc6b180610892301a08cc08517fe07ac5fd8105181a096c12a8c0f17fa164407bcb13132502160828c0d022a2fdc0428c0907820464607816f03ca07ec5fd8c010b220cf407b8e6b18161cec360843f1b663854373416f820a303408c8c0f0c4a1f040428c0901560014221809d04d204545fb8bf902de2fec0f78dbf04c60764600834917fa092419e805f04521fc46cd860d11c905be0828c0d0c4a04545fb8591032e073468b8db304521cec5fe8dd304be300a08cc7c1010a302405580050886027408a8bf704c2099c5fe8c03067604643928bf8823304545fb87c1010a30240558005088602741338c0304ca2fec1308bfd033607ec60082ab03961c743ae8ea6810b04545fb808517f607bc600833d020a3034317811517ee04640bc8f390e29046608a8bf70a8604646054085937e04545fb8105181a18bc04283c503e61b9c36082711ba60cf46018c0112ca07ec607816f17f107ce21a8437180e3d94605408580c2301c02e8bf500be2ff404283c51a023bac254858f03a20cfa08cc3c501ed041608a8bf7020e2fcc0828c09040a07cc0ff820717fe2fec5fc8c01067a0abc70d871d1b66358468587130e7603a44e08271000e116437341058b52041460783d5020e2fcc0558119181610fc0ff8bf9000a07cc1038bfb18020abc70d8d891b66300c4c28d6286472ffc31784510892303c6038323033a06945fc8f1917f90c8e2248c0700c211446078433002e0c8c5cb811503de2fdc600833d1aad0c8e1d58061086631f43f98f1f004a0d5468141a995d607845fc802b064611442248c0f180e07b460683ab0c46013447986c9180a1bbc1aa83b7073a12a425b84af096a2fcc0d481df054e03ba191c7c103d10c1e2278747060e12c477f8c0507423b641e1802d0036301c60681e917fe18bc47941e9800a07a46ff430787460eac606859b1dfd091e5ff83231806091c0328306864705cc02482bd056a046a15fc17300920afc1918c02857f2ffc0338247854e005c1458ea70eb61d7c3668d97048e0afc5f94323857a046a0f4c1e117f200ac0568bf70162302400b832319ba07b40f4833917fa012c6068c0f09721b4c1d58d9f17e61e343ea870918150c8e29180b1181202b45fb81e918020a9c1d580510d921d641918bf3057a0c82191c0b118120eac0f08bf900a21b2437780ad17ee07a460082a7097237145fe8bf506460cfe17d8c02863f11542c7892b0976)) (q (ReplayFast.packedGroup 6 0x182455d42b7922a258a156cac11592180c563429780b61b8a146c447090509861578f710dea386a092c52f07da0274298812484a317c42f582610c4109362e78f8e84930824123c26303bd066e0cd8966847317dc67242258bea0c0a10fc1b10f6e1d1414b8576843716e42db8a18842f39a44f383691439082e13c834a83f71a0c42a41f382e207cc0fd812b19b2114c70e41fb861e05620f9c50b0a223362004c43d001107be5f283ff17c507a6013803100662f220f2ce930731077600e80211d320b0c1c441d188763c520e5c159007a055a0d6c0bf025d057e0af812e835300f403e41a59c122a0a0ccc91f0349001e0038aa9033216ec2da8aa683332aa40cc8ab2834b087c4a541998ade2aa40d6412d9d8a1622082c3111db903ce18d815681e301a42258f2e81df0c241a240ed81a613aa066c16b08e9032632d8f8c818b0c5476840939f1e272c0f68342810b016c1158d9a80cf17fc23f404f8f96046a012c3e71ce9005e2fe81bf1d19002e1598e511c6100261a78f10800f281c2f08a111429001630c8621089a17c2001c00b000e000c78e854d086e3162001c007010a001400580b3002e301c5fb806717e600245fd80030d921bbc6be83bd1a023bac254858f14d603aa00bc43b0619000e5fb800917f6019c5f98085172e001400580b30096013c1de8003180a33b47eb858f09520dfc61a4009802e001c0048bf9033a123c1464009810a2e5c0028bff1ad61b246da802500122ff2012c6d10d8200145ff80170016337423c859b181e30343128e6b1ba60cd424e8c02800b005c003806717e6002c0468085172e001405884b31812303c21b802518162fec6c58c01183e33fa00bc00700ce2fcc0428b97054e005c38f8bfa802f0a9c0338bf3001602145cb801717f200946048f1d01622fdc6b5891d1b2e091c3648f090d821bbc07784a91c1a30340498c0f0b460ef479640938016009460480b117fe3c745fb86251ba60cfa012c085172e10dc21c8c0b181e168c1834017801602145cb81e103b6078c00b8bf71e3a10dc0fd4017810a2e5c15f82468013066410b4007800e25040338bf30016023c0428b971b0a000c0168e010e7e3012003c06717e602145cb8c03025a019c5f98085172e00245ff8c0303c22fe40158d870096001c36486ef1d3e3ad2004c085172e019c5f98c03025a02145cb80090d721b240278c05012600940158bf9033a002c0448017078d024e0428b9700123612027c085172e00b404940099806019c5f98001000e00240278bf901261b243778d7d01922fec0f18e44812702140258b96809f0184603800704d2019c5f98c03001602145cb81af018a2fdc78e804f17f60acc70d80930e3a08346028d0b079a03b42548d00809f002c601804f018a2fdc78e805f17fa33742c78085172e001c0338bf31ad6247436486d1055a1dc43608c010b4607c46078c0d0c4a03cc78240c5810a2e5c02e8bf500c2301c003800100ce2fcc00b833b1d3a35ac09886c90d9e13dc3ac86ef0e26302c07581790a420c92027c06717e6300c0428b97002e0a9c0278bfb018a017c030800717fa301c0d280cd180a27c448e8bf880af152c02b40cd818a001c00082a700ce2fcc0058085172e03345ff80b118120e9c7a2804c819b031400382a700ce2fcc00580cd1e3a2fdc07486f70ebe3a9a066c2a700ce2fcc7cd8085172e1b2462040c580ce2fcc04286bf172d013e0338bf3180602140274093805a31041d387f30d9200246be81ca80cf12dc00b800501fa0a9c005808f010a2e5c0818ddb02122fdc6028c0100ce302462086c90eb20c8400b8005010a2e5c07e867d0016023c6ed810300ce02cc51d8c071a020f0c6068ed90b1e30146048c410d9235f41d382a7057a0ae45fd8d5d1f8e24bc5fe8bf9181e0bd42f382fb1fb5019e00b800501fa002c047808505762e5a005c0f1181203140498bfb010a2e5c0058c05005a0e9c3f9855500c2163c6038eeb099a3b62005c1a917fa019c0788c09018a03340498bfb010a2e5c00283550016358c0308c0708923c3404e8c0304c2303c082858f0fae15540b7c3a31a0104160308c070892024c5fd8e8111061644606400b83522ff403380f118120334002816f00160e6c786809d0732300c13087d6801736cc06680c501262fec2248c0700c21b8437e844f18163cd439b80f118121144607862b04e20cd404d81a917fa00140828c0306660a9c17d81cb17ea002c1128122820b03342248c07089e302c79a873701e230242288c0f0c563ddc6e98104835303c460480c501262fec0428b9700be066c4c98f411ac6163c39586cd188230141aa816f1dd63dec6038c0f0bb2086a0b7c085172e03c460486cd18820edc60240f181e2301c030816f01e2301c0308085172e03142c78ced110905be062809317f602144c78b9681e30adc2c783bd012603c460180c517f6340425481d103c903c622180c501262fec0028f0d049a2ff460683bf1dd6163c4c940c582de2fcc0428b97000a2c4c60780f1181610dc21d8c09180e03146c840f18e8e12c460281a901e230220d4c085172e03340498bfb086a0e9c603831f1db105be00b80050cfa398a082cbf7022e3002049c1e9181205bc1318c0304ba2ff404d80cd010a2e5c0498e67180a00b41d381a88127024c0b78265181e) (ReplayFast.packedGroup 6 0x269c53b8ab9155a2954339855706d612243da45ad8d62299c51f8a950d3e2a3a2b1c36b0ac6200a2c3c9ff0d62284a2b0ca9b0d4e2b12248ccd517b60ea466442e985d2070c682437789be3c9a0dbc1b71d190dd6286869884af095c0ef41dd80320772161c3a30b0d0ae6161856106ed031e15c80c685bb12441ba409385ba024a249c0bb11510fd618583f4824b124c09241dd802607722c3c3ab0b590b3616689a2872b171476942898bf6161a0adc39512d1038e3d785c50aba070c0ad8f9d0d2a17ec17480e3054a0a2422bc35512d90a2617484570b8a0c2c14447af893a1aac0fd84cb02fe1a0c26f86a31e4e1f4c42f8a7d18922ad21b9c2e912d20dca2aac1850aa91a8602785170d41013e18a82ef030a013a350c185062a29e430e807e86e73b2400e86a08513194c143828906e6056a082c2411df103860e080e1020905fe0bf81fa8f5b34ac45c47a7862609dc38b478b8c0a2aaa3b2cc231826200463f417f89be05fa166c76505960b34490476592e20b3c4874337887e0cda2bdc63b0af51c9613f82cb0e491cbe397824a8e4b034c14c458386ce160a0bfcf270b6a16f40bf87248eb3028412746858d4626b20bfc1fb09aa1d9400b873d02fe1d940e1817f05d234120bfcf231e4e05fc0d787650aba1d6434185a90b7a1f2435188550d0a26b4445874b0f2e1e2c69584cb14f91e2e1b28367030628d20bfcf270eca16a47698f9d0bf616f43c585a91f3a17ec34a8ed306ca1d6434187c90d46215434289ad04fe0a64068817f14ad1e2e2de84c11d221a0c3e486a311fe28d4469806d01a6000a3b8c27f0d8d1dbe04b832d0fb91d963518765141a16f455a47658b6e16ec50b47619a16275a3afc86112a11d7608787e686ef0ddc0c1417d82fa05723adc55d06aa32fa15ac213056a08323acc1fb0d063c943a4c2df0e7f0644077473d8d06217a39bc5111a59071613b86be836f07140db80228e5f21f4127472d8a0a1a62395c1cb00fe3cf229cc08b011e14e21bec08b06f9195e27d868f0cad1ca608b81030589159e2d3844f0acd1c963518abe84371c6c2dd868309be086a077c32901dd1c7e35586af13991c6e3558dca8d8f122406986c68327064c105471785de3d7228fc3910a3e14944f746178d4e280210dc6a30435085679382148437283410d8a168c2b185430b809c8e2b3a4c68447099c7217ca374c6e90e0f1c1c1ff83fd186d1c1e6638403187107be0f78fa107fa100c5d346e99876333c2008cc882ff18747a140918122025c04c816902c61ba40bf84231a9519ee24484d68c8319ec320470184f2386237cc0a30101135e2ab866f09ad1bde2ee80f90d7d1ba604c8f2902fd19ee355867a8acb2f4c765431785c60c4413b81bb062d0f9e0c88552862f0c5c109810b82160d2a041c0831d2200fc1124025804a0bec48b40258bee0f9c01285ef0aca3962328cecf0ca21ba237ac1b10e591ba628483e7004a0bec27f46bb93d21aec50543ef830e0fbc0114555824e15520f7c1ef17491b9e0158dcc8dcb0b9418888368dc717ec370c50f1db51afe18a8da48d7b2efc5ee854317b51a7e1b58557060d0fde2ab83f6846f01b411b45078a0e3b7a34bc0bb0d2d0fc627383f08d2f139c090468984fe1d2233fc7950b56155c61245758aae16ac2ba467d85fa195a33dc6ad1401190650186a7143118761778279031e0d2a2c4c64b0b11183e307880a8c37211427246139d4222742878e368c2301943e740cf8c8e1924067460f900a04e40998c108c1b1a441a5460780da000a2f4c389070a17ec7ce44b9857e034c25c45e789ea112c4d240098ee600222f2c5e50d4a224c44745e59126225a2f0c9cf0d662aca2efc605146d174621a83ff08c636ac03945b1956e1a9455945a589be20e224cc6a30d5628d20c3c4990b4903ce0c3851101e5169624b80228b4310e431584688b17334c45e858a85c3173c170459f952229bc2908ab48b3b0edc775459180ba1ae22c1c9df14360dac51645778116026424145698a3e14744fa455581b2054a2a6c8d50d4a234229dc6a514fd14c621c8c7c8a5f23ec47e85ab11ed149e2b284bc862f0c5c0dd82a4857702c424142ad85760ab2291c42d1f92109a289c44d1ef1143618984cf099620e2277c6291b2a2312275c01f002a0392269c0470b061fba0dec1b3037a008a260cd29117912fe2c98e808977241449989bb0592260225ccc830535031e0638df889671a4c2f5449d89b6125626a885488f31dbc1d6432784720c9a23ac3131d7111b602f86e488af171475f43f98872385a0c4c56f03110fce1fe8dd087db0eac6f4428d81620a321ecc0b11ced0dd62898374844315a411043d5804e01321e3c1331b610f062fa8e7285d7173c17543a1814a3e2a1c8c9ed13f214844fb437f8df2275a1b1cd011fae10b21b0c5eb0be211442ef4359876a390219fc90b0e5e250a066c4f901990cf60218d46867311043ef43378d3e3d3a193c13d0bfe3392186c30d128e1ac44ad432587863f42183c30710050c8e06887bc8643340471b431f8aba317a187c5ff03150c363d384e112b904b60db812c860f30943ca43038bfa0c4c13b887685eb091c66e82fe857f034c25142bd857a248c4af82cd12210af615e8973059e26aa15ec2c90596275215dc2bb157a182c56142bb8c0a))))) (q (q (q (ReplayFast.packedGroup 6 0xe2200dc0df05c606d400d8311054a07dc6e040df81be006a048c171012106d60da801a8377110c24141b9942a278c22f8a02836b061406f81c08037127400d41559e52025206dc1c71355006e18882e30036036c40040e184ee0d2a06dc01b03ee0b8c18881b902a9006e00d82e31a09006e0da82e306220a7c00d8f5d09ca3e3c5408286812b11fc2238d91012a1c2200dc1bb04f2038400d831109ca22d437281c101b60c2c1b98e390bb6315c6808efd1e5a12cc2a941c39e52388a0ddc1e11aaa09e414f81c301c20b8c00d85d706220cd414986831f1e2a04270868b06161934327864b06e60a8c1a6875d02020bb419882e503760e0c1fd85f707ca3e441288e65062e10cc173805105d506ee1a685d708520e7c77e8f2d086617ac2f9869305f613f418b82d500a207bc5ee8bb703762f4216ac6cf05ce1d5416a8c3c8663006c270831101c20a7c185837305da0b8c345864f054604043ae810f069a192c540868303c2355419a829307c6175c2488d01073e3cb416a85f308661d443a787530eaa0bec3b986ef0e221b3c40587d903de1fbc1ef8175026a2eea176c47b051a0f9214fc2e3062207e47ae829f09c90bae5f58bdd07be0b543ab877685cf1b2436787630eaa0f7c16a8cd085cb0fac419429f83f21fc414f409d83020272168c0050bd90a9e1508cf1000a15ac68142a18bda17bc0348e38853f0c44173834a83cb01141c441cd8b463cb20e0c2e5062207341a241bb855e25e20dcc2e50622201434581110c9e0bb200dc01b09c206ea00dc4e503820b8c00d8f5f05d606e20e0c01b038213843e941c18622070417182a50036139417587af0b0d070600d831103f20b8c7ae87828377006c3e941b98b0e16b42b040e38b32079200dc01b01c60b94188880105ca1a0c18881f702ab3d7427240e385ca34140e180e2821706440fd40e380361a0c45a81bb036a070400d80e302fe042c0d782e50d060c4419a865f0526139429f8f5d0dca35540e68d23053e036c0aa83831cba06e4370850f083a154c640868119860a9c16887530eaa1c44367851e82ab0c44172868309ca1b940e680db1eba09d40c980e30cbe0554340839082ab0c44172868309ca1b940bf810b066a0a4c15383310c320a841f086011db614140aa849105a234043aa87dd0d9e202a150cd9105420b4466143e18bc610a476483e101390a863aa86cf0ea61c4429f8d910a3d05560bf86a30541042e34180e30ba9006e19a8155058e34140e1833502aa0b1c18881c1036a14647ae81f7066a05540c8853f05260b543a9871107ea042c00d8007055a18640bc8c9e80370c4419a8155058e064437281cd01b6064c2d7801b0bb70e4c41945af9a060e6228fc7dd0de605e461545198216139215dc44305750fd619a815507ea0b1c68243f5821607e4188871709c90fa647e86b111e10e467498d0303c906e64f8835703720e2218bc51f072215a450242a193d628344f285db13f10a0e35286b11409073615180c70235042e19a8155058e0c44141868b0c9e0a8415181cd03ee042a143c211048e0d0a0e6c311066a05541638283062e1a2c32782a103820a8c0e6830b05d61464540861d021e0dcc3ae8c57066a0a4c0aa82d50eaa1b3c028833502aa0c4416382a11a460d2c15186191fb61dbc1fa81ad07d21f741f1842903de27844ef85ab13b90a0e19a8155058e201428c833502aa0a0c19a829305aa1d54367805085072a0428c833502aa0b1c188829305aa1d4c38887cb1ec60a0c1528287021e04043ae824705f216ba3e5c311058e07e43f945af8b5e1f2a28cc4e10a311f7e1578bbc8f970b543a786ef02f21f62371c249068514663f382eb15020cd40aa82c706220a4c070861d05aa1d443aa87730d9e1f2c345831706161864327807b06e6346c151810f02221d741a58d2318ae202c680834d08521b8c71e839f0a3210cc27387de90171bcc40583a707563112405cc4d0752310a3efc7dd03de1f7c1ee83a517c5201618881ff1003044415247cb858e1f2a3f9c34b0fe3043c6a147ef97322e8472d8b9a8fcf2a041f147df97de2fa42ec8bd48fbb2fb45eb85d917e11f665d98bbd1cb62ee23ebc6f31b02000a371c601191a10a22c6c6a5146d1246248858d07560e945ec458d97be0e9c666453b94e22a142928ab6841729ec5448525159107363ec820b00f5053e0cb814f039910ae3588a6c85d329a413ec6a714f908de3588a64838f1a944d741558b1a138410a858d04fa13841748ef109c20c441728f5d04d210ac06886e31186071c29d8489093e1e540aa8d05035e1a9451b823712010ba642f82e9188e2942174c4890a7509f627082e5142a29ec52d842b0912034424f87950f762b24335827d05d22aca0e3c2e5038e341213ec36b0fae3c8413e81af1a3516362c684e488b7116c51947d78ab220623e7c52111a51636540858c8b5f1ac43db458d8c3216bc2c687cf05ca0c44345864f1a360a8c08781110696326c5f08d55187e05e43eac0271e951f3e17287cb8622350c682810f1aa51ef63528a048b5f0b941888d43050a3414087875d06963f6c17d81f90d621edc17586191a02330c77f8cc10b3e16bc3538abe8f6f1a9c50b47b58d4e2ad22d6c5ad0b7216cc55247af85ca2a0427085a9099e0c44087834b03f23d8c141827d0b5a) (q (ReplayFast.packedGroup 6 0x17f465a85f5197212c42b282108bfb02c405584f9197a0ef41ae8fd1042117d679a86c88a73384c65844f98a7232e42fe8cb301562f340528c2f004e02bc64884b1077a340465a843d0802368c64584f90de514e60558bcd014a30bc013805b0be913e636480a5185e016c35c808b011a022421e8cb51ede13e423785388bfb02ac5e680a5185e009c02d8747197217d621f8d848bdf2f3465b83a71d0232ca2f1cb090d31061e0c38937004517863f5895e8bbf1acc45543918cb60e422edcac10d4a2af22e9c61904ca337416845bb854a20222dbc8a501a626222dac4f91d7508c61a7840103a208c4038430b8616254a2d7c2a50ebe2aca0f9c69b03e516b6177844f0f821c040b88c5488cb188c23245ab935600944ce453389ce14ca141c3c1033d085610a859309c20a0a2c9c215142e138430b458d8b9e3aca2c3c27f0971160e2c7814e885b018c034842c859b0a94166419f833e006c0e4456b9a02315c1f1842688b7196c22d45658b2a3cb22b1c43507fa37f22a6c44f1332343444444118ec61502207c40f0821037e00880de88eb0234737445b8bf6338a1b4cf490a990c4e00e801103910b8618983410eb21cba167c7a71e490ae615c871f10490ae61678ab2854b0ae479182a485730da4163873e807f01ec008803f05710a961f782a505c23c92152c2a507de17842708368885f163451943ef8e920da21c8c5f50e6d0b3e4a882cf13990da61b4885486ef2a4422e89fa8517232c145895486d30a94170814686c71824558428b81a62932070c31301c1024e14583290612024a16bc69506950a96152874905ad0c2e4af85ab12b10b5e18582a58f720a9416b84cf10a90c1e3528a9885af1ee416b8855065211d216dc6a714b90b5e3dc849d00360da442c84e51f1e16a418382d706c61ef416d86a514d90b5e4778a6912920b5c50043078d620ddc3db836b060d0dde47c8a75141e0b5c4ab43698f722a0442a43078d621a9c2ab8a17060e29f21b1c9fd128a299447682d78362158a10fcd0106c610ba0dcc1b9153e116c50a41ef808607220bdc36b06d226da018c0311cc104b60e4819f1b5904a604a8f22824f137c41e80958036009203bc50b025204b2012c0250b760ddc0fd40258396087c1638025038a05ea012c1cb02f6144418a8025043e0b1c19884cb09be031435f82591e8e064c027850501b203740b4870105f6062404a8e390bba39940f7402582f6087c16381cb018a3d1c0c68517062a01dc2658189024e0cb40128e3905ae0e441f74127824e03640ab417b82f6087a2b0c02d1b990b5e1f28f0b0446008a03bc0dd00ed087e34188550f4e1f3416b87e9043e353a16bc6a30d0e199c16b88e28abf09dc28fc31505de370224cc68300360ada0e5c01b0646072a012c5f70612064439683450c8e00920e5c499039616dc35186ad154112ce0d887708933072c2dd83768397006c341885509aa072a16bc1b10c690a763f6888a84370db425042179e4607ec08584df0e36086c26a829d05ae1e9c10b42d78f4e1be416b421782160e0c35186ab0932353c4698217096513f6275839c896706c40368c2c85af1e9c7528ea109f90a7610d82d70f99086e085821b09aa0a7202cc0590a3d0a7600d829d021612cc14e848705961e9c355898712fe228c46f836d01a606c443a8f8289671aac3af448780361f3214ec10b090e0a7435584b2853b042c24387a70d561a8c52e8a3511a623fc1b6829c890f006c24386ab0cc624d42b289308967292425988c68a3f02ac23f41c18036072a03cc0790381006600980188a330bbc350417d9d2e05f20d1c01b03450fbe7a386f685b716e434f412d8a320fba012c0250ca1006600c812c81df0b6c077429d81a60a7228cc06500d213fa085c10b1e4514160c68511062a1caa0e5c6a30d061aac3e4885f0966234a085c1cb05b2042c077433182220cc227ec19105b20824789811a89230c547c041cb8036072c191c32305961f320e5c1cb06471aac34241cb8d06215424885110cb6072c2fe8d0f1e45072e26a84910a0a3c8c0c6817f0cce1a1c3f487a30f2214440e586ab1e460c54341873d0d461f4c24c83231515072e28284911e46072c27e45058bea124432d87371e45072e09e818d0a220c540958d4b03963bec69786be86473adc1918d4089fb196c39b44b381a63da44158686892307ec26f849100361aac3518a5d146a234c4d68961142e0d9c39244918d0612520bdc6ad0d5605ec1658948890b1654677823488bf287c03688e88523022c14844539376274c1ed89c4820b00fc08243f58d6625d216ac2d50d750a4e1498a3287d7306c628800287c3026c0ef43df8bbe28c21c8c4530a790dce0588e891a6e09ea176c2d505da16d42c143118622205c4134361811a023c310433180722a1a188ca5d101e2962176c5b50b76291a175c4e10f710b5617582ed1495006e00d82d50617138479242578426095c10742ed86ce0dac51742eb86d20dac50f41b9945206e2173c5f719ed0b9604b808b04f50b563dc801b8036137c16a42e39ad2121410842d58036138c42a42a590aa174c7c742a38c061e2a14fc3cf079a0842149c36d14b507be22585f2803707bc265801a84a3084c2cd820883df2154267801a838f164c25e41c18abe17d41b041b59dd63dec11a40df803e) (ReplayFast.packedGroup 6 0x23c1fd83ff1ef232d203ac08b011a023c7568c2f00b6029c0658bcc80bf139c03a805f191602246178135026e324463180a7015a0284021820881430004273807500be322c0448c2f026e318c06080551a6a0b9a044c0550002139c02f8d35191601d409880a1192204cc63180c1050a230202fc0ab196e015465c843700020be465882fd195a017c61780a3014232bc648846d0a860cec389817880bf000417e8cad00aa32e40558cb7086e017c65780a9179a07fc51c405f80020bf4656805f05f232c402a8cb9015632dc0658bcd014e32442a1808902cd032e0558cb700aa071c65c4075810a01d461780cb1922029c5e6810318e6048479f80e3191504860ad86fe81c702b465780a7179a02141be85448197015465c80ab196e150c03a8c2f02ee022602a8cb9015632dc02d84371af101d60558cb700aa32e40508c910a86027c0bb87110d9a0d8202ac001010a02ac65b84b1034632443a38cb300aa2f346dc802d0d921b2c36786fb0dae1c4c0658c8b00ea28946708177185e14fc0518291195e139c19d8121196202ec0d540758962213c0718c2f034632440658c8b0266318c01e800101821d1c6598055010a02ac5e68db90d921d8c03a8cb70112139c2a08cb506ba25a424e88c081971d1c6598085015601545e68db90d921d8c03a8001196e022c065812f09ee1192071c7471966021405581a300aa2f346dc86c90ec601d46488001196e022c09a80e3191632d4065812f0167139c2a040558346324404f8c2f00aa04e405940558e8e32cc0558cb7013e30bc00084b1144a1b5437d8055018e0be44278c730d2e322a02ac0a900ea068c0428055051d01d63a38cb30346324404280ab196e04c403a833d0152027c6578c2f1a96100c5128c330dba1e341fc8cbd03e632c41a4833b078a26c219ec075191604c43a38cb3000212c40d18c91010a02ac65b8bcd1b7200b473d86c90d9e338461786fb0e26028c0bb8caf0a7e0cec1488cb109ce031c09080bb18e501d6098874719660004329864f0caa02140558cb716820cf45e68db91cf61b3461780750cfa3dbc6568cb5086a28e219ec1310e8e32cc0d18c91010a02ac65b80a9013e32bc6178403144a1b6c36e87130f1a0fe465e81f30a710a3e6578c9119620d2445341ab818e31ca071c13901c5068e2338cb30112023c0468f31195e022c7568c2f014e2f34000864f0caa02140558cb716820f543648db503460fec1ff8cb506ae16d47708c8b0bae0a3c2a2813718c603040228023067a06ac6508f0719590a3e0008089045e3284023828e834702141ea86cb0dae009c000864f0caa02245a08dc70c5201c4113837d194204c46458047034604dc1478379050a13ac63144678112023c0468f31195e022c7568c2f014e2f34000864f0caa02140558cb71682100c2338c8b1cf6371c09b8227045e318c65080c100860cf40d1834d0ade3e52233c08b011a023c7568c2f015632dc20180891e6232bc0538bcd09620df43e886d50ec6152c14880cd08cb139c232437d8002194c3278655168208ac1be44658a8232d21bec67d19590d865e6808500a10b9e098801b01c903de21a8cb481c717f463140b38222318a000c001011e2d0407180b3185e027c051821081672d04047800101c632ec3a38cb3096202140558cb7080602cc65780a9179a0d841738cbd01ee33c2173c43908c903de65980ab196e100c0358001010a2d0474a80f7196a10d4231853f06f903de27a85e713360b9c14840b380021d1c65980ab196e100c0358b41011e038c65d84b1010a09a43178593078a2f3405984bf0a9633ec07b8439196a32f476c84f51d29038e25883c301c63bf2000c0ab196e023c045808d168232e421b80010a8632440538ead015a2f346178caf08ce12fc1e184af01c60e7a257c3c3096a12bc38a44bf810a02ac65b8cbb07aa18bc78744678002022c046808f015632dc65c854319223ab46178b4107f60ffc2018cb5196621a46ed85270b390d863c381ff810a056a0e3c0851cfe1b241ea415b8d9a0f52000c0ab196e32e421b815b185e027c0518caf038e2f340558cb7010a1e1c3c286cd1cfe000402641c7810a02ac65b85a1136632f465d859506c1056e02d80ab196e32e421b815b095239fc04280ab196e023c3c284630806376c659415b9972016c0558cb7086e021435c8ca70f0a139c23183fb07fe056a042c0ab196e023c0428cbb07560e945e68cb30152027c0538ddb0e8e32bc6178c91095232e43178543015632dc21b805b0d86329c1fd83ff09ce056e6778cb4810b0e8c0558cb7011e021418e85650b2a12c42f78eeb197202a404f8707186232bc61781ff1cfe1b52042c0ab196e023c0448b41197a10e427c8cb908ce32cc74083551bb612fc2c781c70b3212a425b8c73010a32bc05180ad185e324402d8543066e318c252804511d6056c45e8617826237ca19bc1391af6275a042c089010a30bc020828e810b02ac65b8cbd0c5632e421c805b066e32c417b80851959119e27c8cb9015632dc21c83a7179a02a404f80a7195e30bc648862b080607fc2a1846689f302ac65b843907461d1c7b28cb3196a0e9c03083fd179a02a404f8caf185e36840ffc62903fe3282055c0a5015630bc5e684f90de517f60988135191602fc7e044f989f232f405580b1077a))) (q (ReplayFast.packedGroup 6 0x3463183c51a0232d4030843507fa04540428c90806732cc29f8cb7010e152c65c84370066022e08a8bcc806700041d38c41008a1b4c65a878d00d2340476c8dfd08d20f0c1fd8cbb006621a2043ccb30a7e32dc6488087179a011465a84df1a01021e1e28d01196632dc65a83fd086a018429f800d18c602167d88c2f0c2e184a022cc411bce158a01ec44f010d00ce311861519790036019800d168200f40458085196601142528355020a0d6c4b680c10a1e17ec10f82c10aba204a042c0b5001a04445e6803d185e009c29f8085196e15442a48c91197202fc65a843b069e10040618c8b0faa05e407180cd0ee9038e19a8cb500660f7427381ad02d232c419d82e5195d033636686f2818704d411840bf801a022c0614085811604445e68085086e10d465c8f65196902d601e8c2f02222f3411380b5196e02fc1d183b71b8e100c65940bf817e32d400680c38996340205fc0b5196e089c006803302222f3401e8c2f004e14fc21a85d1010a0e8c1d58cb319760114252810501860d6a05ac001001a2d042a78443077a019c0c5403d800200340198111179a06a40668ca1005600f465b8549082632e47d48cb4807b003400080330352143c6528455007a134426184a5064100f622a800d000200cc0d4850f194a04445e6803d196638dc04284371972137c7b2403d819a00cc01e8355076e04141c480b5017a02fc6398c8b01c6030c2f440cd801a000401981a90a1e32945a08244813f02843c3408b89be0032042c033001a14fc04f8c411bce37f2019c00d0a7e04c40198c2f029632440428cb3019a32dc0bb87110d9a310404540cd810a32cc0198c2f029632440a8800d026214fc0008b4102222f3401681770e221b3402683a3088611fc2118fbe810b00cc6178001010a107c07440bb87f6105c07b8462810b00cc617814b01760032019c00d006632cc04280bb019a322c0a28033196600340008b411f7e1074074c3b51e5503360428c9102222f34013803319660034098853f09ba1c4438786cd0dae0f5403883a307f6129422b40bb8e8e3d9a042c111006632cc0228131001a04fc645808501fe31ca042c55101762f3402d853f196e021465d80cd0dde1ae40758435095232d41dc8d00819b32dc5e680270daa1b2478b807107aa32d41fd83a306ae131c6804085804e0eac73c83d507f60ffc36486d3196a1bec3c68f3f09ce3de42898433197a188c2344033801a044401981310a7e00045e68e7b196e154464881770e221c3c36686d71b7601c465d83fb0886344a006c00d077a0212065cd83016701345e640ad8fc21e1a053cea91c05003665b8085099a043c088810119222f3463983b7078632cc65d8c410d921d8c0568cb9014e003464540ad98821b4c3c686cf0e26150c21b81771bfa04c404f40a7889e03340b58cb5016614d2006cc410d961d9c36486ef0f8200b40008b4100ba02ec7018dc50ce639fc35c8cb9087210d465e8cb51cca1a741ae8cb10562029c00681950046010c06e8ca1013e3f32053c35106a61e7a050c7e11799027e00083fb080606a461740858196050c04f81210109027e0568cb300020fec0d48c2f080604bc65b4085820231cc09184cf0fee02b465984a9014e02142548111179a02b4659802d009a1b2c3b386c90ec6050c068836f0912127c3c7879b1a0232d404f8c8b050a028418b843b1f7102862548b411972349477f82330cc23a546838566813f1d8c3778dc503a219cc69240858286048c04284eb099e390c0428143020231cc09184cf09d600040888bcd015a32cc01680d1196e027c62087f70d921b2c3778767034200f40d488c10ef60fec05a8c8b01d2017433980a10ec60d3c1f9854106e20dbc35b8559091635041408f56834332cc65b8c410da61e343648763185e100c6808cab196a10a465e88ad07e618144f2414382222f340568cb30262056c65b81431cf630ba0a1c09f0262050c645805d0b2604445e68c410d921b3c389817708b21ae20adc001037504be00083fb08020e0423a8d911969048e3208121815a32cc000809f037632da065c10f192102b6022808516820d6c0568c8b0196041405a80c1017a31cc071855d102623ac33a84e481c70d54775839d133232d42548cb91c0613a437886fd0245030e06180c106aa2d042bf8d0701c623aa082c01b1179032e042804506aa0e141ad851706f6036406540e3896a0e72065c085008a0d6c1aa80231d8a0214022835b026202b46458b410e8e0444080810f19722f346398c910926032c26981a1097a0f8c27286750eb5032e3678d6b194102b6042804506b6019405f8ec506aa0e142fd80ad0a2e050c0db82c0815b01141ad8355070a17ec00d858a8157380c639408589b2131404240a7869e02866808cb4813f0e9c045c111179902262a38176810b12946598085196e126c0888d01179a32d41d3802d18820ff41a78f870d95021600084d9037501d6082820e80bf227c0384055887210dc65e89271971000602f8c2f013e2f3402a8cb9015632dc0428075000232b203ac437040d000602f8c2f014632bc02a8cb900ea32440558cb70a8610dc00086530c9e19545a0867d05ee322c658805d067635da02fc055197201d464880ab196e150c21b808500b6017c2318e7f0f09017e0558cb7080632cc02f80ab196e) (q (ReplayFast.packedGroup 6 0x108c0338ee880eb01d40198cb5010a32cc1a7803b001a318c64584e9078e1c0c3bc81d107f610041b38c2f14c22f34750803901e6026203ac00d18c602146598035007600cc65a8075191602e409984e90116035a03ac15b00ea025c63940a788023ec204bc54f0a7e00cc65a803b0876146c0308df3026220bc74d84fb092e390a03ac15b0a9e14fc0068c63010a32cc01a8033196a00ec21d806100022d0405b8a9d00ea38040988c2f0952390c00a807d061e01ea045cfb3078d02160068c63014e31cc05a89d71a161b3c0428d81179902160538c73001a318c05a89d71b1a1c4404581770a7e025c1d18033196a0214617841f08f5029e0198cb5007610ec030800d18c6041c7088bcc813f12dc7994097812e027c0838bcc813f00cc65a803b001a318c01485f50099025e0068c6318e6027c5e68029009a1b243778096813f0f240198cb5017e30bc20f80b50fee132c23d4097816a275a045c00d18c604c409c83a1185d01de09880bb1d5501d62008e54807700ec65c4057801a318c09c808880ab1dcc2998540807705cc0198cb500c2003463180010e8e32cc01a803d196e10d40538001001a00f42588747089e0e641af803b094e005a01dceff0e6a0154258844f07320d7c00a8001001a00f43a384e50a0e3d84688853500fa046c0b58c2f121a00ea02aceff0962113c1cc8001001a00f416e80170e6a139201ec44f0a923782019c055192200f4617800d18c604e4044844100020ef44f984a9096e01e463986f1066e1b5c29f803308f900f602b8413196e00f420d841900ee32cc5a0808b026201d406186c918822f341ba889c80eb015c2098cb700aa324401e8cb90a8610dc1fd816f1a02118c1e2809e807b0154648800d18c63d94258803d07460f146458bcd14c2139c6eb8074811701546488cb90116150c0bb403d896205ac01e405780ae12c402b805519220034631816f19de34047b784e7078a322c5308bcc80af01546488057196e01dc6598cb90a86022c0bb817902623a845e683a7015a140a045c07719661c4438686cd018631045e683c51a01015e1de8a5e80ab000402b8c2f00aa110420980c080ab01dc6598001196e04545e68c410d92112402a80f10c2232e464584370b2101560348cb7011604542248ed91a020f0c65d858f00ee32cc5e68c410da21f0c36086cd074e0154657862f12d5015604b800100aa1b7c51c8cac811701dc65980c30d92310404540c38dde01e202bc11500ae12a402d8077196600346318bcd06ba12c425b8cb918e601e405b8d0b1c021b3c21f8dbb197a0c9465d405782de003403b8c6300ae322c09b8115179a32cc01a8e7907f6030a02bc9f300ae32e40068c6300b601dc6598035196e10dc68080a787460f14065407780ee029c617407780ee038a07acc910aa220a203ac44f001a318c29e807502d605943878c8b19221bf408f4089996e0034631802f00762f340448cb50fc63c5a044c089014f029c071403b811204546488cb7001a318c3a3803b1972038c2a18cb507fe3ec2044ccb7196639ec5128bcd0db61c4c08a8089192100ee0068c63005e0f1425b8c7300f202dc37886d70dd6289403880d719660fec24d803b1c7d038e1db8d00815712742724079801a318c25484b700f101de0348001082e3d0c7558041076e3bac7b28cef10d217e403b82210249029e1db83570952003463180a7096e31cc4eb86f11a161b5c36783d5179a00ec08a8c91098a335c27840a787463d941d18d0109523bac1ab8069001a318c65c80f71916038c05383fb082a105c01d8c2f005e04dc262807107121b640db8d8d01ea02aa07bc3a31a02000407b8cef09ce041419c8cb6820b12a40068c63000210dc25b8c7306fe150c0668c91185e050475540f787463404254840d082e32dc6178437019a03a625b8c72819b016c0068c63016e3802053cbcd019a0e8c68084a9001a318c0148c8b01c60fec20b84b7185e31cc09b80a700e1038e77583571a02000467785291a6a3bbc1ac838507061a4c65b80471dca042c0dc40cd87463d92061c00d18c6322c09b8bcd000232cc73d8cb7088203062a88480817f00346318139017e0fec2788fb10db61c4c72340bf98e602140068c63016a32cc2008fb10a7e0f4c04c40b589523cca04cc0011c8102160068c63027200044eb83370de2363429f86d70e2213c41fd840119660f2c4a683d7197101e64eb8c728067003463183fb082613c46174017996e0004019835500f200ec1dd8389070a0f8c6808cab002e17142a685fb0a1e10b465e85231976321c270817f1972061c311820a80f300cc1aa853f196e00346318bcd00520edc1cc8099086601e465d83ab0fea021203cccb700660d541db8d01196a021c5e6800d18c600a429f807919f21f6c3c34079806632dc1aa83b71a0232d40438cab197a0f8c1cc844f0132026c000862b195e02d405f838300f2042c2e183de817f143c10f85ff0aa6064413d40b586aa01047cf408787f60ffc1c28041185d02163e0800108d226cc3118caf023232f203ac00d18c6059404340338a7e32dc0068c63196600cc0428bcd188201143678cb50e2634041e18075086e32e42a5808782d63244645813302ed01d665d8cb7179a3104369878d0a7e0e9c6fe89b307f6100c6578075185d0216659853f196e) (ReplayFast.packedGroup 6 0x196c32c865d05aa05fc0bb82a5025304a438d417782ee08b45ac820316a105de59d8203166105ce59a822d16a505be32c85a482d7137c7e241658cb2197c46c8c4b11cd03e617287f90c8a190c05880f9132209ea0b0c6590c320ab45ca415f8cb2056e2658854815b196432f82a5004a025430480ac82b305643058603156905661b18aac82af2e3457382150a6e0e9c5c0415187562df20a6c22f04d9052e55988d10ae21b1a0a4c67f1a5505162d6851e828705140a185da828b138411b8a7482871aac53a40b99f6a02e44de405b80b636120a0c05b182d04fe02d85308277016c7cb413780b6357a09ac05b1ac504ce02d86b8825f016c6cd412580b6361a091c1df19ba069c7e9412181a6218a08fc6a701ed047635280f6823306c47a98872820b006c270884081ef388454684e1034903d607a822d045e2d3a07acb2d04562cba079c5950ba903c625b8d0081d30a0c75e40b989c202e203cc2b906d616ea030c445147901762ee818d062a144426a83190996137c52d878100c229ec2c9805d151211dc0688ea302ae01e408e8f6d0cb6082c55984ed1a76200a03cc06b08aa108c7198a3280bb296c02e84cb14f617740c6831500c22a246a0879300f21e944d5887f041604746994079818a0b1c2e640618256018202ec4cb14f612242ee8f47065a0cac23784711466164c76a878f0f321e843a6805d058e1afc05881c51b221414121811d1512082c276405d86520172030c51102b213fc26f8a5e80bb3d444d5405b80ba189c02d405d8d56016e02e805b09c220d441886a910f5016e02d84e100bb03c4446405b81d203cc02d88950d4e03ca02dc01b00b61a9c438405b89b604ec27182f3099e196402e806100b603d43d5870b020a03dc42b88111d8601e467287fa81ef136c07b851d091a133c27184db01ea1eac38587a50f3a1e4c02e806100b6204476183650232352444141198cb21ec410a8c1d1daa1ffc193884a820b03d43d2879d0f26208440d881f091a147460e8f931046332c44140f580ba01847588cdb10ad03ce074887910da21ec049882d01e6133c43340f38cda0174030848d0a4a13cc3d2879d095503a602e805b01d2196400d80f31082133c27184db10ce20ec00b813b1102124428487fd10923b0c69f8ed481e7006c32c80f501e61244353880681eb0c2409d88811a7214247f580f501ef1a9c43240f580ba016c0698ec30e0a1e4c2518ef309c601e62678079108d03ce00d813a81e31a9444a40e9912a1a9c43c408b8d06006c356808a81c7324c6108401192903363588a928197328c14d40c9873a0e7c01083e081871a9c53440c18bb60a9404a82cc817f237404a88e0817700841f28d6881731ac400b40b584fe1bd2059c2a5097502b615282b681570a9424c4019803a0062050c3a305d9027e152875e813309dc18181bf1d15025e152819881170a9404a819881130f442ea4087804e00b462240858a1e0c3a03ec45f00da3e2203cc3670fed01de7918453067e12ec1ed830d059226a203ac01d1ad1019e2db891280af19ac2448d2680ab006c3e440258d060a9401282bc807b0a9415e403b804200540e440338f520c2a014cf0700561c9a00bca41148900362a18d24800300040068c6300ae2f34014803b192200cc65a8061077a0f0c1db8cb7197632cc62086c90ec615042738d1f1dc632e2000c057179a00ec6488001002e32cc01e83a7196e01062218dea807b00f40068c6300ae2f3401480791a161b3c059403d808232dc01e803b01e901060198cb5002e32cc02b8bcd074e310402286c90d9614fc3b180550a8215a465c403d802e32cc02b8bcd006632d4221844f196e32e41d38c41008a1fdc364851d0821005e1aa801709520e6402b8bcd0866003463180290066058465a4017801a318c02b8bcd0052005c6b78078802f005c01e83e30b9202aa00bc067002e01d4033803d00763244019800d18c63a6c2618041185e33f40448581026204dc06f815f1915010626180750a1e00ec6488b41008210941ad814d00763244551850d019101d603a8067007a0c7465e801706aa130c2648397070606d408582ac802f135400b407580ce32dc01e831d197a0d540198cb507323a0474d84c30992021c1c1810b090a0f7c519406780ce027c63940679682000403a8c2f006632d401e831d197a10f4066403d806632d40008b4100ce32dc04f8c7300ea30bc01e8cb90876033203ac41f008201f2033ccbb00ae2f341d587f701d2015c5e68cbb075600346318029127a013202bc03b022a324201dc067196e015c61780771966000401d83fb1d56010403f831b00ea00cc65a8355010e0e1c28a80c8807700ec0338cb70a8600cc65a843b00c239fc361870d1c5901de03a806700ae30bc01d8cb70a8600cc65a843b00c20034631834f07fa01145e68077074a32ec083820518e632bc05b8743197a15942548e0080ef006c01a836508c61e1c3c487690e260dbc0bb80d30262184c49440758076019c65b8543006632d403a8cb3008a0f145e640758746019c02b8c2f007632dc2a18001079e0284388878700ee05da033c3bd010a32cc01d8033196a00346318067185e10042788f350da9019e03a80011682110c1978e43002a110c033807d08421a640a4818b00f501f622180671c8201f4203884280cf)))) (q (q (ReplayFast.packedGroup 6 0x178c5bc86c9016e10243778133172203ac21d84a91a022e2201ac05b008a07f410a80090cb619641d4800700f2078c2c78ad502122b3c16f8853022e0bbc5668ad1016e002c56e8267006a15dc1994035806a196c32f853f099632ac680834d00762b840cd80a715ae08f4565405b808a07f456f8b8100f20bbc02d40798cb6191432186590b52001c0f185a680b7196c32c801f1702001c0f1858f02122c540048b4505be214c6f18c35160e2ddc6858d8113ae102436484a916fe340479a8b7a808b06bc22a865b0cb2197c022805b077a0854221808f007a0ae42dc8078811f0024348834b1eba20a203cc2150cb6196432f82b908f215f202dc04516d60166023865b0cba0ed41ad40458cb6196432e865f011e011403c8058808b2b6c0228b7307520ef410a404595b600b40228b75077e027c6808b6d087a016a04fcadb16ea12c45b8843f00b5023e00486911eba3f1203dc15905462a9203cc2b90b760dac7ac821480b3196c32c865d0cbe0ae42dd836d01650116004865b0cb2007c10885a3033a123c1528b73077a001a00fc65b0cb20efc07940098d1e196c346865f02be05ac10a87c1008a01ec12d80090b52007c2288cab1bb2016456f817d1c463ca410f8079041e090401d407982d6057c0228059042a002403d84511bb22b7c347868d02fa096c3e08e231e52087c058801f15aa32ac1a68f2d0b1e07d408982ef02122b4c5668e77159e00dc11d80b703362b5a02cc15f00f605ac2288d0104b61a3c346807902a2016410f823b0c3d01e6100816b03ee057c03d84511bb234040048045042a1a3c32d86590cba1a3432f842700f23dac59b8b6f0ae6027c16a407982d6057c03d80a9040207dc2288dd9003e00243e082150d1e196432e83a5168a2cd45b584e5022204540838553160e2c54732826116ed007e03d816b02be0732004c00903da002402281eb15cd002603d816b02be3cb403d804500121f040b5815f0d1e196c32c865d003e080c1028adb15aa0a9403c827704f202fc15782ab159e2b7471d8e65030d01e6152804502d6085432d86590cba197c01e82b90b760dac56f80df0d560fd4152804502be0abc1558acf1bf22b7200fc07b04b601143e0816b042a057c32d86450c86196432e865f197e2b9c5a58451003e0d541008a5317022dcc047827700f1023e5b982a5008a2b9c054807b0012057c32d86910cb239dc05f8181055e0d146fc8b1880f701ec0b5815f0cb6191432c868d011e08141008d010bd6001c0b0817716e5023e047804502ee05fc56d820315cd023e03d816b02be1a3c346856b011d01ee022800902d6057c347868d0b1e01ec0fc820303da081456d8ae915a62b5468081971b5e2b8438c8da704322b5c0bb808f043e224411d84270176390a050c2cb11ad01ee322864300f6169a047c04502d6196c32c865d011d01ee346864502be05ac68085eb008a1a3c32d86590cba07ac0f08ae915ce2b4c0bf807b043e023e1c182d515bd01ee0bf804502be05ac6808ae10cb619644488ef715be2b5c2b985d9155d0116022827700d71964792404582d6057c3468d010d1e011410f8891084e390c035865b0cbe00ec03d404582d6196c32c865d070601140fc81ed01423e9404740a18cb619740b580451442057c0fc865905aa085c0c58f22811f2cd446d8b44808b196c32e816b0706057c6808049042a1964272853f0b8e01141d5817d16f901165c48b8d008a2e02004c16b02be196c32286430cbe089c004803b03f2078465f839c8013089c0b5815f011e02840a88e431a023ccc62b80150b1e01ec5658ad315be2b8477483fb01f207b42b28ad515d202ec6d78ad700121c6207cc16b042a057c32d86450c86192432c865d0cbe191c573857309ca152432b8ae501f20bbc56d853b013f16f404f407b82d6057c721801518ae3ccc05882150cb219740bc816909ca15440b983a915f601ec59441738cba057c0b5865909ca15440588af5164a01ee03d81311ce203e20b4c15f02d6315c2c78e43002a110c058868f0d1a080c0f68a210576087c03d81310a7e02c43e08e4f033209d4062818d0e0239f40b4817283331924348837282f300b40158b3482e72c8c5908b0b1ca62c6a0a8c20103d6081405887c102d6057c32286430d22110c62b85a707b20a3441988368143023c0508227014605ac0af868f0d1a3404448842700fe1be400a8e4b02d6057c32c865d0c3502860b5815f0d1e196c32e868d15ee02840bc8af4814305ac10a83a5074e2bec1028aca811f05cc035822702d608540af868f0cb61974346808f0332087c1c180a102fa054456f417d87520e9457140a18cb619740b5868f02be1a34035822702e6023c0cc821f070634042d48255042a191432186910cb207ac0d080a105aa32fc10b8111072605f20d0c2270d1e1a4432c865d0cbe2df45bd83ff0662044410b88af00fa2c1a047c06b011e066612a87c102d6057c347868d043e070a047c06b02d608540af868f0cb61a4432c865d0d1a023c5c6821f07062e041d382d515ce0cc410b418b89ca0514422408f84aa05ac0af868f0c8a196432e868d1a0215942f58d690042392c1cc808f04f6061e1f384e482e701ac0b5815f0d1e196c32e868d02e605e610f838282ef0a9432d812882e701ac0b5815f0d1e1a340b9821f02d6) (q (ReplayFast.packedGroup 6 0x1600f81f1008a002400580250d221a34125802916ce2cec5ac80050746055c7758b951e362e22002c01f03e2002401286910d1a01141258029000a00d2014c65b0cb205fc2974005801219143468b67167601340028b94803f01140048035004a196c32c82130baa0e8c0308cdd003e01f45ae8b3116a201340148b750bae186203ec0090d221a34125865b0cb2084c2ea80791eba0fa432c865b017e197c04a80a080f3196c32c865f0572059401bc4df0115007e022802500c2337401b8079003d01ee004860d0a3e2a8a00fccdd0012191432c868d0ba617b400f407980121a44346802519ba092c79186e30686183400981d302c63dcc09140618cb20fbc79240598cb6196432f8059139d0116012800b0012078c01d82a516ba078c0f382a516e605fc0eb819d0c5e017c322868d008a0874168405f8cb2196c559868f0cba1a3432f8dd5047e2dac2188292808b196430c82ad16e900ee0ce80250c921a4417a4035804a002c00486910cb2197c56c8ae3006a2b9c317803b033a078c56d82a5050e00f201dc025006a2b9c0bf86590cb6002456c800b15c618bc559865f00661a443468ad3007615c40d8825311762b8421a812e806b002c571800915b2009432286910d1a07c40f38adb15a60a9466e8ad7049608a401a8ae9000b099400240358cb6196431588fd11ea02b447c4025806a00942cd8ae6804b166c0058025044e011401a8b8d00be168c5ca405f8c5609bc03c873b16761b341618050804b0754022803500161a3c32d86910cb21974346865f00c2166c2d18b8d172a10e4315807916760b0c0f18dd5047e07bc5b9808717022bec21885e30b5e3b34201805f004a01f203cc62b0cb6197402683a3074e2e041c1889107f613bc57d404d8056196432f862b0f02196c766804d03621b4c559878d0d5a1682030c045006a002c32d86590cbe2b9c571859703e2079c5748adb15a618ac2d780250ae1011601a80090b362d9a01ac061008a002401a8ad900162d8c1d582150f821a4432c865f03b2078c5ae803d071e187404e860c80c30114004803515b2002c5b183ab042a163c59783ed0da2076c3e18078808b002401a800b0c5a2d8a01ac00b006a189431785a3171d00d62c78035001601140ed83a300c201e62e081270b7d01863e28df080b72cdc0f18b6e808b196c32e821502fa0eac5be835b0706224402383fb15ee13bc59b40358016196c32e8ae30c5e00d410a817d15be0e0c448835b07f62b2c02384ef15a500d60ed858f0cb600d4093871a806b0e8c0058ae30c5e196c32c85c1156626ac3d9873b006a2b6c0f183b7007500d632c865f0f0209fc32e8a5b0012196c01e82c9099a147c1398a7b044e052a005c00b0b5200d4004821300830bbc035403b95a615cc56f4037801203d45798aed04522bc200fc2ad16d22cf41148b5a80170ef400580350012196c32c801f0baa0ad4106824700423a3a00fc01f007600dc01a80090b1e0114128800903e2016c597804116d1016e02d8b3d165610fc09a8723026d016e092843f08762d345c5814f14be2bf2022cb3b172a010621f8124803f002c01a8009003e0ad42238009041a168c2478021073500ee0058037007600d40228041001600d4004865b0cb2023404d826704be098c241820d0a92175459c8b6516922e4c5ab858f029e36a457c85d914be2e1a022c03500120ad44a782df04110106020865b0cb2011402d8b91167217540f8858f11b62d2202dc17105de0cca022c0090c1a2dc40b88332807700d4004865b0cb20b1c10982090b36175201bc041001600d432d865915ce175401b854915ca166c32d865915ce17542c7803515a6002456c8ad5029e04ec565843b14be2b8201bc65b0cb217542c78ad30012197427284a9006e2b3c01d820915aa044c6d78acd0ec21c7201dc0090cb2197c0f8860d15b600f43588096806f002408480fb0c1a08241318fca8017002c57383d100820024348834700d5002e1de800b008a00d40048213022e00245b38b7900561a3c34886590cba1a3432f834716520cec0898dcd0172178c09880d30e6622aa005c045006e163c01a805b00c2010403c853f023607c401d800b1ad61b243678d7d0e2636bc59081671685002e0048b5f167e002c58840798082196432e847b09ca0fec08d84a903e200ec0dd802b0012029402586c90d961bbc6be86d700f2275c58840799b5e18a45774041815e0102030c0d10012166c01d825080b704243488009068601aa022c037006a2cec59980090b36094459581091bc62c3201bc0371f8a01145c8805b08e62b9c01a8b3b1dd62e2421d812480b73f140228b7900122d9c3488551068e2ca419d865d0172196c67683bd170208541b3817b137100de3248691060a00dc1de8cf4806f00240228ae7006a2cec67680371652018436886c100b60832030c04d07463bfa02dc00916ce2de419d86490d223f8c0a68b5915f609740528061060101660d88924808b196432d8088806f05e456f803715a500d602c8035008a196417785a48077044c0848acd16022c146f18afe806b01140fe805b006a2b9c0fe800916ce085432d86450c861974346865f03c601e45ca85a71dd63a3c2f58b89007610f41138311025e0dac03d4079805a042458c800916961a3c348868d05be214c1778de30096) (ReplayFast.packedGroup 6 0xcc06a831f01a2199434387e90e8a1a8c35587c91ea226b2019c17f038200a600d8322804b000418a82ef0d7e0314265851103260514198825907ce141402782fb01ba036439b81550c01007e2d98214801f117410a400b86d60852004c0010109001608e8004800f0db42bd821a800b001c0028a88800f138408f8678800b1a8c07b40018082000408a80348003007c00082ef0051000600080090016009400f8215000e001410482110b52172c10a8051001e002434887171f89003e3678755035e196c32c865f0d6600cc15c82cd1dea1efc3a6803b006e0b4c13f829b04fe197c32c865b0572197405c867b001d00ee32f8659124a1a9405540338c622dba000c001006600d6004860d00d500ce177801f005305bc10a4001822e196432f87810012002c012801f042a001c002865b041208440d785a90b9600a401e800100a21b44360827104de089c3578ab30bb6017c2ab819502321c82014c009042a0cd40148b6f04e21cec3668c41053e2daa014c6590cbe1e04004865b0cba0a942d785ab012a147c060827f0fd6032a012c0050cb6190c32486590cbe2b5401d8025159a00cc08680ff15b62b3c1628028806700ec00486590cbe00cc56d860d007900ce7d68025804a00ec0028ad50cb6190c32486590cbe045c394810315b62b3c014c03d055e16aa012c02501a2007c01d800b15c62b440a08ae500660fec56f83fd15c2100c565802900d20014004868f0d220834108810906ba3dbc66280cf037a1df2019c01f0076002c571800515aa001c568814115ca0024019821105be0bbc0848acf027e2ba42048add12120acc4b94033803e00a61e18214804b002c5718007004a18bc0198ae6804b001c012804700522b2c01a800b15c6007c32d865d04de1d043c68043036601141fd83ff1c5e27c457040458d2200243468029003e002c5718007004a2b2c0238035000a2b5413787390dae1d043c68043049e392403983f9086a34645748ae10b1e3f82021c6590cbe196c32e8e2911fa0fec356846a806b196c113822b033e2b5a019c01f079a0852014c02900662b9a014c02900162b8c45d8ae1086a0094003801f0cb619743178e4907f60d541c540338052002c57188bb15c210d40128047000e007c10a80090d221964346865f03fa2b6c019823d0076392401e83fb006900ee00580070c622b8a01ac51f06860b843064033854a01ec03c402991760094023800b15c6001c32d86590d1a197c113812d005207f456d807b0c6200f2014c025035e0d940058ae3000e0014004865b0cb2197c57382110c5e05fc16382df0f022b0c559868913550096002801f042a00243e3401f800e0014004865b0cb20e8c00f8ad5004a2b7c014820d15a617542c7814f11222b2a014c3a30cb6197400f802515be0d5460a40258016007c57183a3000e002432d86590cba197c1d28ae70baa1654574862b004a07f456d82a5007a16bc28f836b0396296a012c00b003e2b8c1d28ae70cb619641d185d50b2a2ba421c858f000a2b5409d8ad2803f0e8c002800b0cb6196400f8b47004a2df40be8b8d0baa163c2ca803303fa00a2019cb7d005a002434786450cb21a3432f864716de0a9402586c91afa073c1578b1701e23c0c0818b85084e17ac280860d00ed009600f83a3004900a646d8b36804b196c32e8383001600145a380070d1e1a341aa8891182a0b0457b8583166d007e1d18007000a196c32e83a70756007c5a58b4507062244269831d07f62bbc5958b4d0c5613ba00fc3a70746001c004865b0cb2197432f801f058617540fe802516d60a942ca8b830c5600f42d7851f0c1a072c08785e1160d009632e84d2803f0e9c1d180050012196c32c820d0baa007c59a8891063a2bb459e8439052d007e2c788da800f001400580090cb6196432e8b6315b22cfc00386c91afa007c1d183a707562d845b384d30baa3bb4597401f8052007c005800916c62b640028b3f000e1b24377865d0cbe009416382090086334c3bd80bd163a396c58840258012044c5ae401f80122c0c32c865d0cbe007c01280290bc2019c01a803316ba0bbc45586b5042a197426f80168067007c005800916c61a4432c865d0cbe00cc2dd84590e2e005a01ac0350cba007c32f865900ce17840058009000a2cfc10a803b058e003c1548209042212240d785cb09ae176a01dc65d0cbe19640048b5d05de177a01ac65b0cb219744648a4a8067002456c800b16c6001c3648005167e003c15784a916223c042c88b1c805300240148214804b002410a80250053137c28f89d0804b197400f865b0cbe1a8c0e5828a803f002415282df16b9001e028800918822d8432d865d07460d5444881e50fad0016012800b0012196c32c865f006a00145b18007171a00cc0bf801f058e016c01481b104522acc5aa826b19ba0b644e740298012002c01a8025000a001c5c6801f03c61a443468029009a092a00fc00b004a00d400280070012084c5b782a50075001e0048b630cb61a4432c868d0baa07c40f383a316de2cdc6f482a50da233743608b55049608a4136833500f100160128045003e001402681f10012196c32c8061000e05fc02c8b2f0c5e0bbc4ea84df107d01660bf86590cb6197c01981b115660bbc359805880c300245b38b3b04522d62002c01f004a0014026c2df19b9))) (q (q (ReplayFast.packedGroup 6 0x8d4007401f800a133c0028029093a005c070803b003e173c018c0310085007e02480e1006a1e5400f876d008601041b280ac806b00a424e8017005a128c24f8365001612240208a62803f00a401d87950eda0c1c00f80a8801b00142678111006a00ec01e800d07c60106002868b0c9600ac2c281f705ad0036002868b0cc2038424e802900820034021836504fa0114524859f190901161f78011004a127435388ff135a297446981b10b0d00360708041008609f43da80050d16198424e82db1de6002c3c78c610f360032021c3ef00520044012849d002e22fc4ca8a9114d212cc4774041893a00a401d809d002e00c63528a99152629b40058148805f00bc0188035806a00b2018c0050222133c01d803118d200f61028309069500c605883e318c900be00284cf0076315c00880e1113a041c088803b066a319c64c8c75187600b405b8139005e05d4388870f0dda363436b80d713ae13c4353804d119e017c0184035813a00d201cc4cf0076004400d849d09f900d635380318022009424e8a5d01a6234a016c04f0022009424e801701a622fa00ec60f18321d9462e82ab0e3a1d54042401380361274009801d01c900860d888f9138e237a008c18500210056334866b028500460148005062a0d2c01a8015007a07dc1a28259093a2a0413b81f90d16192c33b80111c7e03a46808f2d0be604f200ac315069609dc0028035062a0d141a58259002a00e40888ea302ba054c540869300c6019402982fb0aaa04f401082a6805700142c4868a802b001401e849d150200542e7824d004f095c0ee8018802b00140a284cf002200f401a802908f62a0418a834b002a04c424e83350706009c76c86e9005a00ac61b8c9703d23732015c0a5005500b65e38bbf0d7a00c45d1402b97b6158464c4027800a05142678029150204c40128335054a14640808027005601040168dcd1852323c3f281b1028d01061528ba917962ed45e181e902ea01bc388822d0ea62f540428cdd055e2f3a015c2a50052006c19a80a5014200ac5128b9d173e2eb45d58b9903da150c5d082af10dd00ae36c86db0ea61c4c0428175178a2ecc0f687de804f009419a8041004e2e945e48be7178207a42a1806f1cc206c41bb4027808600ac0138c2c80870a9402586cb0d9e1b5c3aa80851b9a31c461382af1db20324071807080832f9464e86e7195100460028011062a0d1426780dd0236024c6fc4015800a028c03f80151502133c1ce403d89c6001201ac00509c200d201dca81000900de002858d0b9e192c0c1402989c20012012c1050009008e2908c84801f00741898256801309241a440078d4e2682002c49500aa215416780070d4a3c94002885f06d23544184800900d6116c022802903620162004c00710be1a94167815b00d212246a8800506d23c9402784df001e127c760803a800b3c9418a802510aa013c1c8871700b6051430e88450fa6137c13a84550086116c0488d9110be023402684a30f2a1dfc2028004800f21540038f25001217ec01b4009800e006c3c0850f1e4a217c014800900f200dc01e85f701160162004c0090081001e00d8f2510aa1e9c792885500ae18f431d8781000e013c42f807b004606bc14d874b0f2e02bc25040238f023c9402e808f0ab61f4c1c882251a8a020c011405d9e4a0bbc3c08e8d072a1a540c9805b00c23d0c26f805d0047130401140578f023c9442a819100ce3c94039807b10be132c027807d09be013402b406784fe03bc03340079e4a2154027885f00f600a4043807700361e04045800710ea0e3203bcf250f4e215202fcd2b0ed601d2020c04100bd01d600f80aa800f0db414d88750e961e5c003403b809a102a011c07b00f20224303807680430074010856d0045009642a803b00ea3c941f780248047008c11182a10be211341f8407580ea17dc02f40758abe3c92002c08100c60012012c7a709be0092030c4e106121d242f28e651066026c225852d09c2006c26a87c900c209fc04b406189c2051428d809500ea018442e812101da06c40598028812b006c27081450a361a941b4885f00fa025407680b388b608d404683db0fa502c60508c5718cd013e270801b0f92013c05880d306d102c626a885e809f132c1f780d114ae14440c681450aa6157c02184230072013a057c4df009902b61d7821481570eb410a40a987620852053c3b3042902961d3821481430e9410a409f8752085204ec4610429001627f8004813714ac002408182560012031c50b000900fe031803f010100a601485b0812f00a406d40958052052a02ec02900b9023e01485da811b00a4217408b805215c2044c0290fd5021e0148292810b00a4169407d805229ea03dc029146501e601488d080ef00a447e407580522402039c029159101ae0148a3680d300a453f4067805226aa030c02911a9017e0148189110e16c202dc2ef106d01663e98a4f06d6137c10a40339e02031c6fc816d00ea3f4a014c1fb0d4605fc24380290d061aac7928749006626b433181af053901162878044806f143c01b40518f5a22ca014c2a5005101361b38214808f22dc45080b511310006000840e808b0004398404380021cda020c001047100f6000830e80770004515403780023db201ac001064d00ce0948033110e042a019c129021605fc014801b0d06) (ReplayFast.packedGroup 5 0x1ac454c400d8eda1eec2ba8075013a2a4a004c005000e133c1f7803b004a26b455f8ab514fa09fc338800b07ed001e00284cf00760f8c002858d0c96193c04c85cf000204541f7803b00320f042c282e30d2a0a1c1a082fe80030014267800f00020d94003804d00160034353800915690036358800e801300141f78011004a173c01b802b1162288c4c181af0ee1001e24e802910b1000624e802910b2001400784cf00220004003868b0cc2002435888b90046234a004c005001e0004003868b0cc2133c1f78025097209fc35889ad00462632003c00507de00942d485cf0012034c25c88750c7a09fc2bc8006801300142e785a9099e127401d80110d62233400680508003001400780e1099e0fbc24e803b0022009400d8001001216a42e7889b001a128c6958051052a011a006c7950f1e1eec3b6879b001a122433780ab095602743e7400d917215d445b4009835e009400482950946007c3ca80130eda012400680ac8013001426783ef007600bc00b4001835e00040178009003e004a004c005004a034c00082990c7e0afc3cc874d0c721e3c00780e107de00ec2e786b100422672000c005004a0afc3ca876d0f1e034c00780e1099e0fbc01d8031004e18dc33080150d161634000809d00422ad2000c0050b5206bc2678029014e0124004801d18f235ac2bb847b0d920c24428800118f63cd463b401d800a133c1f7802902023c0463583eb08f6108c21088808013001407084cf07de00ec008801b093a0cd406f886b117a002408d827903da3c046fc8fc9003900c601282bf0f2a1db40d780e7006200cc00980490159004e1f7803b0022046c0098256806700140738025057e1e54362876d0f7606bc00780e1099e0fbc01d80110b52173c05380490236004c00482690066050c13e85750c66182453940338f1e0fbc014803b004a12240a386b1004100c60028025035e003c07083ef00760044006809d0236004c12b85cf0d4e23fc0d88ab4804f001401282bf0f1e1e6c00784cf004e1ac413e4027891212b200fc005020e133c1f7803b002f0324107400f800a038426783ef093a00a401d8011004a00b400b88bf0062173c2c68661001e003400f84a30f1e1e6c019811b01ce00d425c81af004d00d61f78029004a18fc13f84ad131500ce01c8004803f00ec008801b093a028405284fd1761003e00280e10062173c24e802d099e00ec008801b003e13f40074031800a00a424e8017099e00ec018400f800a046c267803b001e31bc5d783e3013e31aa007c00507de0384345864f10b6133c78080290076006c2bb847b06120c0419580fd000218741a580331c76)) (q (ReplayFast.packedGroup 2 0x133c1f78029004a002c353802d117e2654477800304fe01b43638a27035e0a22005c0290185002600284cf005200241748009000e122435383ef005200ec012802d1522265454b849f138e1e3a004c6a5000f00142678029000e00240078013001a002c0664013805210aa006cd2b001a1e52007c0290076) (ReplayFast.packedGroup 1 0x20bac0024001800a0bc400284e30052127442c80070d4a0014004858d0c96173c04c8001031e004401f8007021e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25227 : (runProg 6 (evenMask 217) (s25227,get4 s25227 0) p25227).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1.H4 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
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
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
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
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  intro h3 h8 h15 h23 h64 h76 h84 h93 h99 h108 h120 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u35 := (R u99 Z1765 99)
  have u44 := (R u108 Z2242 108)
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
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s25227 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4104,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z1013 84),(R Z5690 u120 120),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1931,Z6891,Z1931,Z1931⟩,(R Z2821 u120 120)⟩,⟨⟨Z297,(R Z4691 u127 127),Z297,Z297⟩,⟨(R u57 Z1250 57),(R Z5820 u120 120),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2080 u120 120),Z7297,(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R Z3069 u127 127)⟩,⟨⟨(R u108 (R u76 Z576 76) 108),(R Z5312 u127 127),(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨(R (R u93 Z1496 93) u125 125),Z6118,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,(R Z2346 u125 125),Z3446⟩,⟨⟨(R u76 Z790 76),Z5462,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1757,Z6622,Z1757,Z1757⟩,Z2598,Z3677⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4279,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1062,Z5723,Z1062,Z1062⟩,⟨Z1965,Z6933,Z1965,Z1965⟩,(R (R Z2876 u120 120) u127 127)⟩,⟨⟨(R u71 Z362 71),Z4957,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1336,(R (R Z5851 u120 120) u127 127),Z1336,Z1336⟩,⟨(R (R Z2161 u46 46) u58 58),Z7491,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R Z3237 u61 61)⟩,⟨⟨(R Z621 u15 15),Z5347,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R (R (R Z1574 u15 15) u23 23) u29 29),Z6298,(R (R (R Z1574 u15 15) u23 23) u29 29),(R (R (R Z1574 u15 15) u23 23) u29 29)⟩,Z2407,Z3506⟩,⟨⟨(R u65 Z845 65),(R Z5498 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u99 (R Z1817 u67 67) 99),Z6718,(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,(R u99 Z2656 99),Z3733⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4503 u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1114,(R Z5771 u120 120),Z1114,Z1114⟩,⟨(R u71 Z2007 71),Z7003,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u65 Z421 65),Z5040,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1389,(R Z5868 u127 127),Z1389,Z1389⟩,⟨(R u99 Z2235 99),Z7649,(R u99 Z2235 99),(R u99 Z2235 99)⟩,Z3326⟩,⟨⟨Z680,(R Z5389 u127 127),Z680,Z680⟩,⟨Z1640,Z6410,Z1640,Z1640⟩,(R u64 Z2462 64),Z3551⟩,⟨⟨(R u84 Z904 84),(R Z5622 u120 120),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u99 Z1851 99),Z6785,(R u99 Z1851 99),(R u99 Z1851 99)⟩,(R Z2691 u20 20),Z3795⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4583,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1171 71),Z5794,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2047,Z7074,Z2047,Z2047⟩,Z3018⟩,⟨⟨(R u76 Z480 76),Z5220,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u84 Z1429 84),Z6006,(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R u108 (R u76 Z2287 76) 108),Z3384⟩,⟨⟨(R u71 Z736 71),(R (R Z5416 u120 120) u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u99 (R u65 Z1701 65) 99),Z6502,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,(R u121 Z2541 121),Z3613⟩,⟨⟨(R u84 Z997 84),(R Z5660 u120 120),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1898,Z6847,Z1898,Z1898⟩,Z2749,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4207,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z1017 84),(R Z5695 u120 120),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6896,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z2830⟩,⟨⟨(R u71 Z318 71),Z4715,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1271 121),(R Z5835 u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2086 57),Z7314,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u108 Z3117 108)⟩,⟨⟨(R u108 (R u76 Z582 76) 108),Z5318,(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z6162,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,(R u126 Z2382 126),Z3456⟩,⟨⟨Z798,Z5471,Z798,Z798⟩,⟨Z1762,Z6666,Z1762,Z1762⟩,Z2610,Z3692⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4308,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1077,Z5736,Z1077,Z1077⟩,⟨Z1972,Z6941,Z1972,Z1972⟩,(R u64 Z2887 64)⟩,⟨⟨(R u71 Z366 71),(R Z4988 u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1343,Z5855,Z1343,Z1343⟩,⟨Z2189,Z7541,Z2189,Z2189⟩,(R u64 (R u62 Z3268 62) 64)⟩,⟨⟨Z632,Z5356,Z632,Z632⟩,⟨(R u93 Z1580 93),Z6342,(R u93 Z1580 93),(R u93 Z1580 93)⟩,Z2428,Z3522⟩,⟨⟨(R u65 Z853 65),Z5504,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1834,Z6726,Z1834,Z1834⟩,Z2666,Z3739⟩⟩,⟨⟨⟨Z141,Z4527,Z141,Z141⟩,⟨Z1123,(R Z5776 u120 120),Z1123,Z1123⟩,⟨(R u99 (R u71 Z2016 71) 99),Z7026,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,(R u121 Z2953 121)⟩,⟨⟨(R u65 Z428 65),Z5045,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1395,(R (R Z5872 u120 120) u127 127),Z1395,Z1395⟩,⟨(R u108 Z2274 108),Z7743,(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3351⟩,⟨⟨Z686,(R Z5400 u120 120),Z686,Z686⟩,⟨(R Z1657 u128 128),Z6438,(R Z1657 u128 128),(R Z1657 u128 128)⟩,(R u108 Z2485 108),Z3568⟩,⟨⟨Z915,Z5636,Z915,Z915⟩,⟨(R u108 Z1855 108),Z6798,(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R u84 Z2701 84),Z3805⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4599,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1182,(R Z5799 u120 120),Z1182,Z1182⟩,⟨(R Z2055 u8 8),Z7135,(R Z2055 u8 8),(R Z2055 u8 8)⟩,(R u57 Z3029 57)⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u15 15),Z5275,(R (R (R Z514 u3 3) u12 12) u15 15),(R (R (R Z514 u3 3) u12 12) u15 15)⟩,⟨(R u84 (R u76 Z1434 76) 84),Z6026,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,Z2310,Z3390⟩,⟨⟨(R u71 Z745 71),Z5433,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1724,Z6530,Z1724,Z1724⟩,(R u121 Z2548 121),Z3635⟩,⟨⟨(R u84 Z1001 84),Z5670,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1908,Z6869,Z1908,Z1908⟩,Z2764,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4227,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1021 84),Z5700,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1953,Z6918,Z1953,Z1953⟩,(R Z2850 u23 23)⟩,⟨⟨(R u71 Z324 71),(R (R Z4727 u120 120) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5840 u120 120),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u121 Z2117 121),Z7413,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u126 Z3206 126)⟩,⟨⟨(R u108 (R u76 Z587 76) 108),(R Z5324 u120 120),(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨(R u126 Z1539 126),Z6190,(R u126 Z1539 126),(R u126 Z1539 126)⟩,(R u126 Z2390 126),Z3471⟩,⟨⟨(R u76 Z803 76),Z5486,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u99 Z1799 99),Z6702,(R u99 Z1799 99),(R u99 Z1799 99)⟩,Z2620,Z3708⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4443,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5748,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1976,Z6965,Z1976,Z1976⟩,(R u64 Z2898 64)⟩,⟨⟨(R u71 Z370 71),(R Z5011 u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1353,(R Z5859 u127 127),Z1353,Z1353⟩,⟨(R u108 (R u99 Z2220 99) 108),Z7588,(R u108 (R u99 Z2220 99) 108),(R u108 (R u99 Z2220 99) 108)⟩,(R u64 (R u62 Z3278 62) 64)⟩,⟨⟨Z652,(R Z5370 u120 120),Z652,Z652⟩,⟨Z1585,Z6362,Z1585,Z1585⟩,Z2440,Z3531⟩,⟨⟨Z882,Z5587,Z882,Z882⟩,⟨(R (R Z1843 u35 35) u44 44),Z6746,(R (R Z1843 u35 35) u44 44),(R (R Z1843 u35 35) u44 44)⟩,Z2671,Z3757⟩⟩,⟨⟨⟨(R (R (R (R Z166 u3 3) u8 8) u12 12) u20 20),(R Z4543 u120 120),(R (R (R (R Z166 u3 3) u8 8) u12 12) u20 20),(R (R (R (R Z166 u3 3) u8 8) u12 12) u20 20)⟩,⟨Z1127,(R Z5780 u120 120),Z1127,Z1127⟩,⟨(R u99 (R u71 Z2022 71) 99),Z7055,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,(R u121 Z2961 121)⟩,⟨⟨Z440,(R Z5054 u120 120),Z440,Z440⟩,⟨(R (R Z1415 u12 12) u20 20),Z5970,(R (R Z1415 u12 12) u20 20),(R (R Z1415 u12 12) u20 20)⟩,⟨(R u108 Z2279 108),Z7756,(R u108 Z2279 108),(R u108 Z2279 108)⟩,Z3357⟩,⟨⟨Z695,(R Z5405 u120 120),Z695,Z695⟩,⟨(R u1 Z1668 1),Z6454,(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R u108 Z2498 108),Z3582⟩,⟨⟨(R (R Z943 u3 3) u23 23),Z5645,(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨(R u108 Z1861 108),Z6815,(R u108 Z1861 108),(R u108 Z1861 108)⟩,(R u84 Z2708 84),Z3818⟩⟩,⟨⟨⟨(R Z269 u8 8),(R Z4647 u127 127),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R (R (R Z1207 u8 8) u20 20) u23 23),Z5805,(R (R (R Z1207 u8 8) u20 20) u23 23),(R (R (R Z1207 u8 8) u20 20) u23 23)⟩,⟨Z2061,Z7194,Z2061,Z2061⟩,(R u57 Z3033 57)⟩,⟨⟨(R (R Z519 u3 3) u15 15),Z5296,(R (R Z519 u3 3) u15 15),(R (R Z519 u3 3) u15 15)⟩,⟨(R u84 Z1438 84),Z6054,(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R (R Z2320 u46 46) u61 61),Z3424⟩,⟨⟨(R u71 Z751 71),Z5438,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1735,Z6558,Z1735,Z1735⟩,Z2563,Z3661⟩,⟨⟨(R u84 Z1005 84),(R Z5677 u120 120),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1919,Z6883,Z1919,Z1919⟩,(R Z2770 u125 125),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4251 u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1046 u23 23),(R Z5707 u127 127),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z1959,Z6923,Z1959,Z1959⟩,(R (R Z2872 u120 120) u127 127)⟩,⟨⟨(R u71 Z331 71),Z4928,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5846 u127 127),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u121 Z2128 121),Z7448,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩,⟨⟨(R u108 (R u76 Z592 76) 108),Z5342,(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,⟨(R u126 Z1545 126),Z6226,(R u126 Z1545 126),(R u126 Z1545 126)⟩,Z2396,Z3500⟩,⟨⟨(R u1 Z817 1),(R Z5493 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u99 (R Z1813 u67 67) 99),Z6714,(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,(R u99 Z2647 99),Z3715⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4475,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1103,Z5754,Z1103,Z1103⟩,⟨(R u7 Z1987 7),Z6995,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u1 Z392 1),(R Z5026 u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1379,(R Z5863 u120 120),Z1379,Z1379⟩,⟨(R u99 Z2226 99),Z7594,(R u99 Z2226 99),(R u99 Z2226 99)⟩,Z3318⟩,⟨⟨Z663,Z5383,Z663,Z663⟩,⟨Z1612,Z6390,Z1612,Z1612⟩,(R Z2451 u127 127),Z3546⟩,⟨⟨Z899,Z5602,Z899,Z899⟩,⟨(R u99 Z1847 99),Z6764,(R u99 Z1847 99),(R u99 Z1847 99)⟩,Z2678,Z3778⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),Z4563,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨(R u71 Z1163 71),(R Z5785 u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2038,Z7068,Z2038,Z2038⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u76 Z467 76),Z5206,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u84 Z1425 84),Z5986,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u108 (R u76 Z2283 76) 108),Z7768,(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,Z3375⟩,⟨⟨Z702,Z5410,Z702,Z702⟩,⟨(R u65 Z1694 65),Z6486,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u57 Z2512 57),Z3606⟩,⟨⟨(R u84 Z950 84),(R Z5652 u127 127),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1871,Z6840,Z1871,Z1871⟩,Z2735,Z3829⟩⟩,⟨⟨⟨Z293,Z4667,Z293,Z293⟩,⟨(R u84 Z1225 84),Z5812,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2074,Z7267,Z2074,Z2074⟩,(R u121 Z3048 121)⟩,⟨⟨(R u76 Z526 76),(R Z5304 u120 120),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u93 Z1485 93),Z6090,(R u93 Z1485 93),(R u93 Z1485 93)⟩,Z2336,Z3430⟩,⟨⟨(R (R (R Z783 u8 8) u12 12) u15 15),Z5443,(R (R (R Z783 u8 8) u12 12) u15 15),(R (R (R Z783 u8 8) u12 12) u15 15)⟩,⟨Z1746,Z6594,Z1746,Z1746⟩,(R Z2584 u58 58),Z3670⟩,⟨⟨(R u84 Z1009 84),(R Z5686 u127 127),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1923,Z6887,Z1923,Z1923⟩,(R u126 Z2807 126),Z4072⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4111 u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1014 84),Z5691,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1937,Z6892,Z1937,Z1937⟩,Z2826⟩,⟨⟨Z298,(R Z4699 u120 120),Z298,Z298⟩,⟨(R u121 Z1265 121),(R Z5822 u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2081 u120 120),Z7298,(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3071⟩,⟨⟨(R u108 (R u76 Z579 76) 108),Z5315,(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨(R (R u93 Z1497 93) u125 125),Z6126,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,(R Z2347 u125 125),Z3449⟩,⟨⟨(R u76 Z795 76),(R Z5463 u127 127),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1759,Z6626,Z1759,Z1759⟩,Z2602,Z3679⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4291,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u93 Z1067 93),(R Z5724 u127 127),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z1966,Z6936,Z1966,Z1966⟩,Z2884⟩,⟨⟨(R u71 Z363 71),(R Z4963 u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1337,(R Z5852 u127 127),Z1337,Z1337⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z7506,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,(R u64 (R u62 Z3265 62) 64)⟩,⟨⟨(R (R Z625 u15 15) u29 29),(R Z5349 u120 120),(R (R Z625 u15 15) u29 29),(R (R Z625 u15 15) u29 29)⟩,⟨(R (R Z1576 u15 15) u29 29),Z6310,(R (R Z1576 u15 15) u29 29),(R (R Z1576 u15 15) u29 29)⟩,Z2412,Z3517⟩,⟨⟨(R u65 Z847 65),Z5501,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1818,Z6721,Z1818,Z1818⟩,(R u99 Z2658 99),Z3735⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4507,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1118,Z5772,Z1118,Z1118⟩,⟨(R u99 (R u71 Z2010 71) 99),Z7011,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,(R u121 Z2949 121)⟩,⟨⟨(R u65 Z422 65),(R Z5041 u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1390,(R Z5869 u120 120),Z1390,Z1390⟩,⟨(R u108 Z2269 108),Z7650,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3328⟩,⟨⟨Z683,Z5395,Z683,Z683⟩,⟨(R Z1654 u128 128),Z6414,(R Z1654 u128 128),(R Z1654 u128 128)⟩,Z2463,Z3563⟩,⟨⟨(R u84 Z905 84),Z5623,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u108 (R u99 Z1852 99) 108),Z6788,(R u108 (R u99 Z1852 99) 108),(R u108 (R u99 Z1852 99) 108)⟩,Z2694,Z3799⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4584,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1172 71),Z5796,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2052 u8 8),Z7097,(R Z2052 u8 8),(R Z2052 u8 8)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u76 Z482 76),(R Z5221 u127 127),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u84 Z1431 84),Z6010,(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R u108 (R u76 Z2288 76) 108),Z3385⟩,⟨⟨(R u71 Z739 71),(R Z5417 u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1703 65),Z6514,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u121 Z2542 121),Z3620⟩,⟨⟨(R u84 Z998 84),Z5661,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1899,Z6857,Z1899,Z1899⟩,Z2755,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4211,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z1018 84),Z5696,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6898,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,Z2836⟩,⟨⟨(R u71 Z320 71),(R Z4719 u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R Z5836 u120 120) u127 127),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u57 Z2089 57),Z7322,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R Z3119 u128 128)⟩,⟨⟨(R u76 Z583 76),Z5319,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u126 (R u93 Z1533 93) 126),Z6174,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,(R u126 Z2384 126),Z3458⟩,⟨⟨Z799,Z5474,Z799,Z799⟩,⟨Z1763,Z6670,Z1763,Z1763⟩,Z2611,Z3694⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4311 u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1079,(R Z5737 u127 127),Z1079,Z1079⟩,⟨Z1973,Z6944,Z1973,Z1973⟩,Z2888⟩,⟨⟨(R u71 Z367 71),Z4989,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1346,(R Z5856 u127 127),Z1346,Z1346⟩,⟨(R (R Z2210 u35 35) u44 44),Z7556,(R (R Z2210 u35 35) u44 44),(R (R Z2210 u35 35) u44 44)⟩,(R u64 (R u62 Z3275 62) 64)⟩,⟨⟨(R u93 Z635 93),Z5357,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u93 Z1581 93),Z6350,(R u93 Z1581 93),(R u93 Z1581 93)⟩,Z2429,Z3524⟩,⟨⟨(R u65 Z854 65),(R Z5506 u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1837,Z6728,Z1837,Z1837⟩,Z2667,Z3741⟩⟩,⟨⟨⟨(R (R (R (R Z162 u3 3) u8 8) u12 12) u20 20),Z4531,(R (R (R (R Z162 u3 3) u8 8) u12 12) u20 20),(R (R (R (R Z162 u3 3) u8 8) u12 12) u20 20)⟩,⟨Z1124,Z5777,Z1124,Z1124⟩,⟨(R u71 Z2018 71),Z7028,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u65 Z430 65),(R Z5046 u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1398,Z5954,Z1398,Z1398⟩,⟨(R u108 (R u76 Z2275 76) 108),Z7745,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,Z3352⟩,⟨⟨Z689,Z5401,Z689,Z689⟩,⟨(R Z1658 u128 128),Z6442,(R Z1658 u128 128),(R Z1658 u128 128)⟩,(R u108 Z2487 108),Z3569⟩,⟨⟨(R (R (R Z938 u3 3) u20 20) u23 23),(R Z5637 u127 127),(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,⟨Z1857,Z6801,Z1857,Z1857⟩,(R u84 Z2702 84),Z3806⟩⟩,⟨⟨⟨Z247,Z4615,Z247,Z247⟩,⟨Z1197,Z5800,Z1197,Z1197⟩,⟨(R Z2056 u8 8),Z7147,(R Z2056 u8 8),(R Z2056 u8 8)⟩,(R u57 Z3030 57)⟩,⟨⟨(R (R (R Z515 u3 3) u12 12) u15 15),Z5290,(R (R (R Z515 u3 3) u12 12) u15 15),(R (R (R Z515 u3 3) u12 12) u15 15)⟩,⟨(R u84 Z1435 84),Z6030,(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R (R Z2316 u46 46) u61 61),Z3413⟩,⟨⟨(R u71 Z746 71),Z5434,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1726,Z6538,Z1726,Z1726⟩,(R u121 Z2550 121),Z3653⟩,⟨⟨(R u84 Z1002 84),(R Z5671 u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1909,Z6871,Z1909,Z1909⟩,(R Z2766 u125 125),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4239,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1022 84),(R Z5702 u120 120),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1954,Z6919,Z1954,Z1954⟩,(R Z2851 u23 23)⟩,⟨⟨(R u71 Z325 71),(R (R Z4728 u120 120) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1288,(R Z5842 u127 127),Z1288,Z1288⟩,⟨(R u121 Z2121 121),Z7415,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u108 (R u76 Z588 76) 108),Z5325,(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨(R u126 Z1541 126),Z6198,(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u126 Z2391 126),Z3472⟩,⟨⟨Z804,Z5488,Z804,Z804⟩,⟨(R u99 Z1803 99),Z6706,(R u99 Z1803 99),(R u99 Z1803 99)⟩,(R u99 Z2642 99),Z3710⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4455,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5750 u120 120),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1977,Z6976,Z1977,Z1977⟩,(R Z2901 u54 54)⟩,⟨⟨Z386,(R Z5018 u120 120),Z386,Z386⟩,⟨Z1358,(R Z5860 u120 120),Z1358,Z1358⟩,⟨(R u108 Z2222 108),Z7589,(R u108 Z2222 108),(R u108 Z2222 108)⟩,(R u64 (R u62 Z3279 62) 64)⟩,⟨⟨Z653,Z5371,Z653,Z653⟩,⟨(R Z1604 u127 127),Z6366,(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R Z2448 u127 127),Z3533⟩,⟨⟨(R u84 Z891 84),(R Z5595 u120 120),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1844 u44 44),Z6749,(R Z1844 u44 44),(R Z1844 u44 44)⟩,Z2672,Z3763⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z4547,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z1128,(R Z5782 u127 127),Z1128,Z1128⟩,⟨(R u71 Z2023 71),Z7058,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z2962 121)⟩,⟨⟨Z459,(R (R Z5055 u120 120) u127 127),Z459,Z459⟩,⟨(R (R Z1419 u12 12) u20 20),Z5974,(R (R Z1419 u12 12) u20 20),(R (R Z1419 u12 12) u20 20)⟩,⟨(R u108 Z2280 108),Z7757,(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3359⟩,⟨⟨Z699,Z5406,Z699,Z699⟩,⟨(R u1 Z1669 1),Z6462,(R u1 Z1669 1),(R u1 Z1669 1)⟩,(R Z2504 u128 128),Z3583⟩,⟨⟨(R u84 Z944 84),Z5648,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u108 Z1862 108),Z6823,(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R u84 Z2712 84),Z3823⟩⟩,⟨⟨⟨(R Z270 u8 8),Z4651,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R (R Z1208 u8 8) u20 20),(R Z5806 u127 127),(R (R Z1208 u8 8) u20 20),(R (R Z1208 u8 8) u20 20)⟩,⟨Z2067,Z7217,Z2067,Z2067⟩,(R u57 Z3034 57)⟩,⟨⟨(R u76 Z522 76),(R Z5297 u127 127),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u76 Z1439 76),Z6058,(R u76 Z1439 76),(R u76 Z1439 76)⟩,(R Z2321 u61 61),Z3425⟩,⟨⟨Z758,(R Z5440 u120 120),Z758,Z758⟩,⟨Z1741,Z6562,Z1741,Z1741⟩,Z2576,Z3663⟩,⟨⟨(R u84 Z1006 84),Z5678,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1920,Z6884,Z1920,Z1920⟩,(R Z2771 u125 125),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4267,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1049 u23 23) u29 29),Z5712,(R (R Z1049 u23 23) u29 29),(R (R Z1049 u23 23) u29 29)⟩,⟨Z1960,Z6924,Z1960,Z1960⟩,(R (R Z2873 u120 120) u127 127)⟩,⟨⟨(R u71 Z332 71),Z4932,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5847 u120 120),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2136,Z7452,Z2136,Z2136⟩,(R u64 Z3220 64)⟩,⟨⟨(R u76 Z593 76),Z5343,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u126 Z1546 126),Z6234,(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2401,Z3501⟩,⟨⟨(R u1 Z823 1),Z5494,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u99 (R Z1814 u67 67) 99),Z6715,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,(R u99 Z2649 99),Z3716⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4487,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1105,Z5759,Z1105,Z1105⟩,⟨(R u7 Z1992 7),Z6996,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u1 Z398 1),Z5027,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1381,Z5864,Z1381,Z1381⟩,⟨(R u99 Z2230 99),Z7595,(R u99 Z2230 99),(R u99 Z2230 99)⟩,Z3319⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5384,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1614,Z6394,Z1614,Z1614⟩,(R Z2452 u127 127),Z3547⟩,⟨⟨(R u84 Z901 84),Z5606,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u99 Z1848 99),Z6773,(R u99 Z1848 99),(R u99 Z1848 99)⟩,Z2680,Z3780⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4572,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1165 71),(R Z5786 u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2041,Z7069,Z2041,Z2041⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u76 Z469 76),Z5215,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u76 Z1426 76),Z5990,(R u76 Z1426 76),(R u76 Z1426 76)⟩,(R u108 (R u76 Z2284 76) 108),Z3376⟩,⟨⟨Z703,(R Z5412 u120 120),Z703,Z703⟩,⟨(R u65 Z1695 65),Z6490,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u57 Z2518 57),Z3609⟩,⟨⟨(R u84 Z952 84),Z5655,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1879,Z6843,Z1879,Z1879⟩,(R (R Z2740 u54 54) u61 61),Z3830⟩⟩,⟨⟨⟨Z294,(R Z4671 u127 127),Z294,Z294⟩,⟨(R Z1232 u120 120),(R Z5814 u120 120),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R Z2077 u120 120),Z7269,(R Z2077 u120 120),(R Z2077 u120 120)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u76 Z529 76),Z5305,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u93 Z1487 93),Z6094,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R Z2342 u125 125),Z3441⟩,⟨⟨(R (R Z784 u8 8) u12 12),Z5444,(R (R Z784 u8 8) u12 12),(R (R Z784 u8 8) u12 12)⟩,⟨Z1750,Z6606,Z1750,Z1750⟩,(R (R Z2585 u54 54) u58 58),Z3671⟩,⟨⟨(R u84 Z1010 84),Z5687,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1924,Z6888,Z1924,Z1924⟩,(R u126 Z2815 126),Z4087⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4116,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z1015 84),(R Z5692 u127 127),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6893,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z2827⟩,⟨⟨(R u7 Z310 7),(R Z4707 u127 127),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u121 (R u93 Z1268 93) 121),Z5826,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R Z2082 u120 120),Z7299,(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R u64 Z3089 64)⟩,⟨⟨(R u76 Z580 76),Z5316,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R (R u93 Z1498 93) u125 125),Z6134,(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,(R u126 Z2377 126),Z3454⟩,⟨⟨(R u76 Z796 76),Z5464,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1760,Z6654,Z1760,Z1760⟩,Z2607,Z3689⟩⟩,⟨⟨⟨Z35,Z4296,Z35,Z35⟩,⟨Z1072,Z5730,Z1072,Z1072⟩,⟨Z1969,Z6937,Z1969,Z1969⟩,Z2885⟩,⟨⟨(R u71 Z364 71),Z4964,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1340,Z5853,Z1340,Z1340⟩,⟨(R u108 Z2177 108),Z7509,(R u108 Z2177 108),(R u108 Z2177 108)⟩,(R u64 (R u62 Z3266 62) 64)⟩,⟨⟨Z629,Z5350,Z629,Z629⟩,⟨(R (R (R Z1577 u15 15) u23 23) u29 29),Z6318,(R (R (R Z1577 u15 15) u23 23) u29 29),(R (R (R Z1577 u15 15) u23 23) u29 29)⟩,Z2413,Z3519⟩,⟨⟨(R u65 Z849 65),(R Z5502 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1830,Z6723,Z1830,Z1830⟩,(R u99 Z2659 99),Z3737⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4515,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1119,(R Z5773 u127 127),Z1119,Z1119⟩,⟨(R u71 Z2012 71),Z7014,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u121 Z2951 121)⟩,⟨⟨(R u65 Z424 65),Z5042,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1391,(R (R Z5870 u120 120) u127 127),Z1391,Z1391⟩,⟨(R u108 (R u76 Z2272 76) 108),Z7676,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,Z3335⟩,⟨⟨Z684,Z5398,Z684,Z684⟩,⟨(R Z1655 u128 128),Z6418,(R Z1655 u128 128),(R Z1655 u128 128)⟩,(R u64 Z2464 64),Z3564⟩,⟨⟨(R u84 Z906 84),Z5630,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u108 (R u99 Z1853 99) 108),Z6791,(R u108 (R u99 Z1853 99) 108),(R u108 (R u99 Z1853 99) 108)⟩,(R u84 Z2696 84),Z3800⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4587 u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1174 71),Z5797,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2053 u8 8),Z7129,(R Z2053 u8 8),(R Z2053 u8 8)⟩,(R u57 Z3020 57)⟩,⟨⟨Z491,Z5242,Z491,Z491⟩,⟨(R u76 Z1432 76),Z6018,(R u76 Z1432 76),(R u76 Z1432 76)⟩,(R u108 Z2289 108),Z3386⟩,⟨⟨(R u71 Z740 71),Z5431,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1712,Z6522,Z1712,Z1712⟩,(R u121 Z2544 121),Z3632⟩,⟨⟨(R u84 Z999 84),(R Z5662 u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1903,Z6858,Z1903,Z1903⟩,Z2757,Z3854⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z4212,(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨(R u84 Z1019 84),(R Z5697 u127 127),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1951,Z6899,Z1951,Z1951⟩,Z2837⟩,⟨⟨(R u71 Z321 71),(R Z4723 u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1277 121),(R Z5837 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2095 57),Z7337,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u126 Z3204 126)⟩,⟨⟨(R u76 Z584 76),Z5320,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z6178,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,(R u126 Z2386 126),Z3469⟩,⟨⟨Z800,(R Z5478 u120 120),Z800,Z800⟩,⟨Z1764,Z6682,Z1764,Z1764⟩,Z2612,Z3696⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4343,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1082,Z5738,Z1082,Z1082⟩,⟨Z1974,Z6951,Z1974,Z1974⟩,(R u64 Z2895 64)⟩,⟨⟨(R u71 Z368 71),Z5000,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1347,(R Z5857 u120 120),Z1347,Z1347⟩,⟨(R (R Z2213 u35 35) u44 44),Z7568,(R (R Z2213 u35 35) u44 44),(R (R Z2213 u35 35) u44 44)⟩,(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨(R u93 Z641 93),Z5358,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u93 Z1582 93),Z6354,(R u93 Z1582 93),(R u93 Z1582 93)⟩,Z2432,Z3527⟩,⟨⟨Z859,(R (R Z5507 u120 120) u127 127),Z859,Z859⟩,⟨(R (R Z1839 u35 35) u44 44),Z6729,(R (R Z1839 u35 35) u44 44),(R (R Z1839 u35 35) u44 44)⟩,Z2668,Z3754⟩⟩,⟨⟨⟨(R (R (R Z163 u3 3) u8 8) u12 12),Z4532,(R (R (R Z163 u3 3) u8 8) u12 12),(R (R (R Z163 u3 3) u8 8) u12 12)⟩,⟨Z1125,(R Z5778 u127 127),Z1125,Z1125⟩,⟨(R u71 Z2019 71),Z7029,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u65 Z431 65),(R Z5048 u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1401,Z5958,Z1401,Z1401⟩,⟨(R u108 (R u76 Z2277 76) 108),Z7746,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,Z3353⟩,⟨⟨Z692,(R Z5402 u127 127),Z692,Z692⟩,⟨Z1659,Z6446,Z1659,Z1659⟩,Z2489,Z3570⟩,⟨⟨(R (R (R Z940 u3 3) u20 20) u23 23),(R Z5640 u120 120),(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,⟨(R u108 Z1858 108),Z6808,(R u108 Z1858 108),(R u108 Z1858 108)⟩,Z2706,Z3808⟩⟩,⟨⟨⟨Z267,Z4623,Z267,Z267⟩,⟨(R (R (R Z1203 u8 8) u20 20) u23 23),(R Z5801 u127 127),(R (R (R Z1203 u8 8) u20 20) u23 23),(R (R (R Z1203 u8 8) u20 20) u23 23)⟩,⟨Z2057,Z7158,Z2057,Z2057⟩,(R u57 Z3031 57)⟩,⟨⟨(R (R Z517 u3 3) u12 12),Z5293,(R (R Z517 u3 3) u12 12),(R (R Z517 u3 3) u12 12)⟩,⟨(R u76 Z1436 76),Z6046,(R u76 Z1436 76),(R u76 Z1436 76)⟩,(R (R Z2318 u46 46) u61 61),Z3415⟩,⟨⟨(R u71 Z748 71),Z5435,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1729,Z6546,Z1729,Z1729⟩,(R u121 Z2551 121),Z3656⟩,⟨⟨(R u84 Z1003 84),Z5672,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1911,Z6872,Z1911,Z1911⟩,(R Z2767 u125 125),Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4243 u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1023,(R Z5705 u120 120),Z1023,Z1023⟩,⟨Z1956,Z6920,Z1956,Z1956⟩,Z2863⟩,⟨⟨(R u71 Z326 71),(R Z4731 u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1302,Z5843,Z1302,Z1302⟩,⟨(R u121 Z2125 121),Z7417,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u126 Z3208 126)⟩,⟨⟨(R u108 (R u76 Z590 76) 108),(R Z5326 u127 127),(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨(R u126 Z1542 126),Z6202,(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R u126 Z2393 126),Z3473⟩,⟨⟨Z811,(R Z5491 u120 120),Z811,Z811⟩,⟨(R u99 Z1805 99),Z6710,(R u99 Z1805 99),(R u99 Z1805 99)⟩,(R u99 Z2645 99),Z3712⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4467 u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5751 u120 120) u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1981 7),Z6979,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z2939 57)⟩,⟨⟨Z387,Z5022,Z387,Z387⟩,⟨Z1372,(R (R Z5861 u120 120) u127 127),Z1372,Z1372⟩,⟨(R u108 (R u99 Z2223 99) 108),Z7591,(R u108 (R u99 Z2223 99) 108),(R u108 (R u99 Z2223 99) 108)⟩,(R u64 (R u62 Z3280 62) 64)⟩,⟨⟨Z654,(R Z5379 u120 120),Z654,Z654⟩,⟨Z1606,Z6370,Z1606,Z1606⟩,Z2449,Z3534⟩,⟨⟨(R u84 Z892 84),Z5596,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u99 Z1845 99),Z6759,(R u99 Z1845 99),(R u99 Z1845 99)⟩,Z2674,Z3775⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4551 u127 127),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u71 Z1158 71),(R Z5783 u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2030,Z7059,Z2030,Z2030⟩,(R u121 Z2963 121)⟩,⟨⟨Z460,(R Z5056 u127 127),Z460,Z460⟩,⟨(R (R Z1420 u12 12) u20 20),Z5978,(R (R Z1420 u12 12) u20 20),(R (R Z1420 u12 12) u20 20)⟩,⟨(R u108 (R u76 Z2281 76) 108),Z7761,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,Z3372⟩,⟨⟨Z700,(R Z5407 u127 127),Z700,Z700⟩,⟨(R u99 (R u65 Z1689 65) 99),Z6474,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,Z2507,Z3585⟩,⟨⟨(R u84 Z947 84),(R Z5650 u120 120),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1863,Z6824,Z1863,Z1863⟩,(R Z2713 u120 120),Z3824⟩⟩,⟨⟨⟨Z288,Z4659,Z288,Z288⟩,⟨(R u84 Z1213 84),(R Z5808 u120 120),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2069,Z7252,Z2069,Z2069⟩,(R u121 Z3046 121)⟩,⟨⟨(R u76 Z523 76),(R Z5300 u120 120),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u93 Z1475 93),Z6070,(R u93 Z1475 93),(R u93 Z1475 93)⟩,Z2332,Z3427⟩,⟨⟨(R (R (R Z779 u8 8) u12 12) u15 15),Z5441,(R (R (R Z779 u8 8) u12 12) u15 15),(R (R (R Z779 u8 8) u12 12) u15 15)⟩,⟨Z1743,Z6566,Z1743,Z1743⟩,(R (R Z2581 u54 54) u58 58),Z3665⟩,⟨⟨(R u84 Z1007 84),(R Z5679 u127 127),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1921,Z6885,Z1921,Z1921⟩,(R u126 Z2803 126),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4272,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1058 93),(R Z5714 u120 120),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z1962,Z6926,Z1962,Z1962⟩,(R Z2874 u120 120)⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4947,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5849 u127 127),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z7463,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,(R u64 Z3221 64)⟩,⟨⟨Z599,Z5344,Z599,Z599⟩,⟨Z1553,Z6250,Z1553,Z1553⟩,Z2402,Z3503⟩,⟨⟨(R u65 Z840 65),(R Z5496 u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u99 (R Z1815 u67 67) 99),Z6716,(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,(R u99 Z2651 99),Z3719⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4491,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1108,Z5766,Z1108,Z1108⟩,⟨(R u7 Z1993 7),Z6998,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u65 Z415 65),Z5037,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1384,(R Z5866 u120 120),Z1384,Z1384⟩,⟨(R u99 Z2232 99),Z7596,(R u99 Z2232 99),(R u99 Z2232 99)⟩,Z3320⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5387 u120 120),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1623,Z6398,Z1623,Z1623⟩,(R Z2453 u127 127),Z3548⟩,⟨⟨(R u84 Z902 84),(R Z5614 u120 120),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u108 (R u99 Z1849 99) 108),Z6780,(R u108 (R u99 Z1849 99) 108),(R u108 (R u99 Z1849 99) 108)⟩,Z2683,Z3782⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4575,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1167 71),(R (R Z5787 u120 120) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2042,Z7072,Z2042,Z2042⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u76 Z477 76),Z5216,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1427,Z5994,Z1427,Z1427⟩,(R u108 Z2285 108),Z3380⟩,⟨⟨Z704,Z5413,Z704,Z704⟩,⟨(R u99 (R u65 Z1698 65) 99),Z6494,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,(R u121 Z2535 121),Z3610⟩,⟨⟨Z961,Z5657,Z961,Z961⟩,⟨Z1893,Z6845,Z1893,Z1893⟩,(R (R Z2743 u54 54) u61 61),Z3833⟩⟩,⟨⟨⟨Z295,(R Z4683 u120 120),Z295,Z295⟩,⟨Z1235,(R (R Z5815 u120 120) u127 127),Z1235,Z1235⟩,⟨Z2078,Z7293,Z2078,Z2078⟩,(R u121 Z3059 121)⟩,⟨⟨(R Z545 u67 67),(R Z5310 u120 120),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R u93 Z1490 93),Z6098,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R Z2344 u125 125),Z3443⟩,⟨⟨(R u76 Z785 76),Z5452,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1754,Z6610,Z1754,Z1754⟩,(R (R Z2586 u54 54) u58 58),Z3674⟩,⟨⟨(R u84 Z1011 84),Z5688,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1925,Z6889,Z1925,Z1925⟩,(R u126 Z2816 126),Z4095⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4119 u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z1016 84),Z5693,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6895,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z2828⟩,⟨⟨(R (R (R (R u7 (R Z317 u3 3) 7) u8 8) u15 15) u23 23),(R Z4711 u120 120),(R (R (R (R u7 (R Z317 u3 3) 7) u8 8) u15 15) u23 23),(R (R (R (R u7 (R Z317 u3 3) 7) u8 8) u15 15) u23 23)⟩,⟨(R u121 Z1270 121),Z5833,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2083,Z7308,Z2083,Z2083⟩,(R (R Z3095 u44 44) u58 58)⟩,⟨⟨(R u108 (R u76 Z581 76) 108),Z5317,(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨(R (R u93 Z1499 93) u125 125),Z6138,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R u126 Z2380 126),Z3455⟩,⟨⟨(R u76 Z797 76),(R Z5470 u120 120),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1761,Z6662,Z1761,Z1761⟩,Z2608,Z3691⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4303 u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1076,(R Z5735 u120 120),Z1076,Z1076⟩,⟨Z1971,Z6938,Z1971,Z1971⟩,(R u64 Z2886 64)⟩,⟨⟨(R u71 Z365 71),Z4979,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1341,(R Z5854 u120 120),Z1341,Z1341⟩,⟨Z2187,Z7533,Z2187,Z2187⟩,(R u64 (R u62 Z3267 62) 64)⟩,⟨⟨(R u93 Z631 93),(R Z5351 u127 127),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R (R Z1578 u15 15) u23 23),Z6330,(R (R Z1578 u15 15) u23 23),(R (R Z1578 u15 15) u23 23)⟩,(R Z2423 u15 15),Z3521⟩,⟨⟨(R u65 Z851 65),(R Z5503 u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1831,Z6725,Z1831,Z1831⟩,Z2661,Z3738⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4519,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1121,Z5774,Z1121,Z1121⟩,⟨(R u71 Z2013 71),Z7024,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u121 Z2952 121)⟩,⟨⟨(R u65 Z427 65),(R Z5044 u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1394,(R Z5871 u127 127),Z1394,Z1394⟩,⟨(R u108 Z2273 108),Z7742,(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3337⟩,⟨⟨Z685,Z5399,Z685,Z685⟩,⟨(R Z1656 u128 128),Z6430,(R Z1656 u128 128),(R Z1656 u128 128)⟩,(R u64 Z2474 64),Z3566⟩,⟨⟨Z908,(R Z5635 u120 120),Z908,Z908⟩,⟨(R u99 Z1854 99),Z6796,(R u99 Z1854 99),(R u99 Z1854 99)⟩,Z2700,Z3801⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4595,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1175 71),Z5798,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2054 u8 8),Z7132,(R Z2054 u8 8),(R Z2054 u8 8)⟩,(R u57 Z3022 57)⟩,⟨⟨Z493,Z5245,Z493,Z493⟩,⟨Z1433,Z6022,Z1433,Z1433⟩,Z2295,Z3388⟩,⟨⟨(R u71 Z742 71),Z5432,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1723,Z6526,Z1723,Z1723⟩,(R u121 Z2547 121),Z3633⟩,⟨⟨(R u84 Z1000 84),(R Z5669 u120 120),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1905,Z6860,Z1905,Z1905⟩,Z2761,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4215,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1020 84),(R Z5699 u120 120),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1952,Z6900,Z1952,Z1952⟩,(R Z2848 u23 23)⟩,⟨⟨(R u71 Z322 71),(R Z4724 u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5839,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u121 Z2115 121),Z7406,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u126 Z3205 126)⟩,⟨⟨(R u108 (R u76 Z585 76) 108),Z5322,(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨(R u126 (R u93 Z1536 93) 126),Z6182,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,(R u126 Z2388 126),Z3470⟩,⟨⟨(R u76 Z801 76),Z5479,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u99 Z1797 99),Z6686,(R u99 Z1797 99),(R u99 Z1797 99)⟩,Z2613,Z3707⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4427,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1088,Z5741,Z1088,Z1088⟩,⟨Z1975,Z6961,Z1975,Z1975⟩,Z2897⟩,⟨⟨(R u71 Z369 71),Z5010,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1349,Z5858,Z1349,Z1349⟩,⟨(R u108 (R u99 Z2217 99) 108),Z7578,(R u108 (R u99 Z2217 99) 108),(R u108 (R u99 Z2217 99) 108)⟩,(R u64 (R u62 Z3277 62) 64)⟩,⟨⟨Z647,Z5361,Z647,Z647⟩,⟨Z1584,Z6358,Z1584,Z1584⟩,Z2438,Z3530⟩,⟨⟨Z864,(R Z5508 u127 127),Z864,Z864⟩,⟨(R (R Z1840 u35 35) u44 44),Z6743,(R (R Z1840 u35 35) u44 44),(R (R Z1840 u35 35) u44 44)⟩,Z2669,Z3756⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u8 8) u20 20),Z4539,(R (R (R Z164 u3 3) u8 8) u20 20),(R (R (R Z164 u3 3) u8 8) u20 20)⟩,⟨Z1126,Z5779,Z1126,Z1126⟩,⟨(R u99 (R u71 Z2021 71) 99),Z7054,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,(R u121 Z2957 121)⟩,⟨⟨Z436,(R Z5050 u127 127),Z436,Z436⟩,⟨Z1407,Z5962,Z1407,Z1407⟩,⟨(R u108 (R u76 Z2278 76) 108),Z7754,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,Z3355⟩,⟨⟨Z693,Z5403,Z693,Z693⟩,⟨(R u1 Z1666 1),Z6450,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u108 Z2491 108),Z3581⟩,⟨⟨(R (R (R Z942 u3 3) u20 20) u23 23),Z5641,(R (R (R Z942 u3 3) u20 20) u23 23),(R (R (R Z942 u3 3) u20 20) u23 23)⟩,⟨(R u108 Z1859 108),Z6813,(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u84 Z2707 84),Z3809⟩⟩,⟨⟨⟨(R Z268 u8 8),(R Z4639 u120 120),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R (R (R Z1205 u8 8) u20 20) u23 23),(R Z5804 u120 120),(R (R (R Z1205 u8 8) u20 20) u23 23),(R (R (R Z1205 u8 8) u20 20) u23 23)⟩,⟨Z2058,Z7165,Z2058,Z2058⟩,(R u57 Z3032 57)⟩,⟨⟨(R (R (R Z518 u3 3) u12 12) u15 15),(R Z5295 u120 120),(R (R (R Z518 u3 3) u12 12) u15 15),(R (R (R Z518 u3 3) u12 12) u15 15)⟩,⟨(R u84 (R u76 Z1437 76) 84),Z6050,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,(R (R Z2319 u46 46) u61 61),Z3422⟩,⟨⟨(R u71 Z749 71),Z5436,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1734,Z6550,Z1734,Z1734⟩,Z2560,Z3658⟩,⟨⟨(R u84 Z1004 84),Z5673,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1914,Z6877,Z1914,Z1914⟩,(R Z2769 u125 125),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4247,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1044 u23 23) u29 29),(R (R Z5706 u120 120) u127 127),(R (R Z1044 u23 23) u29 29),(R (R Z1044 u23 23) u29 29)⟩,⟨Z1957,Z6922,Z1957,Z1957⟩,Z2864⟩,⟨⟨(R u71 Z330 71),(R Z4732 u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5844 u120 120),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u121 Z2126 121),Z7445,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u126 Z3209 126)⟩,⟨⟨(R u108 (R u76 Z591 76) 108),Z5341,(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨(R u126 Z1544 126),Z6214,(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R u126 Z2394 126),Z3498⟩,⟨⟨(R u1 Z814 1),Z5492,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u99 Z1808 99),Z6713,(R u99 Z1808 99),(R u99 Z1808 99)⟩,Z2646,Z3713⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4471,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5752 u127 127),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1986 7),Z6993,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u1 Z389 1),Z5023,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1375,(R Z5862 u127 127),Z1375,Z1375⟩,⟨(R u108 (R u99 Z2224 99) 108),Z7592,(R u108 (R u99 Z2224 99) 108),(R u108 (R u99 Z2224 99) 108)⟩,Z3317⟩,⟨⟨Z657,Z5380,Z657,Z657⟩,⟨Z1611,Z6382,Z1611,Z1611⟩,(R Z2450 u127 127),Z3545⟩,⟨⟨(R u84 Z894 84),Z5598,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u108 (R u99 Z1846 99) 108),Z6761,(R u108 (R u99 Z1846 99) 108),(R u108 (R u99 Z1846 99) 108)⟩,Z2677,Z3776⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4555,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u71 Z1161 71),Z5784,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2035,Z7060,Z2035,Z2035⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R Z462 u12 12),Z5202,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1421,Z5982,Z1421,Z1421⟩,⟨(R u108 Z2282 108),Z7767,(R u108 Z2282 108),(R u108 Z2282 108)⟩,Z3373⟩,⟨⟨Z701,(R Z5409 u120 120),Z701,Z701⟩,⟨(R u65 Z1692 65),Z6482,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u57 Z2509 57),Z3586⟩,⟨⟨(R u84 Z948 84),(R (R Z5651 u120 120) u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u108 Z1864 108),Z6827,(R u108 Z1864 108),(R u108 Z1864 108)⟩,Z2719,Z3825⟩⟩,⟨⟨⟨Z291,(R Z4663 u120 120),Z291,Z291⟩,⟨(R u84 Z1219 84),(R Z5811 u120 120),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2071,Z7266,Z2071,Z2071⟩,(R u121 Z3047 121)⟩,⟨⟨(R u76 Z525 76),Z5301,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u93 Z1484 93),Z6082,(R u93 Z1484 93),(R u93 Z1484 93)⟩,Z2334,Z3428⟩,⟨⟨(R (R (R Z780 u8 8) u12 12) u15 15),(R Z5442 u127 127),(R (R (R Z780 u8 8) u12 12) u15 15),(R (R (R Z780 u8 8) u12 12) u15 15)⟩,⟨Z1744,Z6570,Z1744,Z1744⟩,(R (R Z2582 u54 54) u58 58),Z3668⟩,⟨⟨(R u84 Z1008 84),Z5680,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1922,Z6886,Z1922,Z1922⟩,(R u126 Z2806 126),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4275,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1060 93),Z5715,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z1963,Z6932,Z1963,Z1963⟩,(R (R Z2875 u120 120) u127 127)⟩,⟨⟨(R u71 Z361 71),Z4954,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1322,(R Z5850 u120 120),Z1322,Z1322⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z7488,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3231⟩,⟨⟨(R (R Z620 u15 15) u29 29),Z5345,(R (R Z620 u15 15) u29 29),(R (R Z620 u15 15) u29 29)⟩,⟨Z1560,Z6294,Z1560,Z1560⟩,Z2404,Z3505⟩,⟨⟨(R u65 Z843 65),Z5497,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u99 (R Z1816 u67 67) 99),Z6717,(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,(R u99 Z2655 99),Z3722⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4499,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1112,Z5770,Z1112,Z1112⟩,⟨(R u7 Z1997 7),Z7000,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u65 Z418 65),(R Z5039 u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1387,(R (R Z5867 u120 120) u127 127),Z1387,Z1387⟩,⟨(R u99 Z2233 99),Z7637,(R u99 Z2233 99),(R u99 Z2233 99)⟩,Z3322⟩,⟨⟨Z679,Z5388,Z679,Z679⟩,⟨Z1637,Z6406,Z1637,Z1637⟩,Z2454,Z3550⟩,⟨⟨(R u84 Z903 84),Z5615,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u99 Z1850 99),Z6783,(R u99 Z1850 99),(R u99 Z1850 99)⟩,(R Z2689 u20 20),Z3783⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4579 u120 120),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1169 71),(R Z5788 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2044,Z7073,Z2044,Z2044⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u76 Z478 76),(R Z5219 u120 120),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u84 (R u76 Z1428 76) 84),Z5998,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,(R u108 (R u76 Z2286 76) 108),Z3382⟩,⟨⟨(R u71 Z733 71),(R Z5415 u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u99 (R u65 Z1700 65) 99),Z6498,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,(R u121 Z2538 121),Z3611⟩,⟨⟨(R Z969 u67 67),Z5658,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1894,Z6846,Z1894,Z1894⟩,(R (R Z2744 u54 54) u61 61),Z3837⟩⟩,⟨⟨⟨Z296,Z4687,Z296,Z296⟩,⟨(R u57 Z1239 57),(R Z5816 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2079 u120 120),Z7294,(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u76 Z573 76),(R (R Z5311 u120 120) u127 127),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R (R u93 Z1495 93) u125 125),Z6102,(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,(R Z2345 u125 125),Z3445⟩,⟨⟨Z788,(R Z5461 u120 120),Z788,Z788⟩,⟨Z1755,Z6618,Z1755,Z1755⟩,Z2589,Z3675⟩,⟨⟨(R u84 Z1012 84),Z5689,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1928,Z6890,Z1928,Z1928⟩,(R u126 Z2818 126),Z4099⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25227 ok25227)
