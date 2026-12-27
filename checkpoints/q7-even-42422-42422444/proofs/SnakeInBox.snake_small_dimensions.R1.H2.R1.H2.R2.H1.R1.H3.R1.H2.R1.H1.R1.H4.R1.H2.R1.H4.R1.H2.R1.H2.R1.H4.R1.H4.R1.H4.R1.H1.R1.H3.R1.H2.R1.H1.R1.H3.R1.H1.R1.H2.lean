import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s19206 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 954865384040333370) (lf 57349) (lf 57349)) (node (lf 3691421747) (lf 6789095450437302304780) (lf 3691421747) (lf 3691421747)) (lf 15101305049) (lf 3383707)) (node (node (lf 112161729912964) (lf 1130500272620437512) (lf 112161729912964) (lf 112161729912964)) (node (lf 1414164371814629402) (lf 6789149499130388987926) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 69826438324327) (lf 12214845494)) (node (node (lf 120957017759898) (lf 1130507970812559392) (lf 120957017759898) (lf 120957017759898)) (lf 12027736542807803314182) (lf 3227907) (lf 15704391786)) (node (node (lf 31339370061863) (lf 765686706262409224) (lf 31339370061863) (lf 31339370061863)) (lf 1531272257522515988) (lf 3408183) (lf 1008923970718318632))) (node (node (node (lf 106663500726404) (lf 954873079682203720) (lf 106663500726404) (lf 106663500726404)) (node (lf 1387139475112869924) (lf 7969786150348663422988) (lf 1387139475112869924) (lf 1387139475112869924)) (lf 1876069) (lf 10469900316)) (node (node (lf 1204243) (lf 1130496974353940492) (lf 1204243) (lf 1204243)) (node (lf 105565935583414) (lf 6789149506826970382372) (lf 105565935583414) (lf 105565935583414)) (lf 1859795) (lf 12885819456)) (node (node (lf 15033704604) (lf 1130500274633703462) (lf 15033704604) (lf 15033704604)) (lf 13490495625) (lf 3162383) (lf 8412490002516081475612)) (node (node (lf 129205167038635) (lf 738665110645800968) (lf 129205167038635) (lf 129205167038635)) (lf 14564384919) (lf 3227975) (lf 810742499382820908))) (node (node (node (lf 13221601413) (lf 8412724221582542372950) (lf 13221601413) (lf 13221601413)) (node (lf 105015777091751) (lf 747687700647411732) (lf 105015777091751) (lf 105015777091751)) (lf 61029808136231) (lf 98967589650476)) (node (node (lf 10256632915856606773254) (lf 16844931092) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 106115221553312) (lf 792724798580326438) (lf 106115221553312) (lf 106115221553312)) (lf 16712130791) (lf 126457528238156)) (node (node (lf 55528894275619) (lf 1130504673351368752) (lf 55528894275619) (lf 55528894275619)) (lf 121509793800333) (lf 3244315) (lf 8043735265026314502172)) (node (node (lf 130303739125925) (lf 792708306174345224) (lf 130303739125925) (lf 130303739125925)) (lf 136904298930391) (lf 3473749) (lf 837768495193604148))) (node (node (node (lf 13422895236) (lf 9150639029324633423974) (lf 13422895236) (lf 13422895236)) (node (lf 35737953558569) (lf 91264834125844) (lf 35737953558569) (lf 35737953558569)) (lf 1925227) (lf 125356405981236)) (node (node (lf 85232590957989897410068490) (lf 1130493676758532122) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 125907840311491) (lf 6789194546121779052586) (lf 125907840311491) (lf 125907840311491)) (lf 2056413) (lf 136353804124246)) (node (node (lf 1026919682161262724) (lf 138001460871230) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 5839167571) (lf 3522857) (lf 1053936877918584872)) (node (node (lf 4228243499) (lf 693631310173995020) (lf 4228243499) (lf 4228243499)) (lf 14832853205) (lf 3408231) (lf 954863184077553718)))) (node (node (node (node (lf 155659) (lf 981886981804605498) (lf 155659) (lf 155659)) (node (lf 12282405043) (lf 7969687071156861091852) (lf 12282405043) (lf 12282405043)) (lf 123709823844512) (lf 10469310492)) (node (node (lf 385055) (lf 137997836664840) (lf 385055) (lf 385055)) (node (lf 1126004372998078618) (lf 6789122479731647971354) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 62129856716849) (lf 119859250413626)) (node (node (lf 2214846491) (lf 137999447605280) (lf 2214846491) (lf 2214846491)) (lf 48933166964805) (lf 3350935) (lf 1032304)) (node (node (lf 26940786647049) (lf 882780298318872584) (lf 26940786647049) (lf 26940786647049)) (lf 121510599237829) (lf 3359035) (lf 119855223881768))) (node (node (node (lf 2483101701) (lf 8412679180088710447180) (lf 2483101701) (lf 2483101701)) (node (lf 1387139475112755220) (lf 828746997589819412) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 1603336999258325028) (lf 12080021544)) (node (node (lf 5570207763) (lf 137998105100300) (lf 5570207763) (lf 5570207763)) (node (lf 12819316918) (lf 7969759141945038684196) (lf 12819316918) (lf 12819316918)) (lf 2040053) (lf 116561655005256)) (node (node (lf 2617548835) (lf 137999849930790) (lf 2617548835) (lf 2617548835)) (lf 58829979623499) (lf 3293455) (lf 810733702350274588)) (node (node (lf 1053944578930204834) (lf 6494001586253917896712) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 48934106603593) (lf 3408201) (lf 8633941012189639344172))) (node (node (node (lf 188423) (lf 1035947769519194202) (lf 188423) (lf 188423)) (node (lf 105015642841239) (lf 855774093314916372) (lf 105015642841239) (lf 105015642841239)) (lf 15504007335) (lf 125355869110316)) (node (node (lf 84023517546408279781031942) (lf 1130491477466808342) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 5033746499) (lf 7010591501604692099110) (lf 5033746499) (lf 5033746499)) (lf 16577781943) (lf 119860995244116)) (node (node (lf 55528894341157) (lf 138000521052208) (lf 55528894341157) (lf 55528894341157)) (lf 129756131000460) (lf 3211553) (lf 8634058096983858167836)) (node (node (lf 130304007577741) (lf 828737102924939272) (lf 130304007577741) (lf 130304007577741)) (lf 136903762026697) (lf 3178841) (lf 8412724202890844700724))) (node (node (node (lf 221195) (lf 1117021358502314090) (lf 221195) (lf 221195)) (node (lf 66524279119913) (lf 101159767834644) (lf 66524279119913) (lf 66524279119913)) (lf 137454725906602) (lf 136351522422836)) (node (node (lf 119859250954395) (lf 1130504671874973722) (lf 119859250954395) (lf 119859250954395)) (node (lf 125908377247941) (lf 972874282441506864) (lf 125908377247941) (lf 125908377247941)) (lf 1040505) (lf 136354072559706)) (node (node (lf 88858040197222780681601030) (lf 16845226054) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 14430150867) (lf 3260715) (lf 1008905279020367912)) (node (node (lf 7449600047) (lf 765688905285664780) (lf 7449600047) (lf 7449600047)) (lf 15101305037) (lf 3285391) (lf 1026920778115612726)))) (node (node (node (node (lf 548899) (lf 1053944574903140410) (lf 548899) (lf 548899)) (node (lf 12550856883) (lf 7231844329804901122060) (lf 12550856883) (lf 12550856883)) (lf 15504023779) (lf 105563585773596)) (node (node (lf 3288473613) (lf 137997836992520) (lf 3288473613) (lf 3288473613)) (node (lf 69823350956091) (lf 7969714100451206758426) (lf 69823350956091) (lf 69823350956091)) (lf 2007267) (lf 12483280954)) (node (node (lf 4228112411) (lf 1130504672546062372) (lf 4228112411) (lf 4228112411)) (lf 48933166964745) (lf 3227913) (lf 918820090991149084)) (node (node (lf 10920724715757726105608) (lf 6124994647185017716744) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 1098999269653364932) (lf 3277119) (lf 126451354222632))) (node (node (node (lf 4630618117) (lf 1008922872280514644) (lf 4630618117) (lf 4630618117)) (node (lf 134152566751396) (lf 972862187813158932) (lf 134152566751396) (lf 134152566751396)) (lf 130307497681061) (lf 14362001448)) (node (node (lf 14161207443) (lf 137998775795732) (lf 14161207443) (lf 14161207443)) (node (lf 35737953509409) (lf 828752496758816804) (lf 35737953509409) (lf 35737953509409)) (lf 8523817079) (lf 128656283091016)) (node (node (lf 11208532131) (lf 1130500274902138922) (lf 11208532131) (lf 11208532131)) (lf 12175328519691929477130) (lf 3277077) (lf 7527109337371195686940)) (node (node (lf 26941055131661) (lf 747672309900558344) (lf 26941055131661) (lf 26941055131661)) (lf 66526963769429) (lf 3457357) (lf 1053936878321745964))) (node (node (node (lf 9740061023700435124228) (lf 1026943867859796064) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 7010591510958326464662) (lf 972867685371379732) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 15504023753) (lf 11543756844)) (node (node (lf 14362787991) (lf 1130500273559961622) (lf 14362787991) (lf 14362787991)) (node (lf 1613893) (lf 828753596270444582) (lf 1613893) (lf 1613893)) (lf 16712130777) (lf 128657088397396)) (node (node (lf 125906229436579) (lf 138001057890360) (lf 125906229436579) (lf 125906229436579)) (lf 53331750395977) (lf 3178789) (lf 8634112140179386712092)) (node (node (lf 1062946280693907596) (lf 828737105609293832) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 1117015867454570696) (lf 3318163) (lf 1053941277307781172))) (node (node (node (lf 80999653353768227677749252) (lf 1130480481410842632) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 136901614297269) (lf 107757508788244) (lf 136901614297269) (lf 136901614297269)) (lf 15906676941) (lf 117659958689846)) (node (node (lf 18143888236565) (lf 137999044657178) (lf 18143888236565) (lf 18143888236565)) (node (lf 8412670172896167502018) (lf 101160439038008) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 991345) (lf 136354475212896)) (node (node (lf 127005875298467) (lf 138003205701720) (lf 127005875298467) (lf 127005875298467)) (lf 14698602707) (lf 3244337) (lf 100064014286888)) (node (node (lf 91880723694654925561987088) (lf 882782497342128140) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 14832738461) (lf 3391859) (lf 100064014762038)))) (node (node (node (node (lf 1597573) (lf 1053947873438023744) (lf 1597573) (lf 1597573)) (node (lf 12550824083) (lf 6493992581253686394892) (lf 12550824083) (lf 12550824083)) (lf 15772475619) (lf 123155772080156)) (node (node (lf 5435957257) (lf 1130488178260787212) (lf 5435957257) (lf 5435957257)) (node (lf 96111964126363120197550110) (lf 7969732118148251156512) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 2023603) (lf 123158187999296)) (node (node (lf 87046201075363972919820304) (lf 137999715745828) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 48933703852041) (lf 3178765) (lf 85770363011100)) (node (node (lf 90067113590792198824411146) (lf 6272631650169745866760) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 12618104419557713788950) (lf 3227973) (lf 8456634408))) (node (node (node (lf 9463472261) (lf 116556689178708) (lf 9463472261) (lf 9463472261)) (node (lf 93696104730989123407855654) (lf 882793492458504212) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 9003074083391570215076) (lf 15704342568)) (node (node (lf 46732801187861) (lf 137999849668628) (lf 46732801187861) (lf 46732801187861)) (node (lf 106115288670369) (lf 972867685371740196) (lf 106115288670369) (lf 106115288670369)) (lf 8523800631) (lf 116561923440716)) (node (node (lf 12013854883) (lf 138000118366250) (lf 12013854883) (lf 12013854883)) (lf 44535388921869) (lf 3277079) (lf 864776898818342940)) (node (node (lf 97318390292645) (lf 6494019600652427411464) (lf 97318390292645) (lf 97318390292645)) (lf 12691900407449987498056) (lf 3342673) (lf 94566456623148))) (node (node (node (lf 9740205152083120300038) (lf 1117015861346893920) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 9076653869361651826838) (lf 828753594659684372) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 16644882660) (lf 116560312827956)) (node (node (lf 50031738724379) (lf 137998776221718) (lf 50031738724379) (lf 50031738724379)) (node (lf 55531042086981) (lf 7969876236634862157862) (lf 55531042086981) (lf 55531042086981)) (lf 2056427) (lf 119861129461846)) (node (node (lf 125906229436549) (lf 1130511271360757822) (lf 125906229436549) (lf 125906229436549)) (lf 12396644407632368042000) (lf 3260711) (lf 819749693805658152)) (node (node (lf 3288719399) (lf 74772159971336) (lf 3288719399) (lf 3288719399)) (lf 190221619183642) (lf 3457381) (lf 8486340043499488362550))) (node (node (node (lf 112711552835717) (lf 1130491476527284232) (lf 112711552835717) (lf 112711552835717)) (node (lf 136351858475188) (lf 118753162035220) (lf 136351858475188) (lf 136351858475188)) (lf 62129856929895) (lf 126456051843126)) (node (node (lf 1279038238836817932) (lf 1130494776672829472) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 8412670172895966150788) (lf 972885277557784644) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 3162371) (lf 15301738596)) (node (node (lf 15436529831) (lf 693629111150739464) (lf 15436529831) (lf 15436529831)) (lf 1744981) (lf 3473717) (lf 102263037575208)) (node (node (lf 12886352044) (lf 972854491231715340) (lf 12886352044) (lf 12886352044)) (lf 1794263) (lf 3449251) (lf 900822188511789114))))) (node (node (node (node (node (lf 155653) (lf 8486484160886587736122) (lf 155653) (lf 155653)) (node (lf 3959857203) (lf 7231817308207136849932) (lf 3959857203) (lf 3959857203)) (lf 15101304993) (lf 327691)) (node (node (lf 112161730035853) (lf 1130504670667014152) (lf 112161730035853) (lf 112161730035853)) (node (lf 105015911276699) (lf 972859988790345750) (lf 105015911276699) (lf 105015911276699)) (lf 61030076833839) (lf 112162668904506)) (node (node (lf 990879889489084556) (lf 137999447277600) (lf 990879889489084556) (lf 990879889489084556)) (lf 12027736550504384708614) (lf 3252619) (lf 136355146301546)) (node (node (lf 26940786663433) (lf 792708304429285384) (lf 26940786663433) (lf 26940786663433)) (lf 1531270608053633044) (lf 3424567) (lf 117656200593448))) (node (node (node (lf 1089541) (lf 963880278936961096) (lf 1089541) (lf 1089541)) (node (lf 1387139475112869908) (lf 738672804676943892) (lf 1387139475112869908) (lf 1387139475112869908)) (lf 195719848542276) (lf 136349911810076)) (node (node (lf 1543675923) (lf 1130500272888872972) (lf 1543675923) (lf 1543675923)) (node (lf 105565935583414) (lf 747687702794911780) (lf 105565935583414) (lf 105565935583414)) (lf 1859763) (lf 136352327729216)) (node (node (lf 123158188531868) (lf 1103483074916057126) (lf 123158188531868) (lf 123158188531868)) (lf 14564270217) (lf 3211535) (lf 6715425576528734748700)) (node (node (lf 102266125508770) (lf 738665111048454152) (lf 102266125508770) (lf 102266125508770)) (lf 14430134423) (lf 3260743) (lf 8412535047308448284716))) (node (node (node (lf 13221798021) (lf 1026938370301657174) (lf 13221798021) (lf 13221798021)) (node (lf 105015777091735) (lf 765702099425329172) (lf 105015777091735) (lf 105015777091735)) (lf 13208400242012121219142) (lf 105564659515436)) (node (node (lf 10256777031044682629126) (lf 16844980244) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1597507) (lf 792724798848761894) (lf 1597507) (lf 1597507)) (lf 16712130775) (lf 13691125836)) (node (node (lf 29140078370853) (lf 1130507971886301232) (lf 29140078370853) (lf 29140078370853)) (lf 130305886822541) (lf 3277083) (lf 8486457122796149047324)) (node (node (lf 130303739125901) (lf 7969786148149640167432) (lf 130303739125901) (lf 130303739125901)) (lf 136903762043081) (lf 3490133) (lf 8633941016587685855284))) (node (node (node (lf 1638537) (lf 1117019159479058534) (lf 1638537) (lf 1638537)) (node (lf 66524279136297) (lf 972868784883023892) (lf 66524279136297) (lf 66524279136297)) (lf 61030076604459) (lf 126455917625396)) (node (node (lf 120409073885339) (lf 1130494776270176282) (lf 120409073885339) (lf 120409073885339)) (node (lf 125908377182403) (lf 7969786166841337839658) (lf 125908377182403) (lf 125908377182403)) (lf 1941725) (lf 14362329174)) (node (node (lf 1026919682631049348) (lf 138001863196740) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 6107603027) (lf 3162411) (lf 94565516541992)) (node (node (lf 7449468971) (lf 720652908340871180) (lf 7449468971) (lf 7449468971)) (lf 14832853197) (lf 3424615) (lf 963870384271835190)))) (node (node (node (node (lf 548875) (lf 8634112156672061128762) (lf 548875) (lf 548875)) (node (lf 12550840499) (lf 6051252709085342334988) (lf 12550840499) (lf 12550840499)) (lf 6913040483) (lf 94568469331996)) (node (node (lf 9961448981879765155846) (lf 137997836697608) (lf 9961448981879765155846) (lf 9961448981879765155846)) (node (lf 1126004372998013082) (lf 7231844337501482516506) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 811091) (lf 126456320278586)) (node (node (lf 2214846487) (lf 1130494776941264932) (lf 2214846487) (lf 2214846487)) (lf 40136939708425) (lf 3547567) (lf 16644030584)) (node (node (lf 31338833158153) (lf 74771488473096) (lf 31338833158153) (lf 31338833158153)) (lf 9003002018649834406084) (lf 3391803) (lf 1026943867054456872))) (node (node (node (lf 4630585349) (lf 8412724216084984234060) (lf 4630585349) (lf 4630585349)) (node (lf 101716973740197) (lf 882790193923571732) (lf 101716973740197) (lf 101716973740197)) (lf 195719848296484) (lf 12885426216)) (node (node (lf 1812127763) (lf 137998105133068) (lf 1812127763) (lf 1812127763)) (node (lf 1581121) (lf 6789194542823244169252) (lf 1581121) (lf 1581121)) (lf 2007269) (lf 117661166649416)) (node (node (lf 2885984291) (lf 137999849963558) (lf 2885984291) (lf 2885984291)) (lf 58829979607107) (lf 3326223) (lf 8412535038512355262492)) (node (node (lf 128655344099490) (lf 6789149491433807593480) (lf 128655344099490) (lf 128655344099490)) (lf 66526426882133) (lf 3162443) (lf 8412679162496524402732))) (node (node (node (lf 319495) (lf 1053962167089184858) (lf 319495) (lf 319495)) (node (lf 100617327796375) (lf 882795691481792532) (lf 100617327796375) (lf 100617327796375)) (lf 16577781927) (lf 126455380754476)) (node (node (lf 12215050386) (lf 1130493676490096662) (lf 12215050386) (lf 12215050386)) (node (lf 14161584323) (lf 7231952430489609371686) (lf 14161584323) (lf 14161584323)) (lf 16577650871) (lf 123159530176596)) (node (node (lf 88255274378863047984037892) (lf 138000521101360) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 129757137707148) (lf 3244321) (lf 8412724189696705167388)) (node (node (lf 130303739076749) (lf 828737103193374728) (lf 130303739076749) (lf 130303739076749)) (lf 136904298930377) (lf 3277145) (lf 1026919679543509044))) (node (node (node (lf 352267) (lf 128651317084266) (lf 352267) (lf 352267)) (node (lf 66524816023593) (lf 101160438923284) (lf 66524816023593) (lf 66524816023593)) (lf 15906726117) (lf 12080627764)) (node (node (lf 981886983818403986) (lf 1130507970409906202) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 117111747289221) (lf 882806686732550200) (lf 117111747289221) (lf 117111747289221)) (lf 1040497) (lf 14630764634)) (node (node (lf 88859811084653856798556166) (lf 16844980298) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 14698586323) (lf 3457325) (lf 98963563118632)) (node (node (lf 1450033) (lf 792710503452540940) (lf 1450033) (lf 1450033)) (lf 15101304989) (lf 3309935) (lf 1026920779055136822)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1053944575842664506) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12282388643) (lf 720652910891106316) (lf 12282388643) (lf 12282388643)) (lf 15772459235) (lf 109961632350236)) (node (node (lf 5435957261) (lf 134699569807372) (lf 5435957261) (lf 5435957261)) (node (lf 34638576148527) (lf 7969732114849716273178) (lf 34638576148527) (lf 34638576148527)) (lf 2056439) (lf 109964048269376)) (node (node (lf 4228112407) (lf 1130507971080994852) (lf 4228112407) (lf 4228112407)) (lf 48933703852101) (lf 3260681) (lf 1008892084880736284)) (node (node (lf 10920724719606218129416) (lf 6493929528659879837704) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 1098999269854716100) (lf 3309887) (lf 126452293746728))) (node (node (node (lf 2483200005) (lf 1008922873220038740) (lf 2483200005) (lf 2483200005)) (node (lf 134152768102564) (lf 738678302235164692) (lf 134152768102564) (lf 134152768102564)) (lf 15906676933) (lf 15033172008)) (node (node (lf 12013756563) (lf 137999044263956) (lf 12013756563) (lf 12013756563)) (node (lf 106115691389105) (lf 882795692287361060) (lf 106115691389105) (lf 106115691389105)) (lf 8121147479) (lf 13422690376)) (node (node (lf 11476967587) (lf 1130504672948715562) (lf 11476967587) (lf 11476967587)) (lf 12175328519691862294538) (lf 3162391) (lf 8043618171436002656284)) (node (node (lf 24741897609229) (lf 747672310303211528) (lf 24741897609229) (lf 24741897609229)) (lf 66526426865737) (lf 3178833) (lf 9150638997438796218412))) (node (node (node (lf 9740205138888510980100) (lf 1026943868799320160) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 9076653869361651925158) (lf 90167335747604) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 16711999689) (lf 100067638165556)) (node (node (lf 1269787) (lf 1130504671606538262) (lf 1269787) (lf 1269787)) (node (lf 46734412161093) (lf 7969822193439333613606) (lf 46734412161093) (lf 46734412161093)) (lf 16712130745) (lf 14227996756)) (node (node (lf 99517413499013) (lf 138001057923128) (lf 99517413499013) (lf 99517413499013)) (lf 62127843418185) (lf 3195173) (lf 1053928082228723740)) (node (node (lf 1062944631225090188) (lf 882780298453483528) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 1117015867454554312) (lf 3514795) (lf 7527109351664846848054))) (node (node (node (lf 81000833945388945089052676) (lf 137997836255240) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 136902151184567) (lf 972885277557686292) (lf 136902151184567) (lf 136902151184567)) (lf 15906676909) (lf 119858981978166)) (node (node (lf 18143888236557) (lf 137999044706330) (lf 18143888236557) (lf 18143888236557)) (node (lf 7822338331541218279556) (lf 972878680488017976) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 991329) (lf 15033417824)) (node (node (lf 12215181474) (lf 630578715964833800) (lf 12215181474) (lf 12215181474)) (lf 14430134467) (lf 3309873) (lf 981886979388424232)) (node (node (lf 91882494582086001678942224) (lf 76970511728652) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 15101288663) (lf 3506547) (lf 8633941019886220738618)))) (node (node (node (node (lf 1335443) (lf 9150639008433912496192) (lf 1335443) (lf 1335443)) (node (lf 6863008549520194945170) (lf 7969732107153134878732) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 15504007363) (lf 125354795368476)) (node (node (lf 3288604689) (lf 1130491476795719692) (lf 3288604689) (lf 3288604689)) (node (lf 96114251527134608856825886) (lf 6789149504627947126816) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 2056419) (lf 125357211287616)) (node (node (lf 10625756967207516225552) (lf 137999715794980) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 12101460473106039095364) (lf 3195149) (lf 6641602571436743295004)) (node (node (lf 90068884478223274941366282) (lf 6493992579054663139336) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 14564384979) (lf 3342661) (lf 6715425585324827770924))) (node (node (node (lf 11074084997) (lf 1117009264277127252) (lf 11074084997) (lf 11074084997)) (node (lf 93696104703966975552176150) (lf 87965628104724) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 1892455) (lf 917544)) (node (node (lf 10182836931262867980292) (lf 138000118136852) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 106115624272048) (lf 6494019617145101828134) (lf 106115624272048) (lf 106115624272048)) (lf 7986798679) (lf 117661435084876)) (node (node (lf 15235080355) (lf 138000118399018) (lf 15235080355) (lf 15235080355)) (lf 42336231399437) (lf 3293463) (lf 8486421093999130017820)) (node (node (lf 97318390292621) (lf 6789167505832317108232) (lf 97318390292621) (lf 97318390292621)) (lf 123709622509781) (lf 3375445) (lf 1116987274044571692))) (node (node (node (lf 1122436) (lf 1053967664647323748) (lf 1122436) (lf 1122436)) (node (lf 9076653868811560468630) (lf 855775192826560532) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15436906696) (lf 117659824472116)) (node (node (lf 50031738740763) (lf 137998776270870) (lf 50031738740763) (lf 50031738740763)) (node (lf 97926090784102505085681668) (lf 91264834388006) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 2056411) (lf 125358687682646)) (node (node (lf 810742502000967812) (lf 138001460543550) (lf 810742502000967812) (lf 810742502000967812)) (lf 12396716465226405969936) (lf 3309863) (lf 954857684640038952)) (node (node (lf 4228259887) (lf 972852292208869384) (lf 4228259887) (lf 4228259887)) (lf 14698569883) (lf 3506533) (lf 8633913996089433210934))) (node (node (node (lf 112711552966797) (lf 1130493675550572552) (lf 112711552966797) (lf 112711552966797)) (node (lf 1531963) (lf 6125057705276382412822) (lf 1531963) (lf 1531963)) (lf 69826572574827) (lf 128655075131446)) (node (node (lf 88521223397517) (lf 1130496975696117792) (lf 88521223397517) (lf 88521223397517)) (node (lf 8412670172896167501956) (lf 118753162035270) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 3187075) (lf 15301853284)) (node (node (lf 26940786663461) (lf 720650709317615624) (lf 26940786663461) (lf 26940786663461)) (lf 46734814781461) (lf 3506485) (lf 900825483422728232)) (node (node (lf 1450156) (lf 76973196083212) (lf 1450156) (lf 1450156)) (lf 15034171606) (lf 3187075) (lf 8486421110491804434490))))) (node (node (node (node (node (lf 286725) (lf 8634058113476532584506) (lf 286725) (lf 286725)) (node (lf 3557187619) (lf 693631313126834188) (lf 3557187619) (lf 3557187619)) (lf 15101272225) (lf 102262098051079)) (node (node (lf 253969) (lf 1130507969201946632) (lf 253969) (lf 253969)) (node (lf 105015911211163) (lf 6051252716781923729434) (lf 105015911211163) (lf 105015911211163)) (lf 13503584176538450182190) (lf 116560715481146)) (node (node (lf 120956816408716) (lf 137999447310368) (lf 120956816408716) (lf 120956816408716)) (lf 1646665) (lf 3260675) (lf 15704506474)) (node (node (lf 31338833174537) (lf 828737101985120264) (lf 31338833174537) (lf 31338833174537)) (lf 1531272257522401300) (lf 3522871) (lf 1053962166686400552))) (node (node (node (lf 872488965) (lf 963880279876485192) (lf 872488965) (lf 872488965)) (node (lf 11363446580124630417428) (lf 738675003700232212) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 195719848542244) (lf 10470015004)) (node (node (lf 1812111379) (lf 1130504670935449612) (lf 1812111379) (lf 1812111379)) (node (lf 12886466746) (lf 7969741127546529169444) (lf 12886466746) (lf 12886466746)) (lf 1728691) (lf 12885934144)) (node (node (lf 15033958561) (lf 1130504672680280102) (lf 15033958561) (lf 15033958561)) (lf 118760746287240) (lf 3244303) (lf 8412526031313100505116)) (node (node (lf 128654404575394) (lf 7969732104954111623176) (lf 128654404575394) (lf 128654404575394)) (lf 1108004270019068054) (lf 3293511) (lf 7084387488397454164012))) (node (node (node (lf 882795696314450053) (lf 8634112174264247173210) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 101717107859607) (lf 792723697592205332) (lf 101717107859607) (lf 101717107859607)) (lf 13208400242012121219110) (lf 109962706092076)) (node (node (lf 10256777044238822162438) (lf 16845226004) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4765294659) (lf 7969786164642314584102) (lf 4765294659) (lf 4765294659)) (lf 16712130743) (lf 136353133035596)) (node (node (lf 55528357437477) (lf 1130511270421233712) (lf 55528357437477) (lf 55528357437477)) (lf 129757137707204) (lf 3490077) (lf 8043744272225569259548)) (node (node (lf 97318390243469) (lf 792708308590264328) (lf 97318390243469) (lf 97318390243469)) (lf 123709622493385) (lf 3539285) (lf 900818889976905780))) (node (node (node (lf 13422895236) (lf 126452293828710) (lf 13422895236) (lf 13422895236)) (node (lf 35737953542185) (lf 828759092217905172) (lf 35737953542185) (lf 35737953542185)) (lf 137454793089250) (lf 128654940913716)) (node (node (lf 102265051635858) (lf 1130496975293464602) (lf 102265051635858) (lf 102265051635858)) (node (lf 117111747322053) (lf 828759093425930288) (lf 117111747322053) (lf 117111747322053)) (lf 137455329968348) (lf 126458467762266)) (node (node (lf 1368103) (lf 16844931142) (lf 1368103) (lf 1368103)) (lf 6107619411) (lf 3195179) (lf 94566456066088)) (node (node (lf 4228243495) (lf 738667307118788620) (lf 4228243495) (lf 4228243495)) (lf 14832853149) (lf 3457383) (lf 8412724203990356328502)))) (node (node (node (node (lf 286739) (lf 1035930176393625658) (lf 286739) (lf 286739)) (node (lf 12148170915) (lf 6125039685380314759180) (lf 12148170915) (lf 12148170915)) (lf 7181475939) (lf 98966515908636)) (node (node (lf 1140957193) (lf 137997836746760) (lf 1140957193) (lf 1140957193)) (node (lf 1126002723126591642) (lf 720660607472500762) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 1666396739890462770) (lf 128655343566906)) (node (node (lf 4228128799) (lf 1130496975964553252) (lf 4228128799) (lf 4228128799)) (lf 48933703852103) (lf 3178761) (lf 774704900767809564)) (node (node (lf 31339370061833) (lf 74772159561736) (lf 31339370061833) (lf 31339370061833)) (lf 1098999269854716114) (lf 3440955) (lf 125352782102568))) (node (node (node (lf 1409392645) (lf 963886876006727764) (lf 1409392645) (lf 1409392645)) (node (lf 1098979476296319140) (lf 84667093172244) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 15369789637) (lf 13422362664)) (node (node (lf 10403111059) (lf 137998105182220) (lf 10403111059) (lf 10403111059)) (node (lf 35738356162593) (lf 792723699068698660) (lf 35738356162593) (lf 35738356162593)) (lf 2007253) (lf 123158724870216)) (node (node (lf 3422855203) (lf 137999850012710) (lf 3422855203) (lf 3422855203)) (lf 12175256454401242972170) (lf 3195157) (lf 8486322014807327686684)) (node (node (lf 1417261) (lf 7231871349203642138632) (lf 1417261) (lf 1417261)) (lf 66526426882121) (lf 3195211) (lf 8412724198492798189612))) (node (node (node (lf 581639) (lf 1053962168028708954) (lf 581639) (lf 581639)) (node (lf 105015642742935) (lf 90164651393044) (lf 105015642742935) (lf 105015642742935)) (lf 135255434215590) (lf 128654404042796)) (node (node (lf 14362534034) (lf 1130494776001740822) (lf 14362534034) (lf 14362534034)) (node (lf 15235326147) (lf 828753595599355942) (lf 15235326147) (lf 15235326147)) (lf 2039929) (lf 125358553464916)) (node (node (lf 99517413499043) (lf 138000521347120) (lf 99517413499043) (lf 99517413499043)) (lf 1062970472097415308) (lf 3277089) (lf 8486529180390187106332)) (node (node (lf 792728653582860428) (lf 828737103596027912) (lf 792728653582860428) (lf 792728653582860428)) (lf 1008925627905638600) (lf 3342681) (lf 1053941276368257076))) (node (node (node (lf 614411) (lf 1117021358905032810) (lf 614411) (lf 614411)) (node (lf 11511056563710617616424) (lf 107756837699604) (lf 11511056563710617616424) (lf 11511056563710617616424)) (lf 15906726093) (lf 109963377180726)) (node (node (lf 119859250946194) (lf 1130511268944838682) (lf 119859250946194) (lf 119859250946194)) (node (lf 125907840311429) (lf 882806687403638840) (lf 125907840311429) (lf 125907840311429)) (lf 1040481) (lf 128657893703776)) (node (node (lf 88859811120685952419553286) (lf 16845226058) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 14295916739) (lf 3178801) (lf 98964502642728)) (node (node (lf 62125695672361) (lf 828739301008375820) (lf 62125695672361) (lf 62125695672361)) (lf 14832804045) (lf 3482023) (lf 1035927977370370102)))) (node (node (node (node (lf 1204357) (lf 102263038017594) (lf 1204357) (lf 1204357)) (node (lf 12282388627) (lf 720652911562194956) (lf 12282388627) (lf 12282388627)) (lf 15369789635) (lf 116558702215196)) (node (node (lf 2214731785) (lf 137998104690700) (lf 2214731785) (lf 2214731785)) (node (lf 69823216705591) (lf 6789149501329412243482) (lf 69823216705591) (lf 69823216705591)) (lf 2023651) (lf 116561118134336)) (node (node (lf 1318945) (lf 1130511269615927332) (lf 1318945) (lf 1318945)) (lf 44535120437257) (lf 3293449) (lf 1026906483658653724)) (node (node (lf 1400875) (lf 5903651732698609958920) (lf 1400875) (lf 1400875)) (lf 1761367) (lf 3350935) (lf 128650377510952))) (node (node (node (lf 4630683653) (lf 1026937271729553492) (lf 4630683653) (lf 4630683653)) (node (lf 1499191) (lf 747685501624123412) (lf 1499191) (lf 1499191)) (lf 15906676901) (lf 15301640232)) (node (node (lf 14161240211) (lf 137999446966292) (lf 14161240211) (lf 14161240211)) (node (lf 106115691389089) (lf 90165322760228) (lf 106115691389089) (lf 106115691389089)) (lf 8121147447) (lf 136352864600136)) (node (node (lf 12013838499) (lf 1130507971483648042) (lf 12013838499) (lf 12013838499)) (lf 1679437) (lf 3211543) (lf 8633913981795782049820)) (node (node (lf 26941055082509) (lf 7969741112153366380552) (lf 26941055082509) (lf 26941055082509)) (lf 66526963769417) (lf 3211601) (lf 1053936879261270060))) (node (node (node (lf 79791760605864921497911300) (lf 1117015860944175200) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 9076653869361651925142) (lf 765703198936973332) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 16711983305) (lf 105565196386356)) (node (node (lf 32437673631771) (lf 1130507970141470742) (lf 32437673631771) (lf 32437673631771)) (node (lf 55530505183301) (lf 828753598283710502) (lf 55530505183301) (lf 55530505183301)) (lf 16711884985) (lf 136353669906516)) (node (node (lf 125906229502117) (lf 138001057972280) (lf 125906229502117) (lf 125906229502117)) (lf 62128917192781) (lf 3162407) (lf 1053928083168247836)) (node (node (lf 1062946280693858444) (lf 882780299124572168) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 1794139) (lf 3375461) (lf 8043618185729653817398))) (node (node (node (lf 81000834017446539126980612) (lf 1130485978969063432) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 136902151184565) (lf 5369282580) (lf 136902151184565) (lf 136902151184565)) (lf 15906480301) (lf 123157516910646)) (node (node (lf 15944730714125) (lf 137999044952090) (lf 15944730714125) (lf 15944730714125)) (node (lf 8412634141899923931268) (lf 107757508804676) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 925793) (lf 126459138850916)) (node (node (lf 15436406946) (lf 5682227753418909384712) (lf 15436406946) (lf 15436406946)) (lf 14430134419) (lf 3375413) (lf 1035930175722176552)) (node (node (lf 91882494649641645491191824) (lf 76970780164108) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 1843419) (lf 3252619) (lf 864793390553235514)))) (node (node (node (node (lf 1597587) (lf 105561572900928) (lf 1597587) (lf 1597587)) (node (lf 1482805) (lf 6789149493632830849036) (lf 1482805) (lf 1482805)) (lf 15504007331) (lf 126454307012636)) (node (node (lf 5436088337) (lf 1130493675819008012) (lf 5436088337) (lf 5436088337)) (node (lf 96114251527134608588390430) (lf 972865486348484640) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 2056403) (lf 126456722931776)) (node (node (lf 123708011454621) (lf 137999716040740) (lf 123708011454621) (lf 123708011454621)) (lf 14564270277) (lf 3244301) (lf 6862963500321660567580)) (node (node (lf 90068884532267570048622602) (lf 6789140484234552836104) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (lf 119311441748119) (lf 3162439) (lf 8264952087519248678956))) (node (node (node (lf 13221568645) (lf 981902374027870294) (lf 13221568645) (lf 13221568645)) (node (lf 101717107957927) (lf 87966299193364) (lf 101717107957927) (lf 101717107957927)) (lf 61029808365639) (lf 16643981352)) (node (node (lf 10182981046450943836164) (lf 138000520839188) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 106115624272032) (lf 6789167522324991524902) (lf 106115624272032) (lf 106115624272032)) (lf 7986798647) (lf 123158993305676)) (node (node (lf 1351717) (lf 138000118448170) (lf 1351717) (lf 1351717)) (lf 44535388872717) (lf 3162395) (lf 8633995046589074866204)) (node (node (lf 130304007577771) (lf 6789194527430081380360) (lf 130304007577771) (lf 130304007577771)) (lf 119311441764553) (lf 3391829) (lf 8412535051706494795828))) (node (node (node (lf 13422895236) (lf 125352782200932) (lf 13422895236) (lf 13422895236)) (node (lf 1515577) (lf 882796790993436692) (lf 1515577) (lf 1515577)) (lf 16644882632) (lf 119858847760436)) (node (node (lf 50031738707987) (lf 137998776516630) (lf 50031738707987) (lf 50031738707987)) (node (lf 97926681079912863791333380) (lf 972868784883286054) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 2056379) (lf 126458199326806)) (node (node (lf 1026919682631049378) (lf 138001460576318) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 12396716473473078722576) (lf 3408169) (lf 1008900880973791272)) (node (node (lf 7449485359) (lf 972852292208951304) (lf 7449485359) (lf 7449485359)) (lf 1126020867820241050) (lf 3539301) (lf 864791192469504054))) (node (node (node (lf 94568470126724) (lf 1130494775062216712) (lf 94568470126724) (lf 94568470126724)) (node (lf 34638576050203) (lf 6493992586751244533782) (lf 34638576050203) (lf 34638576050203)) (lf 69826572574823) (lf 12214730806)) (node (node (lf 121506572230797) (lf 1130500274231050272) (lf 121506572230797) (lf 121506572230797)) (lf 56630687899719) (lf 3195139) (lf 15435956326)) (node (node (lf 31338833174565) (lf 738665108095533064) (lf 31338833174565) (lf 31338833174565)) (lf 48933972254741) (lf 3522869) (lf 954875276826345512)) (node (node (lf 1573041) (lf 6051225687487578062860) (lf 1573041) (lf 1573041)) (lf 1843297) (lf 3219847) (lf 8633995063081749282874))))) (node (node (node (node (node (lf 548869) (lf 981886980865081402) (lf 548869) (lf 548869)) (node (lf 3959873587) (lf 693631313797922828) (lf 3959873587) (lf 3959873587)) (lf 123709890961569) (lf 8456634375)) (node (node (lf 385041) (lf 1130511267736879112) (lf 385041) (lf 385041)) (node (lf 1126004372998078634) (lf 6125039693076896153626) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 7584211025) (lf 117660227125306)) (node (node (lf 120957017759884) (lf 137999447359520) (lf 120957017759884) (lf 120957017759884)) (lf 44535120453701) (lf 3318163) (lf 16643981424)) (node (node (lf 31339370061861) (lf 855758700151996424) (lf 31339370061861) (lf 31339370061861)) (lf 119311307530437) (lf 3178809) (lf 119854284357672))) (node (node (node (lf 1409359877) (lf 954875278705459276) (lf 1409359877) (lf 1409359877)) (node (lf 1387137825643986964) (lf 747682203089190932) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 1603336999258325028) (lf 11543085096)) (node (node (lf 3422724115) (lf 1130507969470382092) (lf 3422724115) (lf 3422724115)) (node (lf 12886466742) (lf 765702101304426532) (lf 12886466742) (lf 12886466742)) (lf 9224480056518695862450) (lf 112163608428616)) (node (node (lf 1335331) (lf 1130507971215212582) (lf 1335331) (lf 1335331)) (lf 50032947060803) (lf 3260687) (lf 8486313007608072929308)) (node (node (lf 128655344107691) (lf 6272640657369000624136) (lf 128655344107691) (lf 128655344107691)) (lf 1777753) (lf 3342663) (lf 837764096207568940))) (node (node (node (lf 73735) (lf 1035947768579670106) (lf 73735) (lf 73735)) (node (lf 105015642841255) (lf 828752495148040212) (lf 105015642841255) (lf 105015642841255)) (lf 13208400238163494748198) (lf 116559775957036)) (node (node (lf 10256777044239291965446) (lf 1130488178931875862) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 5033730115) (lf 792724801264680998) (lf 5033730115) (lf 5033730115)) (lf 16577781975) (lf 117661971955796)) (node (node (lf 55528894308389) (lf 138000521019440) (lf 55528894308389) (lf 55528894308389)) (lf 120960037978252) (lf 3178785) (lf 8486484144393913319452)) (node (node (lf 130304007577765) (lf 7231952413996934955016) (lf 130304007577765) (lf 130304007577765)) (lf 136904298930389) (lf 3490135) (lf 981883682330198068))) (node (node (node (lf 106507) (lf 1117019159881777254) (lf 106507) (lf 106507)) (node (lf 66524816023605) (lf 882806686598234132) (lf 66524816023605) (lf 66524816023605)) (lf 1126029664987136170) (lf 12080513076)) (node (node (lf 119857237680274) (lf 1130500273828397082) (lf 119857237680274) (lf 119857237680274)) (node (lf 117111478853765) (lf 828759095841849392) (lf 117111478853765) (lf 117111478853765)) (lf 8523735103) (lf 14630649946)) (node (node (lf 56628540153895) (lf 16844980294) (lf 56628540153895) (lf 56628540153895)) (lf 5839151123) (lf 3244331) (lf 819754091852234792)) (node (node (lf 7449468967) (lf 747674506507747340) (lf 7449468967) (lf 7449468967)) (lf 15101305045) (lf 3539303) (lf 1008906379606097974)))) (node (node (node (node (lf 548883) (lf 1035930177333149754) (lf 548883) (lf 548883)) (node (lf 12148170899) (lf 6789122472035066576908) (lf 12148170899) (lf 12148170899)) (lf 7181492323) (lf 100066027552796)) (node (node (lf 2214731789) (lf 1130522262853320712) (lf 2214731789) (lf 2214731789)) (node (lf 1564735) (lf 720660608143589402) (lf 1564735) (lf 1564735)) (lf 2056437) (lf 12483166266)) (node (node (lf 2080595991) (lf 1130500274499485732) (lf 2080595991) (lf 2080595991)) (lf 44535120453641) (lf 3211529) (lf 810733698323644444)) (node (node (lf 10920724719606218145828) (lf 6051207670890045292552) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 1098997070630109380) (lf 3211583) (lf 1053968763756265512))) (node (node (node (lf 2483134469) (lf 963886876946251860) (lf 2483134469) (lf 2483134469)) (node (lf 134152768102578) (lf 84667764260884) (lf 134152768102578) (lf 134152768102578)) (lf 15369789605) (lf 14227767336)) (node (node (lf 12013723795) (lf 137998105427980) (lf 12013723795) (lf 12013723795)) (node (lf 4362592305) (lf 7969786163542802956324) (lf 4362592305) (lf 4362592305)) (lf 2007221) (lf 125357748158536)) (node (node (lf 2886000675) (lf 137999850258470) (lf 2886000675) (lf 2886000675)) (lf 12175328511995280900106) (lf 3227925) (lf 819740901605031964)) (node (node (lf 26941055131685) (lf 747672309632122888) (lf 26941055131685) (lf 26941055131685)) (lf 53332287332425) (lf 3244363) (lf 1035922479812231212))) (node (node (node (lf 1122313) (lf 119855224062042) (lf 1122313) (lf 1122313)) (node (lf 135802505322647) (lf 90165322481684) (lf 135802505322647) (lf 135802505322647)) (lf 16711999717) (lf 11543642156)) (node (node (lf 117659959222418) (lf 1130496975025029142) (lf 117659959222418) (lf 117659959222418)) (node (lf 124258908405955) (lf 828753595867791398) (lf 124258908405955) (lf 124258908405955)) (lf 1693419988264353848) (lf 126458065109076)) (node (node (lf 125905692565667) (lf 1130507972423172152) (lf 125905692565667) (lf 125905692565667)) (lf 1062970472097415308) (lf 3326241) (lf 1026906485403975708)) (node (node (lf 1062946280693907620) (lf 7969822176946659196936) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 1117012018962530504) (lf 3359067) (lf 9150639001836842729524))) (node (node (node (lf 1155085) (lf 136347898544240) (lf 1155085) (lf 1155085)) (node (lf 106115288719541) (lf 107757106135060) (lf 106115288719541) (lf 106115288719541)) (lf 15906726061) (lf 116560447045686)) (node (node (lf 1286173) (lf 137999044624410) (lf 1286173) (lf 1286173)) (node (lf 125908377182341) (lf 7969876246530466807864) (lf 125908377182341) (lf 125908377182341)) (lf 1040449) (lf 15033303136)) (node (node (lf 88859811120685952352403462) (lf 16845226064) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 14295916691) (lf 3211569) (lf 1026920777309929512)) (node (node (lf 62125695639569) (lf 855760899175251980) (lf 62125695639569) (lf 62125695639569)) (lf 14832803997) (lf 3359091) (lf 1035927978309894198)))) (node (node (node (node (lf 1335429) (lf 1035933474928508992) (lf 1335429) (lf 1335429)) (node (lf 12550824099) (lf 7969714092754625363980) (lf 12550824099) (lf 12550824099)) (lf 15369789603) (lf 117658213859356)) (node (node (lf 3288473609) (lf 1130485979237498892) (lf 3288473609) (lf 3288473609)) (node (lf 69823216705567) (lf 738678305187987488) (lf 69823216705567) (lf 69823216705567)) (lf 2023635) (lf 117660629778496)) (node (node (lf 10625612834976808796176) (lf 137999715713060) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 48933166948361) (lf 3326217) (lf 85769423487004)) (node (node (lf 58827831877675) (lf 6125057697579801018376) (lf 58827831877675) (lf 58827831877675)) (lf 48934106488855) (lf 3547567) (lf 128651317035048))) (node (node (node (lf 4630814725) (lf 1117009263874408532) (lf 4630814725) (lf 4630814725)) (node (lf 34638307581975) (lf 828750296124751892) (lf 34638307581975) (lf 34638307581975)) (lf 15369543845) (lf 15435874344)) (node (node (lf 945853788618670227) (lf 137999715434516) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 106115691323553) (lf 972867685371658276) (lf 106115691323553) (lf 106115691323553)) (lf 8523800663) (lf 13422805064)) (node (node (lf 11476983971) (lf 1130511270018580522) (lf 11476983971) (lf 11476983971)) (lf 44535388921925) (lf 3227927) (lf 837755301054070812)) (node (node (lf 1351106279510458404) (lf 747672312316477448) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 12691900403601495457864) (lf 3244369) (lf 1116987273641852972))) (node (node (node (lf 9740205152082650513412) (lf 123153758945376) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 9076626847213796245654) (lf 792724797103849492) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 136354878750920) (lf 109963242962996)) (node (node (lf 50029725442067) (lf 137998776188950) (lf 50029725442067) (lf 50029725442067)) (node (lf 55531042054213) (lf 882796791798988838) (lf 55531042054213) (lf 55531042054213)) (lf 1121531563521802424) (lf 14228111444)) (node (node (lf 125905692565637) (lf 138001058218040) (lf 125905692565637) (lf 125905692565637)) (lf 62128917192777) (lf 3227943) (lf 810742494416699432)) (node (node (lf 3288719403) (lf 7969876220142187741192) (lf 3288719403) (lf 3288719403)) (lf 50033349713947) (lf 3391845) (lf 8412553067204515938358))) (node (node (node (lf 81000834017453136196747268) (lf 1130488177992351752) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 105565532897460) (lf 5369315348) (lf 105565532897460) (lf 105565532897460)) (lf 1067481769849749676) (lf 125356540198966)) (node (node (lf 18143888187405) (lf 1130493677161185312) (lf 18143888187405) (lf 18143888187405)) (node (lf 8412670170696942895236) (lf 972885277557702724) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 925761) (lf 128658162139236)) (node (node (lf 126456052375714) (lf 5903588682303826657288) (lf 126456052375714) (lf 126456052375714)) (lf 8043744303020015894674) (lf 3391797) (lf 102262098051112)) (node (node (lf 91882494649641645491159056) (lf 76971182817292) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (lf 1843415) (lf 3408249) (lf 864793391492759610)))) (node (node (node (node (lf 1597603) (lf 918844282663174216) (lf 1597603) (lf 1597603)) (node (lf 31339638464533) (lf 7969759128750899150860) (lf 31339638464533) (lf 31339638464533)) (lf 8634112179769926238370) (lf 128653330300956)) (node (node (lf 5436219409) (lf 1130494775330652172) (lf 5436219409) (lf 5436219409)) (node (lf 106115691405495) (lf 6494001601647080685604) (lf 106115691405495) (lf 106115691405495)) (lf 2056371) (lf 128655746220096)) (node (node (lf 12886220956) (lf 1130496976098770982) (lf 12886220956) (lf 12886220956)) (lf 119310502109321) (lf 3326221) (lf 7527046286976412385308)) (node (node (lf 90068884532267569981440010) (lf 738665110377365512) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 16577667287) (lf 3211591) (lf 810742498443296812))) (node (node (node (lf 11074117765) (lf 981902374967394390) (lf 11074117765) (lf 11074117765)) (node (lf 101717107957911) (lf 972865486348091412) (lf 101717107957911) (lf 101717107957911)) (lf 65428391780423) (lf 1032232)) (node (node (lf 1237015) (lf 138001460477972) (lf 1237015) (lf 1237015)) (node (lf 106115624206496) (lf 6789194543922755797030) (lf 106115624206496) (lf 106115624206496)) (lf 7986667575) (lf 125358016593996)) (node (node (lf 29140078338083) (lf 138000118693930) (lf 29140078338083) (lf 29140078338083)) (lf 1495239061920104516) (lf 3195163) (lf 7896161312436369653788)) (node (node (lf 95119232770189) (lf 792708305905909768) (lf 95119232770189) (lf 95119232770189)) (lf 136903762043093) (lf 3424597) (lf 837768494254080052))) (node (node (node (lf 13422895236) (lf 1053968764158951526) (lf 13422895236) (lf 13422895236)) (node (lf 31339772813353) (lf 91264163037204) (lf 31339772813353) (lf 31339772813353)) (lf 16644866248) (lf 123157382692916)) (node (node (lf 85231410240267290920763402) (lf 1130491477735243802) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 117111747289283) (lf 972868784883367974) (lf 117111747289283) (lf 117111747289283)) (lf 2056429) (lf 14362214486)) (node (node (lf 1026915284114751620) (lf 138001460625470) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1728595) (lf 3457321) (lf 1035922479140667432)) (node (node (lf 3154468903) (lf 675616911396077580) (lf 3154468903) (lf 3154468903)) (lf 15101305051) (lf 3359079) (lf 8412634131997808754742))) (node (node (node (lf 112160656171140) (lf 1130496974085505032) (lf 112160656171140) (lf 112160656171140)) (node (lf 1414164371814629418) (lf 6494001593950499291158) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 62129856897071) (lf 136351656640566)) (node (node (lf 121506840682637) (lf 1130504672277626912) (lf 121506840682637) (lf 121506840682637)) (lf 12027664485213765386246) (lf 3219847) (lf 15436071014)) (node (node (lf 22542605918217) (lf 747672307484491784) (lf 22542605918217) (lf 22542605918217)) (lf 1531272257522516036) (lf 3359031) (lf 116556688949288)) (node (node (lf 12886352044) (lf 6125012663782550487052) (lf 12886352044) (lf 12886352044)) (lf 53332287299617) (lf 3416479) (lf 918836587021303866))))))
set_option maxRecDepth 524288 in
private def p19206 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17ec2994b4b89ba0aa41208b8900722d2a5c7c8e9030e239a5a2cb450a192e36120817282e3005c0b88b8989ba0aa4120805b16972cd44878911031a21ea59acb351102062c4a04b358312061c441417189be19140e780d5093e123c5b7824102e208b43af8b350eea243449988bb043e18a259ac4d90f1e1e5c23e8794922b245443d830b122d1dd626e81970ef212043ba475f89b21d843b284810ebd191626e84d91695035626f84dd09b2191406a8957166a073c5a5c13703552cd626e82a912de137459a82ab05492cd64ab8b7f12122d2c12688dd046a012459a80c10a6613ec2a3809d171223d459d8116971313745b882a501de2e1e15581169083051c4204b7d9702151a5bdc4dd05660904151495781aa24745c3892f12ae05fc5bd495781aa24744978129009619140d684dd12ae02140448b4b12122dfc4a682a9054a2c5e11a82ab162d255e06a891d125e04a40258b870c8a13744ab894d037624fc03581df16fa0aa411a8b4d02d12df65c38957129a2dfc484809516f72d44448495781aa247449781290c8a06b426f84dd09b207ac0e781ab00362ccc47a806916f60ac60ec804b09ba022c5a085250556140c1518557046a05a208ac173046a030206acb870c8a07144a681bf127e075c03581ad09ba04540778b7111ea2df406a82a9054a093415588dd0092043c5c640d5822a03bc06a82b1121214e615a811e85632e1c32281c5129a14e444881bf127e24bc0258b7d03ae01ac0d684dd16960ac415182ab1719035629c8891125e035448482b116dd03564ab8b870c8a07144a68539112206fc49f892f025e012c5be8115035a03bc5b888f503ae01ac08f8b89055613ec2b1819901aa2e365a1896e96fb2e1c32281c5129a00fc5c6892f03062df25c6cb870c8a07144a6813102e609044ab818d0a7222422b8c10f0181045626e82a5170e04544848b8b11ea15c411a8645038a253429c8891012e011c0df893f03ae01ac0d682ab056a255c0c68b8909f615545a08b49021e24bc12688dc971703ec5b84b89831a025c023850d171115c65c38645038a253429c8891012e011c08a8909037e24fc0eb81ad09ba0a8c15582b512ae06340f885710a0614445c4c8c516cf009c028453996ce2e1a158cb870c8a07144a68183037e24fc097804b0136075c0d6823502d214e42aa88dd09f6090c2b68957056207c258bc1f1162e05a25b2c5fb0aa9045608a8b870c8a07144a681bf127e13741528b6505812e1e3228b7916fe242445781ad09ba0a941558b8701de03cc5b888f4970f023c5a58067022e152427f851b00e2008c0128b7d80b622425bcc4df09ba13640e88b6983aa25c609981aa8c8b2d5449f8b6916fe253432281b1115e06bc48e803f00fa03ec47a8b55127e2da45bf894d118a075c03580a516fa25c446e8049021e2de45c2c0c10a6e140c5c1c525011525c65be864516aa24fc5b48b7f129a06c445781af123a00fc03e8081066a138426f896d12de0d145c18395074225c44b482c9061a013417f859d09f614342d9835b03da016458688909707137426d83fb023a0a925c0c5fb0b392df65b48b7d16ff137415b82a496fb25345bdc09f12dd2de626e8b77846a0aa25bac4dd054a0aac5b14b6996d213741528b7383f60b025b8c4dd09b603a25b7c4dd05512da626e8b6b16d225345b6c2b305492dae26e82b505492da65aa893f0c8a06bc48e81b1115e00fc4848b6501de01f25b2c1d700d6137415482a504820aac5b2892e96cf00fc02d4b6581362d2c0258b63822e156659e85468a73012c0b4855509f6143404b8b4b0a72000c02845398096060c06081690a7217a42ac4b61812e030402885330bf614325aec5fd0a59191626e8b5916ba191413782a88c8b2d645ae82b3129a189c32284dd02ba24740bd892f16bf09041544b5d8c4e19144ab8b5b02ba24740c381fb12992d6e24f848f045d2d6626e82a496af00ec02d45ef8c0217ba5aac4dd09b2069a59ac0a101562cd25a9c5070ab52d4601c805a969f090c0654b4d8ab6022c283852882c7137426d8b4682bb057400b81629697137426d8109021623d45a388dc969304bc0b44b47815a03b25a2c5fb0a412d0e04f8b4183e22cfe2b68b3d89f614840454b3b81e2231259cc13102e51ede06588dc8c8b19143db88910f762c6a3dbc7b70c8a1354227895716721d8c2758764967306140c5892f123a2cde09881748f77137c24d848f007600f421c464596621eec322897112de0c344b447b796621eda59acb3311e91eee22a87b78f7613ac3db4b3389ba136c0764b3189d213c43dc4585895a0b941f6838a8a17142c2c24b27964e1622597c1390276129a2bbc5ff0aed2cb62578209045d2cae26284a904e6135a594c4a906d20efc1c6457f8c0215fa593c6010ae92c961b183808b7f17e42df45cf8c02173a591c11d08112c8600d801d083d2c7e1d4836106fd2c7600a801d05e504d609a813305192c6e1918060963307cc58bc5550bf615b2146c4dd05190006003800300020c341cb82ff01862c562d18b138bd214e2588c4c307f50c7e18f805c869f0fa41a74b0f88ea1392586c32100bd2c2e15c81fc96130d642ce85fb0b652c1e090840309c92c160ac815100412c0e1f884e48baf17fc2eb4b0187d2139257fc0b501cd2bf61b6836f0041) (ReplayFast.packedGroup 6 0xa8e0f582a282e305c40258527011513fe2fd856285632ef45d488a085470a8c02b849b0926113415844fb80762c6a158c4dd00b60aa415287bb04e61162151c0d5119a23dc27d809b00960774158887f00d6022c151852309fe15940ee850303da222c23184d90e01140e097806b0336118c44542b189ba13640d381ab035a2de40df801b024e2efc59982b100d221da27dc1830c06060c04d804b03ba136404585210a4a13ec281850d0aae014431f8639000a12040b542a38096077404585250a06155c29084fb0ada137426c812f0f722d24158843b046a1dd41518797055611f40fb48f7919a035447b8b6b175a21e40c1890500960774036808b0a42149427d85030ada155c5e488fb1797137426c81a7035606b409382b09793012c0ee84dd09b2118c5a487b90f2e08d423e82a3055607da5e3c12f088205ba5e2c04b169205b42208938978703044674bc1812e02444384bbf82f6060c43d4bbd836a06c448648f791ee0ad408f805b0b3a2eee00a8b3291ef016c2708015007200ec5998b791136040c47b88b511be03d40da817b0e192ebe26e8bae9773152c5dbc5f50a212ed6025818316cd233626e88cd175f090c15448cd80ae2edc5d088cd175e042c5da4bb789ba1364034806b11c61ebc48f4baf80ae233402480d503ba022c290852509f6140c2a38537175e2ed65b588f8975f2ebc02484dd09b603040618235072a0a8c155811b07fa0fea5d9c46312552ebe05080ab175d2ec604f808a964f08845938280975f2ccc4714bad8136025c43c4bab8216043c46f4ba9835e22725d3c4dd093e124c5b5825705512e96495844112c92e8e2fe851a967f2cfc0f94ba1813e24b25cfc4250bdf12342f785d4973b00fc03e4b9b8bfa15920fac1f50aad2e6608e82c0963324ac44587b9012e2c625cbc5210bf614625cac03900f92e4e26e84d9101e11ec40547b180ba1676270855b807204122aac02504da01540b5850d002213ec2ce83008a0f15543dc855b04da141c44585a50f61155626e84db09b2238c49584630592202c422830101b614262d3808b0a1214aa136c5550ab613ec283850d0b4a09b25c8c2c303ba137426d875711ca24e449e887f0912211c40680db171f022c290852509f6140c28685a104db09b402a4b858bea16825afc1bf034d25062ad85d10b49232e025804d1251230e03581dd09ba136c26c88c30912217c423880d032e07cc2b684fb0a42155404587b901b6238a461c92d12ce1ee42ad85070b4a0c04164896a8f7304bc0b547b185920c023d7cb330eef006c0d547618096137426c81691692049c0d589308adf2e2c47e40b789b21ebc3d884810f71015e02b8b7916aa035426e849f091e02dc2b78931114224cc0ee806701220a941548235049a233c3b088c317262ccc5af8015003608bc0da815b12191d8605080ab166623922b7c94101aa015c05b8b7909ba136415282a9046a09342b788a50ec206bc44e88ad09122d5c438818d0f2a065c3bb4529813e14a23b0c8ad0912193a2b7c4d9036215bc3b088d30b0e061c5ab88ca8adf06c40f1806b0ade02440f1806b0156043c461c049170915be155849f091e230c4748b3316e2005400d80ef045e016c0ad856f1221230e5af8b61031a2e3c43b88e10076230a5b0c4d90ec31d843b2847b0ec52d7e155849f091e2ccc5b88015003603bc117805b02b615bc43d818d0c4d15be048802f166a01c40f8851b0bfa15ba4a0c0d500ae02dc5bc84dd11460aa411a824d11a201240f1806b1296024c4a088e7172a2d2e0558b849283250424f848f1666005400d822f00b6056c440890f03162d2a05bc4dd16bd015e05b8131171a015a40cc5f50a6d205e26c881d1032120440b4b4b89b218e431d847b0c7d22f629b81f58bea14920b8cb130181015e05b803f0c8a035426e82a505520aac1608235049a2e2c0b881ad0eae015c45e88c303ea24c446881e3009202ac02d8881018214dc2818525011602644a541f583ba016c2c380491696025c0c6808b0a4213ec2b681f5091225525a5c049128b0774161888d0a53022c244852903ea15ce2838572918723a4473818d00b621da45ecb9500b6161c08788e9031a21da2c3c8d3031a21d202bc4dd09b6136402b8b93172a161c08788db11b21224231881101b6212a2c3c4d911e623c424484630f29015e11a88bd11ce2344055805684db001c1804057928e01244a0813100b62204060853309f614342c3826d043a058421b894500560c2c02b48bd8eae22f402d82c2917b07745a08049009a235a3abc06900d62392161c09f012e22320b8c131007e127c247822f02b502de32280d509be137424f848f039e05c415282a9055608d4120824d045a0b045c58b4b058602dc3ab88bd043e24cc469894111d2078c46148bd917a22c445981dd1187043c034804901562d0404f88c316c2255205bc8e1172202da161c2c317222e4c0d78b9591ce043c4684b9391ca043c4674b919196043c47042c3893e123c11682ab17220b0c47080b780d202da5c8c8e7121e23444a088bd01562d86024821f04da03045c48586858706bc49984d91176087c332866708f619aa05bc4df039e127c24e890f11962384486804901562d840408335016e008416180c1123214d423184ff0b5a0cba5b0c049004600e45b0887a9713)) (q (ReplayFast.packedGroup 6 0x11c26c84dd0356049c099890b0052004c05288b8864f011c04585250bea168426c84dd08822f3c0d5894b024e2f3206bc069008e022c26c84dd0cca1f0c0d381ab035a049c06b89650a4617f427e85210bf614640348047122e22a4014832681af01a4023808b0a4617f427e85210bf6146444e802917d224ac44f82c901ad2fa6023844102fe2cca44ec5230bfa13f429085fb0a3201a40238919113a0b2401280d781ae01c25f3c1e900d20444023808b0a4a17d42d0893b123e24e45f2c441179e24f25afc93f0c8a24bc1478b35022201a4023808b0a4217ec28687b7129a060c4b48915922a0c3c4b74915808e136426e8055004a00a44578b5f12391ede29285f50aae24fc322892f051e2cd402384d909ba24540bf8129035605a400d8235046e1eda5f1c1db03ca24825f0c4d909ba122440a848110212f7e23e881097bb11345edc44110150c9e5ea8071064e035e06b801297b3137449382a516fe0aac08b88f897af136423d847d172603643a8496181aa25825eac02500e92f4e4b6849b092613742268ba5101d2f3e02382c9179d2f460238bcf861e0c02451c097011a228a5e6c18316651e960d887a497930e5406648b5808e049c008812f060222d44954bbd835e02da5ddc52b01152d8613e84d909ba2d825d5c8f717552ebe23d8806975724d40f18960975323ec07888ba973b0c3c029429982f207e411a82ab05312e5e00b8174971f03a45c6c16511e90cce231833291ef078447b4b6b976e16da5b0c46309ce204a195c1e104fa003c00880e10656067a5a6c047171d1e96156827d0f492d1648781db12692cd659a81e703d2249a59ac92f03ca2582599cb4d02d517fe24d849309b21374226880a8be317fc2f8848c92e304bc13e81ad0331253e13e8298922b24fc332891c921f07840eb894291ef07a449f48b5887605d214ec29d055607f2459c1f502d9150640c8540914b136426e890f12e224c23e8c7d111e9199609986648fa309f449f45998bea16622d3c5950b4d1f0e26c84dd0376069a3dacb9701151ece291808a8f53009c023809501e2014c296c52d01751c0e498827d12851a3607780f30f9a2292332c4d909ba06e40d44639808e23e444f8095022e009431c854c8c9b04c45c64589808e02342c4463980a617a4289458980e2014c281cbb70a3909c605580c081d309c4140869f01d2058c24f849309be2e2c5b0825504b6191458581d084e309c4381869f02c60a0431c849f092603a4281825512222dfc0c6890e8a071c0c13880e904ba123c24f869f0462239448684d90cca193445a850284e32ea434f8281091e127c26c8bbb118e056c2c4822f11ee09c434647038d3e18e4247849f09b204f438180e916662e2c00d823110361f440a187b48e0713a431c813d0d3e058c140804f091e127c26c80e916662e2c00d82310e061f0c0a1881b0f6a1ecc27782730f51206e26f84d909ba1f3e0d581d28f870a0426c87d10f9e09cc27787c28e07127c249825516fe2cd2346c4ef1035162626c84e90e0903a6140868d0b1203a22c5c5ff0b151ac602380950216045c06088190a9515a62f4856881d31a3434f84e1091e136c24f84dd058208bc074885f020e127c249869f02c60a0412b86391666006c0ba801d002a136c26e80e9091e08bc02784d90e0a1994274870308a6113c35886f703f6051c03d82f512291a7e34f88b291db0ff41ca83fa91d307140fc47cd838a2e72368cb7f11cd1a7e368868d89b21c14277869e8a07136426e87050d1a1a7c14885028da30a043e6858984e6162230fc6650da202e430f47cd850223dc31c84d911d21f34134821f0e06238459584fb10ee0614471813102ea113c229816111de1ac4021830b11d923de247849f04de08ba42dc5790abf17b42af467b81162d1402944b9820e03aa140c4b90502136433d82950e0912e626e84d90d190a0626c84dd0d1a136433d8b6b0502136434f4281891e127c1408b6f129e08bc25c428189ba0aa442d828111d623dc4a182b910bf136c26e80ed01d2138400d801510be056a47bc4db09be136426e81eb057e03b45c5801b002a056c0d581d090bf0714083485b84ea16265d484d911ed160e46689208503123c24f8231050212e631c84d904be1992140cba90972081c31c84d909d21f3414085890b1a18042fc85750b06088411c814702ce216c275886890b71364275885f089e216a3e6cba909b213ac3e64ba989b21c125b5c4d909de1c1246ac8eb02c623525b0cb7f16f1234e469816311d116f62ff85bc9693080c111463989b218e2593c48910212c6e101822091cb136426e88e491ef13a438148e58352231e00d8b32916b065415c8b8b0562228c0d9890e8f77009c45f452d8a5a17f428740b781aa02dc5b0416591ca118c47840b783d6015c06a849b092605940c080b7125905960f5805701aa059424d849312aa02de244844d016d1ee60eb81d9123d05960b281eb119914e629c87b9112a03c444c47b981ee03cc4594539916a237c07a889a82cb0a8c0b285390f2f2ccc3bac01500b51d7e482810b11b114e602d80150b3a14e45a786028a07080c5934165854603540b2849b092613745b58baf0c062ccc00d801505520a94137815b177e140a301cbab118e0424464456391f6042408588e502c6233a281c44d0ebd) (ReplayFast.packedGroup 6 0x247a198c1f109ba0aa411a82a505660aac5bf8069008e079c220808b066214840c2817f0bf623fc48885470d1a045a198c8b3011507c60f880d709b6126c24984d912de259c496844d06571104422884908f6211a0f8c1f1124e035c034895b12c2257422082c9179e230c2cf82af8bfa16b20f8c11101ae01a40238b350116148429185250bf617f42fa85b30b5a16841958929125624bc16481f1055d0cae0348111008e022c29185fd0b5a159429085fb0a32035c26c84dd06560c3c4b489650ff60cc41968463000e204a195c0690222011c04585230bfa16b42b2853f0a4217ec28684930936113406b895512ca1fec195832c92ab01a40888047011614942fa85a10a4617f429f80d709b613744aa827d01c2200c050800f0156110417f8bc911b925560348111008e022c29285f50b421edc5f384410cca2d345e7817f1231245e023808b0a4217ec2868055000a2cca461c333065a24d419c87c3114d22a6020807e902724e43e181a7115206b403a47fb83ca01a419a83370672258c45487c3008224e44b88080865704440348047000e0cac02a893902fe199448b41f186660ce448f87c3113d035e0f880d7012a025c04c895f12961e665bf89068f23126c24984d91252251c226818309121e423cac08b117a030a301c0d309ba04243018901049a0aa23c9cb7f12bd037626c84dd102611f447640d783e2126c24984d912c203744ad896701ae251c02b8489125211340c187918f221e54240879881af13740f880dd12b60aa411a896100d2011c5bf89030212035c322824d0f1f24e446188d681af03740f8895b16fe240c08484dd054a0acc4a882a9046a258403480471252079c0c280d7011607d45e240dd83e2258424d849309b203744af87fb1296015c496844d0882060c3c7879108f61e4a3fdc4dd03e203744af82a9046a2584034804716fe241c08487fb0c8a093449e88db1187078c5a547fb81ba07c44af8b7f120e042426e82a5056625544b08069008e24b40f38441030a035c599812f127903760f8896100d2011c26c84dd061e1fec0f180dd1186015c4ae894308c61224408886b01b6022c29085fb0b66254e276835c918703740f889610ff6078c187806901a6011c24d849309b21374226848708c605bc04580db0a0f23b45ef8812890f011c4a4892b174a060c461416f8a4a17d42d085210bf616cc187804709b60b245e782ff08820e5449083fb09122e4a06ec1f112c21fec0f1806901a6011c26e816f01ba25741548b7f049a08d43018b4b11b1037606e81f112c21fec0f1806909b21374231881316be10ec5e7859f03f617f40d68565033903760b781f109ba036406e848712ba0aa41528b7f046a093415589050d622362243c06903e225843fd81e3008e036c04585250bea168429085fb0b660c3c26d82c905fe0e541fd83fd090e0d720b7c1f112c21fec0f1830f00d2034c023804f0936124c26e844d02de2ddc4958ba512ba141c15281850566254a5bbc493093611340f8896109b21374231881316bf2f7c405416f83e225843fd81e300d2011c26e80db01b2022c29085250bf617d42a385a10aae2f640978441179e05bc5bb895c8ff707c43fd8b5f0c8a015c49a4b5f8ff60c3c0f8896101a6126c24984d909ba11343ff81a7035a227406d88ed08822f8449048ed89ba23b244ec89b00d2011c44e89491256060c2448b3e913707740f389208fff011c0278931123e060c2208b908ff707c426e87fb0c8a24d415482a516fe08d412682ab11f6233c0558ba90d611fee0f8896100d2011c24d8493089a2fb43fe87fb0ffe1f0c49a891f16fe079c5f285630a111ffe0f888a717d62dfc084889a8ff7138426f806f06720d2c3fd47fd89ba2d7a3fdc4d909ba1ff43ff84810ff52fb60f8896100d2011c06d80d917da2f745f587c3126a247c5bf81e716ea23ea5f5c1f112c222845f5889e97db07c44b0893b12562fae0f380d697bb0094164833900e6147428d85f50bfa16842da82ae979b08dc23187da917325ac4b7846311712e5e45687c3127907c60f88099011a025c4b7896b129622b43e18b61127922e624d849309b213745ee892c916b0c541ac4815855a1fca0f8c1f1102a22d45b08964916b25a440ac1f103c201a408880470116148c2fe856511722d8429285f50b4209f426e896b061e22d40cc81ad03f6252424484e710292e4e1fe835c96bf2e94476cb93101922e645c896d03e207840348111008e022c29285f50b42148c2fe85650a7e14842fd85b304fa0cac4b78bcf055e10ec19a832906722e5c0ce81ad010222ba45cc96d03e207840348111008e022c29285f50b42148c2fe85650a7e14842fd85b304fa0cac4b782af0652067c097892e855f011c26d830f05fe23b41ac41f196be07a40888069008e022c29085250a4e17ec2fa85e90b6616842c881f10c8a24ec49c829d8c8a011c26d82c9053a24f44988489061e0d7447682fe853b0b2432281e9008e136c49e830f179e0bfc21d839507f60ff40bc835d046a11f414e41f196be07a40888be701ae22e40888069125207a4023808b09b213740d381ad0a4217ec2b681e9128e060c15781f0917307a40348111008e022c29285f50aae136426e889d12562e944a4818302d6049c0d5489d80d2011c04582c9064e148c2fe84fd00d2))) (q (q (ReplayFast.packedGroup 6 0x23cc4768489052e2192193c06d0006239c04b83268c7310141d2456f812a025c2b788a28c0724c445d8bb5123d16464878b45126105962438047117624f40138b9c81c3000c074816512c20384231895c81c30594070458380062e3a0b2c16505310a7646786b111f50a6600180e909b6136426e896f11e625ac0768463003606ac49e416582ca000c0748969053a0a622aac00301d2011c2c1806b011614942fa85370b22118c495855511b1164602388dd0aaa24ba2c1c04702de247c467806d046e022c45e8bc282cb000c07484db09b213740b2816301da006c0d588f702e205d421d8557061e0264023805902de230403580270cf505c626e84d909b603b400d81ab0142058c00180e902e2155e08988dd11b20cce23188ce82e323dc04c800301d2011c0b8852700d6022c29285f50a6e0ccc023844111ba155611b80c082e302640238059125605bc46c806b02e114ce4848b8b115d05c611b81708a4f24fc220891e82cb000c07488f50a4e19140b24527800623d40f4830f013203a4471844102ca144600180470cca1f0c470889902fe1552284c1e5123d121e0018095011a026448388ad171623ca195cb810a19038600184db09b2137447580e112690a6600184db09b2137447780e1127105be00184db09b21374478893b01c31ddc0764059808e01b42848bce8007000c04b8099129601640018099012a1e6202cc003013201644af40d7924e258426d849b09261364226895b0882211202cc0590006025c04c894b0006023404c8b9680b309f406b84db09ba1a22001c05901ae05bc00180d500ae0a6419580e1008e013c26d84d909ba1dcc3c487850902065c231847b1631000e001895f0656000c06b827d09ba136c40484d9100a2ebc4b7432b86561914001893c86570cac001896686672ecc497432b81ae000c249849b089a136c26c892d065625ba0b7c00300b2252a070c18d0306160c49240038006016407080570f22255a070c0e1000605bc4ad86450006035c26d84dd12d224e4244827d100d05be070800301ae126c2498969089a0032070c0590006251a064c4430be21782006c48903e1000e02c80d709b61364064864500ae0ccc001811112c224d4244895d08c6212a001c0d700b20324322805706662eac1878069008e136c04585210a4614942fd85fd0bea14342d9853f0aca16840b7800304fa25842448953109d000e06b8069008e136c26e80e1100e000c006805503da0662199c4db09b21374381894d100a2ebc404416f89b61364498893f0912213c4258481179e24ea064c30f00b2035c06984db0936124c26c844d053205bc088896103e212244a18921019211044228463090d07c626d84d9109e212c24088468193011c49088a5019211040bf826c82df016414c80d700d2011c26d84dd011607c429285f50aae05bc1548957046a2f1c49088cd091224940c6878682df016414c81f1032a01a4023808b0926126c226830f01ae14441998927125e09f40b787fc8a23124c24d844d09b613744908703129a1104401433380d2011c04585230bfa14fc29085fb0a1a035c0698183122e0154220800312c21f440704299966a226c4ab41f180b2136426e80d3061e0a640d381ad00d2011c04585210bf614340f8889d125e060c48a42998926126c22687ff127d07c649088a5129a04a45f4416d8f72077c49040c989ba0aa411a8921114a05fc3b0405982da016406481110f26180a064c0c900b2259a064c0c902da016432280d700d2011c06a893d12d6078c0458271055e148a064c05902da191403480471756022c4af85230bfa16b402c816d01ae01a40f8896f04e225aa02cc16d0c8a01a402384dd05320a3c5bf82a90c0608d412680590f1e035202cc29902da1374154824d046a0a94155828f16fe180c06b8069008e136c18780d500b2078c04585210a4614942fd85fd0bea151c2d685a10a6e03241ca83fb07fa09c408d890484e30b2419940c985fe003c16480c911b101660b684dd0552093411a82a505560a3c5bf860316f6191402388fb1266233c05582710d6214cc07780f30bf6228428687cd00b2062c48642998532256c0b686450532035c26d84d909ba25a449c827d100a0a7623189648533035c0348047061e0a64088896112ba0b2446185af0bea144445f802700a50a660b686451756035c03480470116148c2fe85ad053225844ae82c911850a660b68645175601a4023808b0a4e17a42c885250bea168429185fd0aca14fc06b81f104fa0384007800d17a2066421d81ad053107c629385e90b2214942fa85a10a4217ec2d986450f6e0a7449d416d83e22dfc0b686390212241a31cc16d03e2035426e82a5056601a431c8951125a13741548235008e079c198c08b0a4214942fd85f50a1a155c02383308c7305b44968493093611340f880d501ae136c26c832a82db07c45bf816d0c720424481463982da07c406a892909ba0a9415982a9046a01a402381e70116148429285fb0bea14342ab895106630614028800502d105b60f880d509ba0aa411a82a505662dfc023830f0662022408488f911fe11040c2826d02d90cc618781f101aa137415282ab16fe0cc447c892b05921a340f1891f0f86227c07986388d1b07c45bf88f901aa035c034804701162dd429180f30bfa227c2d687c30666) (ReplayFast.packedGroup 6 0xc5a8887883cb2f8c1568487125e126c249892d089a0792243c09b055a04440348487037f012c26c84dd034e06b40df8529168205ec48d4487855a044403483318096136426e896f034e06b40df8b4302f6247211bc2370533137c26c84dd16d2069a08cc057057e2f8c08880690936124c15283330232232c226829904fa0cc45d885230bfa1594288812f090d144601c84e109be06640d68081161a0d1214cc93f11f624f415681e58912205a08cc057057e0a9427084df09ba074408181190532015c15f82a509c2040c08c812f009609f45f1811100d214242fe852303ca0cc2284c27d00d215945b08199036222ba08ccbe3123e23ec450804b055a03cc08c84ed0e710cce00184d909ba224443f887908c609f440a42a592622d844a6429991f21e9444f423780062d444404119822201a449888a111f603cc04882ad0ab204620f2c08b013e027447e40c192be257427084df09b2229c1a58103067203cc39e40578182000c02b887681830304001888500af015c08ac4dd09b2035c0d540c180d2044446584dd00ae13640d581a7035a1f0c33280d70006030444540d7802e016a060c00310fa223443d887103ca00bc19c80930f6a01d202bc49b0926136426e8057010a04444ae8927126a2584231844d12b6035c22080db1015015e08a80850926000c24d84d909ba113402b888512ba249c4ad89610882118c06080d680af124c24d844d022a021424f805704b6137413e8299125623644b68ba5046e1f6214cc115010a127c249805704b609f426d84d909ba0a6440287d508c60ccc497429984fa0a641528333090f2d844974333846e235c46e8333088217fa152c4e109be136426e87db06521f4c1a5834500722c3214cc00309b2137443e8875179a224208ac49f0926015c12d8935123e233c11b893f0936124c49c844d0a4e139c3f7405780ae0212074c0e9023d030640580d901d21d42042cb8d0d3d015e0428057053203841fb811480af021402b895d12da09f42738bd280af124c24d8757010a0a6422688cb00ae136426e82a5124e256c06089610592110404584630a4a035c40585f501b216843a88301060a1ec2152c27d054a0cc645c8966854b09f44658b611212027404585230bfa14fc59d829d81be029446242998006126c24984d909ba21f4442888b112209f4231844d17b622220b7c7750195045609080e98b3a016a070c775019903064af809d120102fe0018879013a2232042c757000621fc49d891f0096015c05f808b010a24f205fc00310fe247c02585250bea168449c82c90a4e0c041818305072a0174044c0150199019601e8064810b024c5a888a080af015c0f081df124d015e28489348007000c070805701c2000c26e82a9049a19145bf811501a9000e26d84d909ba0224076801b0356136c26e808901da005400d81630182038400180e901aa0c9c08a8b8b16f202dc158815b043a021423181b11155021626d84dd01da02845b880ef018202fc04288bb0c06009c29641658bd214c208ac0bf000603a42b184630ebd022606080bf010a02240708003008e136426e88e311ce060c2c18b55035606b415282a9024e2c5a060c0bf010a02240708003093e124c26e82a505520acc12b816311c623bc06a858308820a6428840bf890e038405f84dd0552093432280c100ae136c26e858301da02845b880ef01c20aa411a82a505562dfc14e81e301a9030605f84dd008e136c0b280ed01420454060808b00d601b40b740c181c213741548235008e148429285fb0bea143429b80c101c21374154824d0482011c02788b111a2161c5b3411589b6137407680a100362dc407780e10552093411a82a5055619140238b7f053a01ac5ba808b022a23220b2c0bf0c8a160a05fc0e1093e124c05f816502c615bc0b6cb5916de0acc12b4165812e025407080030da2237a05fc0e109b6127c24984d909ba02fc15282a9055608d40b2816316e203b45d3825701de006c05082b3035605b414e41658006238c0f388f4817f02fc26d84dd01da028400d8b7101de058c070804709b20a941548ba703560aac11a829d00d6022c29085250bf617d42a38537022e030446440bf817e000c47388e30306000c478806d01c22f2c2c140bf81c2000c023849f0926137415282a9056608d412b80bf02c6234c47888e300da0cc2070c16512ba000c0b280e901c2249c322893508c6258208ac0470a4a17d429b811481c301b4001816511aa23ac45f8b7101de03842b787bb12862ed428785fd0a3614cc085890112be2e2c453833900e514ce07081651286000c47588bf0ade2ed428685fb0a4207640368047011505c6244835a82cb05944b2817102ca000c074864512d2118c49c417182ca038427084df02e2058c2998113021a234446e88d911922e2c46d834b112e122419c86c28a672cd407081650aaa05c600188ee82cb038400180e902e219142c181630ade0c9c2ab858311ee011c0b2893b118201ac013808b0a4217ec286805305330c3c14c416591ee011c036808b0a4217ec2a3850d000603a45b880ef053205945ee84630a660ab408b433386662372193c9491262118c4a6417181c22cd419381710531155626d84dd01da028400d81630ade136426e81ab0aa90c9e249849b089a000c47a858311ce23c44718441064e)) (q (ReplayFast.packedGroup 6 0x8be257822e846712bc119422d895e08b2145c4a909ad0a1e26e828a850313741434279807a0c7a001c003111d096e001888a846f000c44441f98006221a0fbc003110507d6001888083e3000c43f41e5800621ea0efc00310f1076e0018874837f000c439419f800621c20b6c00310ed046623684e4822b17b42b540c180d6044413e80c101bd03a623a834481a7101409040c1833e15a42a140bf8ba2164a048c181030a2702042c00d093e124c042816302d9021600684dd010a0aa2045c0910d3d02160458115011600342498b7f09362d44042844d01820352048c4db09b2024406984d901b202fa069c4d909ba141a060c69f09c2040c26d84d90a721d2405fc75517ae1d4a048c84d03e211f44224085801a124c5bf84e109b6126c26f8103089a03540428463123e23ec450893901e611043a3832906961cea045c00d01222dfc00184e110ee220c43c887d011619943e1887b020621c4060817d01e61c6438b847b1121022e001887d009621dc0068b7f10f2042411a806d10fe077c06a80bf1112022c0fa8bc6818300345bf800310f221dc27084df09b2040c43880f3111a0d2c19c873c8123003426e8b6c80af17ec29e400d8122003400184db09ba015c076801500b6222c442806d16e203bc5c581630006220443a8bc110e221cc0ed8049022600b406080710a3617f42918bb11119030600181ad0362239443f4057801a000c069800d0006030404880570c8a1644006879702c6000c4408bad10ea21e408982ad0006058c43a804900da2dc40778b6281a71e5c44240c18f2e222a048c119001a058c26d849f0926137404880ed003605cc58582548123003400180c1023200340b180d3093e124c0488255050205cc06b80e8812304640068091118e05ca074c1190c8a03a2048c00d012206fa0ecc01d05f106fe08c800d0006222c44880030c8a21fc23181e102c621d40248879021a01b444680bf0116148c2fe85650b5a06fc0fc81ad03360044095832f10f60ce44748870837f148c2fe84fd0006058c43a804900da136c26e826f01da217c44480a110f60b24439812b0066004a08cc00d09b61374076801b0232066626c84dd035504660068163093e124c12d84db09ba03b400a80d30502016c074c003111621fc2318890818302444424057801a058c24f849304b6015c048c4e109b6137402d8b51002a12e202bc0d30502000c26c84dd1116224423187af10fd00360068645010a024400680571286000c4428645126a257427084df16ae016c48981cf0072167401e81af117e229c08c895880af000c02b4091818206fc07481bf033209f4006864501221644088848f093e137c26e82ab05762d5c031805b039e005c01c859d0462076411a894f0b1e17f40f28949118222ac15880f50e3907965b0894d123a04ac28441d984f2114c0bb41bf8122003432280031102222c14c8890833302440068645000621fc49d893109c2137c5ab805b039e00e42ce803d11762284158893702330d3407a833b0e3d030608c895d001a191449a896108c62404001888516a2030208cc119057e003432284d909ba06644a4890512760ab413e87f70fe607944b64199801a046415f81990c8a076413e81bf00b50766498893f11f624f4156848909ce20720dfc4e109b6137c26c84dd0072167401e8539069a1ccc39a83290e61066632280030666220208cc00d0006024402bc0571109024604880031116015c0064091801a015c322800311222d8443f405796ae191426f81fb16a2074a006c00d010a000c08a8876801b015c0348091124e250c4b0895f013e122408c8961124e126c249844d12b6003422080db11d90466001888516ae244c0bd81d900962cfc0d781151269037601d805e812301a402b800302222f8c08c8091111624ac4a4896d12d6012c04f8489011614842fd856d0b66037408f81250b3a0ff40df40dd9292000c44582ab03ee2d5c0bd89188123015c08c809103320a7411b8be3022201a400184dd01ba0a9443e8ba1125a122408f81250b3a0ff402e830506ba16e42ca852b176218141488606854b01a4088805717c604640488199053a08dc074804b0586022c29285f50b42000c446804b11120494164844106021014186888e81bb045406e429d80ae046404882a5033203a414c419997c60444034894d125e25bc025809f0116148c2fe853f0aca06640018115112106fe02e830506b906660018891022201a449f87d1025e06640d681b1115e2e54077829c81232f8c0888069055606fc048823701ba2d445ab84df09b2137424340dd8006136426e887d05862234025808b0912251429081ad0bf606a42b68133177e07da048c06902222f8c0df84df09ba037414c8b57039e024448f890b125a09f40d784890f4d024614c8b57055604440348b5100960ac429488ad123605ec04842998006136426e887f111a09f42318b2681bb126c24984d909ba0c9c3818811089a03720dfc2ab000622444a6892f12de2d5c04f891d053206fc45781af066224fa243c1d501ae06a2048c1b501222d0214cc91d012206d40dfc92f123a012c0bd8b408233015c5f1811100d20464495894912da2414156809b090e06fc14c448792922414156896d057e136426e893b04fa1fcc3fb81e588f61fd208cc057057e046411b829903ca) (q (ReplayFast.packedGroup 6 0x85e10b82808f6f1adc27486b484a303341284217842e086401047b587de0a723d8c4f50e0d1d7627584ed0ddd176e0a18220899305243ae441d8992107425341a5834a0a322e5c4a30501103616b840d0b96176a3d7c25f04411ea602182f68f4f29045298441149916c62d883848ecb051c3b247a5898a09cc129456d8af211b42b64799881e12042214797840208823aec1470eb91e56276874a8f27084414f82888f2300fc03f478f89821132175c3ed05d60a723c4c78909d613a441b4789907213c441d47858f0a1e1e27584ed10611e1641c84f510651dde3bb878509d613a442a47858eee215c27888588eef13b427a84f310dd1dd627684f510d51dce00c81608ec30fa426b475f8972176a3abc0b90c491d4601082190e8f0dd4253473d817218422c9c593139d110e17e84428e4b0b5c58f461990a613ac42845f58172186202cc09900b115060c285f48a43024c290423d8156150206fc02501bd04e609c823c8e4300b439e471b815a032a148c46b052111262248756800b11040024425828e1092152c4e30549175e1e3828a854b0a9424b828a832306442b685d70ab90a9e00d801502c108f611e8176810f021c028416b856a0a9a002c00502d51c56094817d009516763a8859d15210f6e1f38330816b02d41ed432d883a0082163c2c7066e0cb2300c60103061d1a387c70f0e2a1c6c0a387208e2b050c0a287248e1f1c3438a81490e1d1d5e24a8491093612843aacb2f02e917ae22085ea8ea703ec03f408f86c60dfa038c08f00e11d4607b80f114111d261e3845e8e8f05fc556473d81ee023c0394739829208a439ac5c308551cce085811a8e6306c40da899884b72ef40f84085810a096a38fc4ab0e3b11c4581471782fe2ac2004c5a3170a2c4c5c1800901851c0e250849507491b4622f845d08220b0a2bbc57704511ac61f685588d3f0c2c576468d8d1a2a3407a8a128d1b03dc0788a048d130d04272467b85920cb2195c32b12f625cc079897886570cac4bb80f513290cae07b80f112e9004633289c8800b0044002832a8847102c2114665861e0c545754645861e0c54536460793160c1c4c4460588e61392301c39714f5151e16285468c032a8c0c48ac08ad3051c2b445ff82f605fc4e145698ad215b22f7c201028e102c2b684bd0bdd17f6262828a8bf70f9427245f98b5a2d222fac18302fe2aaa2f9c32300c5078602d801702e505ae0f0816a8bdb0b1418482fe8bd7079c0b540398072017a1edc3db01d917a659781728bcb198430d80b90d99178e5268a51072e288a2efc4dd09c9103616b840d08451766107823083b300540ec45d3957a2b3c2318ad48ba3103421285698ad217722e6c463158d16ae1e085aa8b9712e41bf45c7946e28a407989ec8b8711b42bc42238402088a1ddc3e7077516e651980f313c916ce1c085b1844616b627c85c48a0712bc2724055804a014c28180548b57130c14545a181ee03c4503459d81ea285a2cdc13702e9165e02080808b2b06ec040459395de0c5457945918372163e09981a287770eec2ac45278086149a2c4c339066e27c2034c10f015601a22c3c0b301d9161602487948a83043c03485410185160e02180208afb106c26484a68ae302b4067456f839202021f8c3f100f6041a2b6c40b084915ae23485d485f7102c5cf42f185e2006417d456989f208822b2c4a305850dae1b5829c8ac70554118456186d20ab22acc36906610a4620982908aaf047415e4415882e105401040f9817203e22aac1a1064d14a614282a882b700540ad4071822e14a403845539746167a195c3010656011a2a6c419052115261f581068a8f00ac18583010656014a2a2c03900fd150e1ed8afe8a7f00f4586453d82ba057c106822e80eb024c018833d00e9149623585248a73082411645378a0601ca299c1e3170514c615b81fc8a5f0ef41b485848a5b0ffc1ac452b858a0bfa294cba30a91149e16582f68a4b104c1934523885e129a290c33d00e5146e1f683308a23007c0b0450984560582009c0c31626004a26bc4a909c90e36162830084ef135c1c64169804e042402981690a2608741c88b8704ed0b3607f84e485970b3416584a6839700fc0e58343010109660e584e484a3094424c825884db250418041e1809a09b2060c1e10181141e04c88b484e301b41384169814a1ea206fc0670b1101560338bd4808f011c02a4051808e0142029c04700a501a603480de8097012c0b4407580ce01d203bc06700ed066e035819a86030134180407180ce01c2197c06d065d0bfe02682fe86070134181416b809605aa061c0490185031602480c4818f0124063432d80da0cb2039c06700e50676035819c8a0b17e42f1438b8bea0e2a280c5f50a5d0d2e2fd834a89fb17ec2d544f98b2e15f2273c5970ac1135e2e985c68973174c2e1448f8ba61512246c5ed0bc9121e2f685b088db17b42ec44698c02177a233c5950b9911962ca85b8887316542cd43dd8ba217aa1c9c5e90b950e462f4854c869b17f41a6438f8bfa154a1c6c5f30919004e282801287171404009434d89fa004a1a5c4f900250cce05580490ae108c62578230851313741444331895a0e32193c4d908cd0c7e26d83dc858712ac21c42b1895a0e4a156c4ad071d0a96256838a853b12b41c8429989b211a2148c4d908c9) (ReplayFast.packedGroup 6 0xb2c2c1417182e206ba125c3a110d506be29f858913e202742f9805b13f2005429685b7170a16a42e58395019a277a0b8c30713e200f4398416f93d6062404f81dd0912166c0f981af13d1031e0b789df018e05c44f540c78a7e27c445185f313f217b42d18b1316ae279412581e1046a07f415b89ef0226031a125c9e704da05f458589ec82e314fc4f888a30be6018c4fc83050bda05c44fb416f93ee27ec29f89f1058a038445188951126227c17f85a516a622944f58b5702de279411a84cb03fa0adc15c89ef13da07a438a89e7049611241d148a593f6228c29f89f1058a227c17f8171970a16dc19d817091470e542f989f9072e03844ef48a18132011a44fc30f061a0c1c4b989f904f227c21dac3b517a122763158b5712e51cc618280608c57027c0f38183000b0c3c00243b5859227d20b5c3b513c6032c05689e1022205ac4f743b582121c6c4f043b18762275c1878af887630c1c18589dc875f0ebc1d8862b076a1b2a2e3c7310b8d111e2058446822f025408b46478eae1b5a0e6c01700fe0732305c6470c1602e4320489b8b1229c219dc89b14ee0cec4fb489b867a0cdc4fa435d87fe0c341ae489980860be202ac08d00a918be19b835a8c5318a431780b90c11225e04c831906ba2dac02948798b362cdc0e945858b0a002400782fe8eaf1d5c33540e5894608ac106820f059e011401040b3816603921bec37d06121aa2420c25f0c5916762ce88788f9311d458145b98b7228923d6ca0b150a03d451947a381ea2832346c68d0f450c7e1ef831e8f3b269c23189b68f1713d437846538ca61e0633780b90c1d1da62798632818b028c06245118ed21f240a2879c85ef010c28882f6899313243d681430f15179e42087808a17142c2f345c997021722448c4a90e0e12a4385454f8cce13ac335446788ce153a447cb090b511f5608988508e8f02643a3455581721c4a01ac0350aa917a625e87d48ba3051c12f82010ba1091e22685e9048e129a446c4a3045d222e4d183111569090612085e89113059c1038238910f12ac166834308e6165a442c4ad09b60f8427240e787be0fac073488389c60742440c295040e09fa398c8810e6203d4544488181ee1cc243fc0f701e227fa1f6c3ed056121f643e80f501e2284243eca0301ee2a2a3d1c7a313e521ee3cd89e690f327e451880f3147d1ef651580f314711e8e51d80f314591e6e51380f3146909b64f889e713e604a4162830904d91cc650780f1140106c60d887bd02861e8a0d8c147028a1e6a028c02900a1030e03781b30186266c1888aac818706c43988311154d02ae05580c28c4b18942758620869304241a440518312014243bc2c9060121d601280528a3f005400e82f48437007c00e821b0595075e03581d7035e2d0221cc4390a3d21ce09b817290e317ac05880ca90d702b40664865802a017a42fc85502b921762248b37058514b6186852c90b302e4111419f895e067a42bc375074921561378b2c8a7309bc29c4171813e05c22f5cb2f02ed172e1cb85ec8b530b2417f4555858a0c241be82da873316f42d4436781460d9c1cc4349812a045c5dc805283430c7414e416982d206842e5416988de1552024c0f102d100260248008868f0d24271834684db110413685ea907b042c4284747862a00ac02943d981b20f62351c20f045d195608e854884d70bbc41e42678d461954133826a8afb18fc27686328a430564425419f841215f205bc1f5016e067a0f8c2e306da0a720dac4c70e8d06ce0da8ae3144206cc55741b583e206bc0da8a1e83e3286c0d88aa8816f2d5405b81b103e113a6018852084b713a412d4853841608ba0adc01b02b5096e12d866a90a3028c061425b84d218fa0d3c4d9034e096a427c4630335213606682568cab099c32a484b908e08ba109c213094d1ee601380528a831ee44ce85411541212612b80b1094d211e106820f004120f617188448427084c423439d873a129a3dcc83d0f71211e10a802087631aa41d886ac908b1764118820d004120f60c4817b135520ee2658375042a129a3dccabf0a8226f2351c6690f721a8a135c26b0c5120ce262883290730fac26b483788de13642724833842a094a352c2650d4920c605783a4904b11bc26c882387d6139240fc6c907561b6240ec6d709d61b4a385c4eb0e1513be40e84f709de1c2240ec6a109d61a92408c8110da90ece1d986c6902f1acc40ac4eb0d6d204e41184eb1049204635a83a90dc1202e39a822090131f44403c3eb1645201606583a49007133422f47ff894a0cc23fec4f109d21c223fdc36306c220f23adc1470eb51fce27b86b2888711e422147bb8e1613ac38346e78dce13ac375441b87de0cc2196c4c7094e106c196441d883a00823afc3e5063d15661ea83fa877b0ef42ac408f8ebe023a30cc61909da13d442e45758f7615d23e8c7f30fa11d960a487648fef0b6416b881e8feb0b5c35947f389ea13b438447658eca1e823edc1450c511f6620784bd08f21f560b3844486ef007c1bb47d38ebe10aa3e8c6ef09d61bca2d9c20106c616ca3e1c20b04ea08ba3ddc5cf07b11ebe10081430f5d1ec61698b1e890f1ec4378433f867e121c2e042f3802e007c17943a38746129a315c3b107661ab20dbc1ed036d099e13382690c550ebe37886b5075e1b523dcc2650c79))))) (q (q (q (ReplayFast.packedGroup 6 0x11cc25585fa8963136c2fd41f183e212c417788448373272c4e88463137501660dc815500b2158c0f882ef108d176623886d085d70bac11743ab8c2a0eac30b452d828e1e5a290c45905c61482221c73d0d2903d611980f508b1107620e86d2837b1ec436184430d8101662ec81bd0136128c02c42eb894a0baa1cec09d0a5909ae13584ca849309241ce413184e604c20f3c4bd03cd039625280e48bd313743a8419f895e067a221c4bb0885148629082328b971a8c06745c38d0a0eac34345b985ae0b5435c42eb85d6211a1dec3e70779160e0a881d08997132c3da81590b0515ce2b985ad838a02021b7c0cf06de0f6a2d2c831094d0dfe3fd837e8b370b9c158458990f621fc3d18a86816702cc1174373803a0dcc402420d894a083c40241d1841a08c20e7c1d1039d161605c85b08b07054457e44c987de07c4264833106de2c122bac0b7057d089e10182268ae700fc083456d8c7e13ac31d41d18f2207422b3c3df09c9159642f853884ab082413782548487090c12b44ad895a129c2708330810b021405b42438412090c117453d8a7a2d222a9c2151099089e1b080b9044e0e02196c3730659153613286568a7b03642ba452b8c26145605c86568a2311d426b450b815e2d3a1bbc01b06ed110e20784428a1311c41f48502896312c411844cb846212943da44c98ffe08c225aca57130605fc52243e187962caa1b5c3e106d512ce0bf8a7e8963129414e448588e620e222cc7b508af1294117444b8302266a224c45b08831304145443b831226d207ac0430a7903ce26485108017002c2dc40f181e203d40798a3c81e300140788a1481d315145ca83e901d110e62318ae480171eb407b80f113f900262c2800b00110e462598390884f0f9c1584283868222a203ac24d0aa601d2059c28301650c26184876d028a051c3d0441d8c4202e433342e5962a02aa16dc2e505b50e6642d819286370ea458f83990635105627a83ac87bb051c11f43b58f821cdc05c880087671b2405c865c87631b5431180b90cd109b6251826c87470e8c34d43ad8d4218ec1328666850313e414042278b5a089a1d1c63504ca19821cec0af019d0e4625a84b10fc5045e0858116871b13640f040b796f202da1c2c08d10e9012604a8048842b08544244309843a1d920d3c4dd034d0a5e14b8810826705740b08133110502ae08780aa82df05bc1d88311061a0c244ea416f82de0e1418b831313b10e1657a831913a505be0b78af680230044578436d8a860e921aec4750bbd0bfe20585e882df05bc57d42e585ca218c240886885cb11ec23e886085b7219c437847910d90a5e14b83ad07650a5e35483ab0d550a06101822684e3051c2b6822884db1d5412b422d84ea08b424c828a826f12941b6836f160a08c2039c46b026d00c601882db087201ca129c7f710420b544134245899a1dda11fc203101507f633682610d2507ce30e86cf0172198a0f3c8890a1617a20f0c46f09ad067e104819f083906f620a8155013506e60aa81af89c609ac2b28230833b051c11485c3084d05c6255860482df0ec418a89da82bf10642098456826312a42628b2b0f4a0954224839d10d5036e05c85f90709031e17283ec813711cc1614097832e220202cc1530461011e251849504a500de04d819c805706ec0fd4007841608c2002c9f7000a001c4f380c712e6060c01b4023808610dc28481ae800f27dc00280c712e627cc023843b13f6077424480db000e06240c689e513da193459c824513de277c0898058800f025c0638973037a008c003802b00522f444f889e50b4a10dc098857302be06b40f940db818e25cc2868b810769011e4f9800503d6031c4b98b3713ca00a40c481bd0a2a15cc0b789fa800b27ac4f981fd03f605c402389e713ee27ec063897303ce00140bf818513ca27b40dc82b301b6016602c89f4800b031c4b981e10009011e4fd80c712e6011c4fb41bd861e22820b8c9f702e227ca0cec1dd1705031e4fb80c713e505ae183838c806f27cc4f3816b13ca27ec3158973006e018a0b5c89d13f504de20982c2824b0a240d541118802139206dc9ef0226277c08889e1015a04344f1816b057208fc066812505020fcc07640b5812a014a023c1fb035a07f42248895112605c44fa8bcf0b3e16945cd82af07ba09b4225804713d2078c231827100b212140ce827b052e036c4f789e1016a091a023c1ad13ea2f3c2cf8b9b04da169c28b830f03c206e44398137037a27942a687cf00520a7c02389ef074607a44ef811300b109b62cd817513d2049c0cdc1e3109d05c60f0843b018e25cc187817113ce2cdc2cd817902ea07f40fd89e513d2049c0d6802913f627d443c81e308c611cc0cd84590ace09cc5db89ed0316011a0b8c44113f5031e06389e302e227d2004c00905fd078604c809d03c10936183852a812f026c04b81e193c6031c4b94051812e014201bc0c713c602741828323064227e44f8826d07fe0b1401b835d091227ac0fe82ab03c2277c2e58b7d0e65078615580c713c60ffc04e824d08760c042d1839103c2132c08d424d82f2091412682bc806f00dc162809d009a16dc2328b850b9617b418089df072a10ec2cd89e900d604ac0f1838b1776028426580ce818f27cc06389fa8997042c08689df049a27ba1d1c18b02fe27b412289e6835f) (ReplayFast.packedGroup 6 0x6bc0f8405984ea117a028c121095e09d41188051075e0afc24c849f094a090409b40518462129413a8331035e117a014c063012e00a4028827500b203d41e6855710aa118a08bc2070df103d616f845880b3025c028827500b22e641f5811d046615cc32a4059812e014413a8029079a11641c384d107de09d4117849f0a06128c2908233095e03d422d81c7048e0aea028c029012e0f3c02882e908bd014604b8029079e0f4432a83ef08be01640f88159010100a604b802904ea08b414588070926014421a84d707ca2c42028c02904ea1122014c4030052117c21b82328053025c22f84c9052e000c38f87b7012e09bc22f84c908062c740678433095e0a5c0018823086e03bc10e82ab029a27745418ab914f200a405180bb0a0205942a58513022e014454e82b915d104de0dc87690c79025e09b809704ea054c0a8845e82a7074404bc137012e057c0a941e18d661a9c1aa86ac839f0a6423b419f801605fc2c4415f84ea0bac22f4153812e054c09b827508be1b4427181f082a704dc13a809708be05641948afd07a20ab20a6c31b0dde0d4c35e41378466053426c8097026e10dc22f845b0882067c1c481e0826f025c0a6815308be057c09b8159059e212a0a9c14d012e054c0cf845b09b211ac26b83e70485067e22083c70485054e04b814d09b212bc23782b704a905360a68232819303244d5414d812e05340a9819f00860f9c117849f108e0b7c28182e308ed067e04b815307ce0a720a9c243029b08cc0a6815508b505360aa8097029a1d241a7414d82aa0d3c14881cf054a11d404b84df02a6055428f814d15fa067c59c888d0f1e0f4218dc35106ae1b0a152c097095e0c6c5ad82b6839f0a440aa8097039e0b040908345054a117a1a2c749012d0a7622b829c839f0a440a68097095e0dfc1f385df03560d140e7437f85220c6e18d8155069f110422f431b87a204841bf42b787ce1392148c097038e055422f84c105160f1c12ac88507f505be275882c816f02dc4d9831715ad02de18c83131359025e05b809701ba0c6c032827500e6117a05bc097016e0a4422f40b7816e09d411940c9959a0c3c56840b7816e09d43db80b704ea0f3c064843702dd02de42980b6819302dc3e1845e816f02dc22f843502aa054404b815f03460c9a05bc34f019209d415d80b716560aa205bc34f019209d415d84af04aa05540ac8435016d095606482750576025c1e68407071a1412064c09705721644292845f08b61304064828b056e136425783cd09a2101c12a84e5167211ac22d84190f1d0d3e04b834f06fe117c2c18155034614921bfc27505810d3e04b8591069e149422f434f84ea21542f6424582ce16220dcc1b90bfe26940c18aae83732b1421d8aa48303269455c830f156d02460488181030606e2048c09115c210e45734091830a02420dec1bd13660c344d741bd86220c6456d41b3837a26d2059c9b515ba0c3c56f40978ac6018c1a78007012e133414b80b304ba09bc1c884cf0bee16f440183cf00060914284834f08ba10442c184af090e06a40d982d10866140c1ef84cd09e20dfc3c441b3899a0a5c1e786d109c6102415c808303662cc2243c09b08e6139414187ce880705bc3db434f812e200c21b84cd079e12fa122c245012d06f656c830b15b902ce1198097100613341e78297000610d405981bd0806140a0dec12101670b0404b8803086a10dc26683cf052e000c3e681bd0a06100c05941bd824213341e78297016721540de82bd016616720dec60f0c26164c131860881932cb42e54097812e097411980dd012e097411980c908be025c12e8435037a0f3c14b8003090e140c20182c0837b032422f8435086e1f341e7829700061ddc1a7850307be1ad40de87068193025c12e80c9046510060c6818b030a2a7a064c09704ba0324260828b079a100420282c08a0b1594231c22f04160aa2200c097019207ec12e84c105160f340e3822f093e100428140918122271423189b88193025c22d815503f6097442982bb01920aa225fc16f102d02de1e6840700fa02dc2724025804e009400244b795761734561440d8f3a26c208dc09502350cfe154800c86530f9c21a829d093a140a175c2e305de10dc4224011802218ac34f89cc85bf0b7c175431b81ba08ca121c12116e5032613a85390412131459b8242812f025c1d3829704ea17e204bc65d012e1c2c06441bd8daa1b8436286e906a60b4c3d88329067d032632e8707012f032440a80968193025c13f80c9089e06f41b0840d040f13ac37d40c9812e09fc13a885508b617ec429806303ee14240cb80c9037b13ac37140c9819206f20cbc4eb0d0103261b084bf040e065c14a86ff081e11e4064427f89d61b5a0f3c4eb0fd506f6341831b0d15065e10381e7032e09fc0de858c83cf189c0f3864a837b16fc28281bc812f1acc36f88550da60d8413a87090cfa103425b86f90bc217ec2c588530c9e025c34744b7896e0d8420687990df2113c37e465d8cba09d438382750f1519763bb83cd0bf118ae3328307138d032617e80c883cf103c23c81e68c470b5c3e987248c2b2ac44e6817f15a1181621a845a8bf7055411945f98516126411745638ac61c0218dc353063517b615482bc8ac713ac382431b85a60bf418d448b89b6158a174c2e909950e0e24583828ac7)) (q (ReplayFast.packedGroup 6 0x97409b845d0122116c3e8825d098a035402384850936127c025818b020a0eb404782cf05fa11f44b4404b895611cc1f585df09162e6408e854902020fc40e2825705860bcc0ba404785b609743e880d5098a0a2c22d809108e612ac098804b029e05d4128804700c20374045811080c3053c23982c300e6128c03f80151099011e06a83e90a22011c030808a809711cc25581550262097406a84c5051606b403d8235086e019404382f3163a05d407582510116139420388a900961892043c0d507d214440d3808b10f2094203cc0f1151e03c42d08a2e80970cac012804a80e711cc039404b816e0cac2c4800b0252052c2a8838f16ca143c043804a808f055c03c829f008d07e611983b0834f0d04288808b0019011e0a78473008d01e6239801702ae0bb403c807380e61f3a0a7c473082e053c161409184b602420c5c6310cb6099434b409181220b6a082c6370d3a099433140918f7602440fd825d058102460488405165503d6275878c81ab13142eb409181aa03d404840d589e6024604886f109ea035207ac65f04d218ca06ac7070123024414e408f811e18b2048c091089e03d2048c25d16e603540ae8435085e2cac27d813104ba2cdc08285310b1e0c9c048410584ba084206ac1fb01aa2cac0c580f508aa0f341fc813108aa12a459585f304ba0aec0d3871d079a131410983a1045a20ec16180ed09c60414040801702ea07e2109cb2b0be6115417981750425069e0d381e483172cac1e4845b044e136c0c5836a844f2cac1df83fa842705f42b640d584ba090a045c1bf01aa191c20e847b011504065a38100828b1d3c0a287ca83ff1d74323418b965610b40c541f982fa15f20c5c4c509520bbc1c382e30425051605c883481eb186403dc22f0f761f441fa807a811f1534349407b84ba2cb43e8856d01ea0974262828b078e0f2c1d385ab095210840a2808f075a04c40c58b990caa091c2f9807b05e2094c0fc418b831610741c085bb0b9e089c0ff87c6844f051c11341ff8f7e0f64394408f8fa215b4047814483170d8c1b086d8811f0974262828b07960e9c27586b709d609742d5808f028e19aa0a2c7d104ba131414583c7103903d6104825d028a03d416d41458842057412e84c505160f1c1e585ab04820adc1d681ff031605140f68a4504fe196432d86230a2909fe132844284830974262828b07960f1c1d385ab026209fc120841d0da61fec1c085c108da1fd4215427f84fe13ac375875706122c9404785c50ff20a043e242db875a13ac16742278dbe1a3c11386208263137409842cf8c7e1a943354241859e09043b142cf828a05243b542b78c860994320429d882a18cc34c82650cbd062e30882650c19023e16b86230856023c41f417d82fa062a108c1fb0575062e200844b132d061e1f283fa82fb061c0be818b135106be14e8627028e19020b2c1af02c904c6108829f02621e4a128c83304a10ab625084a50aa50a9628d82f5055908be12d820984120974117429d82921f6a14cc64709d610720d3c1a703e90a4603d865484df007c3b9426d8a8a22a4192426b8d7e1b3416986ae813716e404d425584be14b2045cb710115041e0e48106848f19540e488228483051c3cf423389e21072118c601038e267a116c4a1093609b2023c2c302ea011a115c29f0355083623981d48417296c4c3817f149107c63fe87ba83c30ddc59741c78c0226bc0bd89be836b00fc2d641b383661cfc1b28740818f0f1406341b386c60d843a2419f85a61afa0c6c87d0f7a00120c2c14d03c1058e275865082b31bcc27a87088233136408c415589b6159a0a8c2db01a9014627687e6805313ac33e400780c6215402880070fa2155c5b7805100521f4400385ab07d603d40b8845e81eb07ec5cc409181ea02443ba40f58dda0246048856c81cb19d427a867c81371aa435382d90d5d014642a80f5000e00a42d580e5013603d4003802903f60b04028822f094a126431c41378b56117207ac855000e08bc10580f48123024425b85d3031a103205bc0b70b8d03d609085ec81cb001c11940b7865606142c4409b82aa117a02cc0b70365014635180ca808b0424085816d02c6076a003c00709ba09bc19f4007808a12bc02c800700a210cc4114051800e016421b8059008a09d4137802904d60f4c028400780b2011401484af013604741f588230202001c1158431100e0e6c1cf84a6800f001c11883f30b0d026e02c8275005212bc04d822b038d026e02c8045099609d41e9813680a308c424c820c808b0144159800d0089025e37c82d70da5011613a8029095e011411581f0808b09d402c80f504ea014402c8097046204dc1e98045095e10cc088404589460b0c022856f01c9020e0cf832a808b026c041804480a3014402c815902aa05440da820f856a00320dac07d0ae90546028805902a20564014822b04ea12bc0da845c840f0c5c19541b5882206d20f8c059038f05640a8842f038d07460b3861c838f11740dac1b5065a00820d7c64514e20c2c53a41658c0e26320a9c33b113629ba028c05104ea09bc014845d098e08c4252820f02a6032c31c41538052016413a845d0462129424f84af0822054c15f415f92fa05ec4bf4153898e091a09bc27504de00a422e84c7041a08c207ac5d905c20bb4422405184ea01441e98059012f) (q (ReplayFast.packedGroup 6 0x19840a186348003004c0008031153603bc0078a1d01fe03ec18280c90ab60172009c00101de003c50e8ad1002602640164013959e004c56685a90b4e145c00080ef001e287452c87b9005b2d444d5400180622a6c0908ad1002600045668acf124624941fe8033006a28740498339111e0c142f9802c806b15140e3834101d100ce56889ab019200da009c0311536004c090803300260e540008923124a03440438034806f2b3c52c8027013203c40298acb0a2e11941ac8335067222a450e403587b62b4c0188a9b14b2047c068886b0f262cac42a8a95063e0ec41d5881f01b2170a019c0130062034c54d4013872a00c454d80010026033443580b1080a00d2009c3950002022456983950002248c492801301a2021c2fe841b052d004e00983950002248c492803301a221ac04380358ebe0fea019c0ef00622a6c0008923124a0fac06880cd001e0c94043801d143a01ec44382cd06860be2009c39501c20006566803115362a040098001072e2b4c06980ef16a2003c50e4001959a2b3c1648a81000200dc18180350a6a0abc197840f08c219ec29d80bf16ba2e8c2d4830500262964051804d00622a6c0368923124a2b542e98483087e11e424080dd154200cc1a68127025a015c54a810f07ae019c02f80ef017608f409f827b00ee06a40208a1c80cf17c42c08067051e08ac11c87f080cf0aac564829b04f606aa02fc03100d22a6a02bc04d159e01b452c80a3059200cc1a6812700622a6c157832f08c219ec1ea830500ae2b24089805f00ce01a6091840515a20c34569406794b200cc5ae8ba300622a6c07780fb0176287409f807680bf0aac14d827b10ca03b202bc285035500d65678acd1502000401b85a9060a0b240098a590146013403680c501561f5411a8a95159203745508033006a0cbc2d7838b025614a455e404183860b3201bca59159e0b242cf85a3055e2c4c19780c501561f5411a8a95159200d629485d2802726ac00080c914b2009c5678acd05922b4404c80530a1a145c5c084fd08ca21dc197808d06b500065408ad1066a29640518acf159a0b240268031153601b419c8337143a2b2c02088a90b2e1d4c07780ff152a043c01a8099013e26ac55f8279037607145698abd15420e5c000812b002500d60878acd159e00d440c810515aa07740f18abf03762af201ac10f14b22b3c566804d00da21441cb8ad304f226ac064802700a6040402b850c806300dc5698acf14b22b44075809d07fe287456a80311356009c0788319016a225c565850d0a2e122402084ff08ca2afc03480810b2a06d40d68abd154204ac0cd4031806e2b4c5688acf14b22b3402f8acb066e00c401a405f8642017a01ac3370069017e0758140806f029401b80eb0282032201bca5901ee26ac013809500a6145c232850d176e02f45668ad101d62874020805f1502042c01b405f817a03ac50e804115a202940338813159a2b3c1648a5901ee26ac013809500a614345c083010976145c2328bb7009a0e9c0368923124a00dc08481bd021a2a5456480ad0ae2093c56a82cb087a0084093834b014e02a413b8366806f2b3c1648b81060201340368b3d006e2afc56a806b08fe2af402f835a81ef02f4052806481d7296407b800e817b2b3c56682c900ce2b2c0b580bd0b6a03ac180804d00da2b4404e862f031606043d9418b88fe2b520b5cacb014a2b3c52c83fd15a2027419b80f106b226ac2da8ba30e42050601c8a1c81d7019c567859f170a16dc05e83fd15a2027419b8358817b2b3c56882af0ab20b1a033cacd159e019c52c40a5863a0292033c395074216a40338a80814b2b2c5678acd05922b4404e8337064626ac3a385470a1a145c27e8465065e03ac046c47915a9019e58a883c80bf0cd42ca403d82921d6a018c5990b6e0e72016cad314b2017c00a803d019a2b2c2b0837c801f003c064800f13562964568802d03420232007c53f15a22b2c00783071599003e5688acb09d214742808b8514b200b4007837b006202ec56684e90a3a16645c28519067a019c02682c5049a05ac16e834b0976050410282fa8063296405180a515022a54435818b1599003e274851d0a02024c0168031001e02f2078c74716d603c2034c33506b1015e0878b8900ae2cf41998069052608d413d82a1159102361c2808d0a6d00de01b8ad483a30b9412641cb8b920eda0e3c545161e2e52080c2ab13560264491892509ca01040e583431542165c2b781c3157e04040eb8abc80630cf401841bd821a042c56482491501069e05780ca83430ce4567418b872a09320c0c10902162a541258a80810b00340428b390c9a05f602381f6808b01140ef417b8852052e25c8382826f14ac3544129886e0bc2045c08b037101ae0358532816706f40594117822e001c32b8841008e19b208bc7f3008e07f43bd41118302222c18c830d133d0416026806d170504060be8540811f12ac04740f1866e141a075c30706b5022e04580eb01e205ec0e38397132103c64cf8397131d03ae30081890306180a045c08b072e29f4259899281ab13ac36f40b789d61e0a048c1d10c1d023e2388b008117071c5564087892e0ab203dc1a10661018620e864708fa07ca023c209008e018403d83a308aa099a030c7d1008e0f8412d87ba808f011c0f8807b0097113c08b40478fa2) (ReplayFast.packedGroup 6 0x21e15f8035169d01ce12e897d03260a9c0f580f680ab1c6c043403f80762cac04f802304ea2024013802108aa130c182825d099a0aac04c854f00ee02a40d6803f02f2001402483a5010e0d7c1b8805512fe0cac04840558406015406f80c50a7a1b2201fc09f04ea06fc22a84a900e609bc01f8259064a0d0417c4073837e2cac03981c909ae0a0c19240b1930205fc52140a9860a0574007897d14a228cc511810b149e0ffc1dc84670235026601d809f04ea2024013802108aa130c12e8b2b16a214fc02483a5093a01e40ae80ab0e1e292c5268a4f144a07445114079800a06b40bc80b100f202a40b3872304e21caa01dc809007501ce0bc809280c32264192403580360a9c0bb8092804720240138021006a01cc595809f02f21154261827509520184159802301262d4429f809880c3130c59584a900c102a602787430e9a1cb439381470aee08042ae80c503261cec0f584750152144203cc68d031a01d403c40739656027c0bc827508aa130c0ae8073056a0acc0498b510c3a0124055c15d001e002a04cc34702a61b02039c1fb057e00ee1fb8120806b2cac40480270042115426184a9006a00ec030c16906e602ac40284a50a860a2201dc80900421154013809f04ea00d40538b2b02f2130c25482b300c2008e15384dd100a150c09a802302c200ec1924061835a024c5a8853f01621e9c0b381470ced00d6595809f02f21154261827502ba00d415a82b301262d440248059800a057402c8a410016024202cc70f0362059c3cd40359656130c01a828900931c6c1b64035894a08644024027804211541828809013e09d412e8b2b004e15840f98653083a179400480a6804f008422a8809013e09d459582d1004e07cc32985e500c200d2013c09f1656130c010832104ea202422a8059060a12a41bc83bd06d22ca41d284e309c21c6c2f58027017e153a013c809013e2cac01381b9134a2a4c15c80491531009e25484cd004e267c4d081cb0b51009e01383b70726144c3dc80b501322c1c54b4059860a0a9c02c83691009016612e81f30ca610742f280090a9d0086404809f04ea2cac06980d901c2008406e8059086e116a02cc56103e604dc329816700b1008604f827500420a6459482830ac1008606181fb013e030c15984c31656033405e807301d60082039cb2b0036032a010c09f0986116c23981d3165609d425487cf033201cc209821b01f6008205ec71b0512129405e40cd813e130c07782750531030e061820d08b5030e261809f04ea2cac0618195019a03bc305854f028603c42bc87af0f0103c608a81b70839033659580cb09522cac26180c3019a1c6c00d8015003a02bc0d285e90826116a066c0cb0036068a061c09f04ea097459580f10e3603fc0d380770196130c066860b026e030c2a740cd86ea007400a80cd0ac103fe146850b050d03c6261809f04ea0974077860b026e153c061807701e212941d240f1898612a426e828d0e06129c1b88afe8187050c101841d03da014c50c804f018503be1b483a481c32cac0bc40d9965605e406984c31012027c13a8b2b0952036403181bf01c203bc40283a5015e03c2077c4c3037e12a4252836901de03a207bcb4f057d03a60b2881681c303a4595809f098609d4031825d01260acc07b880506be12941b885430a9e024414480770a7a038207bc1bf0952005403f807d08ea1a2425f40e988b62cac04f84c300c606fc07b80e905660ae4254810108e6074c07f801b10ae02bc07d871b08260492080c1fb01ed03fe402837115fe020c04840e99656027c15c84c30952116c21b842f01d203ee1ba85a481ef018c0df80930c0a03dc04f827509862cac22d843701f6056c074c8050a8603a207dc4c3085e10dc59583730952053c0ab82bf0bd20aa207bc4a9160d03a640b80e9012103c64028523054d03be21b852681d7005406540e9831a081c2ce40e18dca059c33940d981b201944bf8a6314be0c4440b40d980c6016440b40d38dba2cac338816700c62cac409817901650336256842d0549032603282b0818b051c16c82250af215ec236817a817f051c30c40bd815e201205dc063097d02560a38094816329840028a5f00ea2972004c167040212f42058147084a17542ee857f08d2139c11c823b088a111c0c7811303d207bc00440ad89ea19d2055c01b002a2c842f440a983aa00ec09940a7813e09d42a7409f8bf2027c2a740a5949629441898a4e813f027c0528b2b0cf9029604f8b2b032d027e5958441013e110437f844109d61bf2051c16f105d027e2b6816704be05e4000409d8172185a04ac1430f55024e25a815f0312060c520408d8cfa098435040898e2e2732043c6f50c36091433b40858a7e1582040c1c916e501ee169881680ef1a44275868e80d701ac1f4806309520d74277847509ae0cfc023827303ed01b625483e906ba11d42d5876102aa108410e856d00c6051c0f282a7001a02145a780ed038a076c0b681f5021e0a8a035c1630c9d01a60a38229033a052c2bd406789ea1b2a02fc5e5060a026a02ec1731672073202bc495092208b2029c1ed02860e642ed404d94d6135453c404185aa051c39a8254806f13540fb403585fe15ac211403383621d9c3ac81490edd003e0d7800e8063011c3fe867e805b1fb427587ee802702e43a5400f8c92)))) (q (q (ReplayFast.packedGroup 6 0x965ab8024802307dc02384dd05520aea006c00d07d6004432a803902e200960f88025000500c600c81f6801b00441f58171006200ec22887fd02a20032020c4dd001a0acc0be82a88023004401fc1f100770f2c00140118022003c22f40118522018c40b82f108be004400140378786000a01ac01507b9004600c8010803b00742584031803a2092017c01d06b900b600e87c88057007410a4029803a1392013c3e30dcd009600c803680470d4c40b402185ae205a00fc6cb0bea153a00ec7fd112100662b68015802a153c00c82630f7613bc00dc00700060f2c3e840198062011c00e80190fe2023400183cb00a1006600d8018803b011c00f8047003a045c00183cb0159007e27b84eb0fb9007600c83050037001c00d804709d6023200dc0470d0100662a7801584be011c340825f008e00a2008c4d50021003e1e380028017135400140098a9e2d2403b40038fa2027c00583e700060324004839516560dbc2b68015056a0ae400684d7001e113c0bc86050115003e00583e71656003c001809f002a0ad400684d70572201c0648009072a0dbc2b682750662125c250801902ba022c43981ce80330ae422d844d10e6017200ac00b07ce1022005c8070006003c2b68009013e09d4595800b089e0bc42a78817002a006c00c866e80370ea453985b9033d006635c80410d9900562a785e50ca6051c31180410d71002e04f82750006003c004825d1656002c0f9854f102e1b0433c86cf04020b4c1d485b08017000c007800b16a222a425f400b813e000c007856d00122cac0058b1d00ca0bcc0bb881705fa02cc094823101220ae420480e70105002e05d80038006005422a8b2b00120e5404f800b01a22d44027827507ce0fac229800f0ada097429f801d0032153a00acb570017027c00183e707d60f7c270800f0ada00241ca8b2b0952006c00584d308aa0054136832503b2039c04186248017006c00183df07ce0fac270845300120e5404f8b2b0952002c0bb813902760ddc26984a68017027c5958009057209d42b6809308aa002c2a7401b813e09d4001800f07ce115413780608007102422a8b2b08a6006c0bc8002803704745ab809f0a7e109c5a8804f04ea153c5958009072a0344229800f0ada097400e8019828e006c2f2815280072cac04f8275001215b4229839501a20ae400c854f056a097425480030116135c09e815d0042070441b84270b36085c1688077163608fc2bc86770df21bdc37a848d0fb1006600f801904de05dc02d808a8043027c007827504de2d5c030401d8bc6194c0f985e502ce0642007c09f04ea153c3e883e9001e144404f820f0811003e595809f00120e543e883e901a215b413a84a90042007440480230232031c00785e30ca617942e8861e804700743e88021013e09d4031800f0222205a00ecb2b00120e5406887d108aa018c00e8008804300241ca809f04ea2cac0ae815b08aa033c06e801d811e000e00181db072e08da005c5e50ca6002c2f781f2802b07840b9400b872a0d941d981b2801315b4053800900962cac04f80090982002c2278453101209d412e80150042007401181370ca60804029802500be0b5c0358066804b2024004800b0046130422784531656027c13a801d04ba194c10081471015008e0048453028e008c03280dd014a205a011c8090012002c2608147002a2cac229844f003a0dcc4be87a901d1008600a8147165613041b9844f08a61acc0108369010a1ac42b083bb054a010c0a689a28043027c12e86b304ea008200ac44f08a6027c13a825d16560054359867d00821b0c3588021883a1b4c04b8068802b114c40b84c1089e114c5958015003b0da435885610a3e201200ac09f04ea09745958147002a10ac2ee84f904521e5c3c04015889e114c18582d7062e16e400a806d00cd00560a3815d156d002e0048453013e09745958813014e002c0a386710402088402085790d7611b421582d105ae0fb4363400b8012113c36d40098042115404f800b004209d412e8b2b060a153c33886dd0db6002436f400b8042202401380150015006e2a781470d7d0056297836908aa130c182809f04ea2cac25482ab16521584270832105ce17ac0248805054e00d415c82b300fe020c1058005002a00bc38781ad00360434038401b946a05fc4bd401592fa28cc51280250691002e013802108aa130c404809f04ea2cac254803b007e1c6c0058b510036057400a801d116e21c200dc0210016027c29f8b2b007e00ec404802708aa2d5c00d401d80b202ac30e401b96a21c6c13a825d00f2035c40d401581561c3a005c09f165600fc38d803b004609d440480270042115426184a9037e21c4005815d01260acc10580cb0036005400e80a106ea02bc0d184a700aa107c0588461025e00ac060807d010500ae4bc817f1449002e254809f1656130c01f802704ea20240df88710e3600ec011802108aa097404382b3001600ac3e6806f04160154016854e80ab289c52a827d00ed00b602a8073005a0a5437f4073969215ec247820302ce01cc2b481e680e71f843f4872f01f2051c13e8a4280ab015440784eb1019002e005807680ab059c13887d68017027c13a854f013e09d45958455035a12a426181bf10e21c6c182825d169215e42af8055028e01cc00582a70195002e002800b01bd) (ReplayFast.packedGroup 5 0x1c42012c1f108a6002c00b800d001e0064535802300221df4012802d0d9500960f8801b0032003c227804702ba00f4523401f83e2011c00183a70042036c2758778802707c4008800b08a600340238003074e003c09884eb0e321dfc3b88021040200642c2401183e2002c22780f4801707c4227800d0036003c0058011028a13b40038047001e004c365401183e2003c0058007003e114c0068047003613ac1da801100cd002e0f8800b03e2114c227800d008e050c0a38025004e18640118649005a1afa013c1f1002a000c1d3804c804b07c40238147089e003400d800f000e051401280b90f0d00960f8800d008e051c227800f0036001c3ca8144803f07c4227800d008e006c007801f028e00940038145004e02e43ca4027801e1e1a012c1f1008e007c0a3844f001e13d436681f1008e051c0988015089e114c006801b001e009401987e5005a0bc43ef807b14cd00960f88015008e051c22784dd08a6000c1d3801b0402088c2d985b10af601ec25c838106c200940798027105500960f88047028e16ac01880950a2220a200fc1f1003a002e00a844f08a6006c0078a4705ee0374005401d801a006c0078007003d005e003800d008e003c2aa86ca8023008401a400d801a04743ae800d023a0562006c019003a003400880dd001e04a4017400d83e2004400e800f16e600340128019002e0bc4179844f02ea00fc000401796e600340088025003a07c400c8017030a15b4227847310ba1852012c01100c5005e023800f030a00945768a71043e2aca008cb73002e00440158029020500ae0f880370076061a00bc1f1006e00ec00b85590071005e0f882bd0582006401b886b08a6000c1548057064607dc0fd801709c6041a00bc1f1098a135c00b80fd008221e4015401d803a2dca016c3e90059011e00d854e805b07c42888063005901164c2804714d1006e00d81f0803f13d400f402d801e00b40df400f83e2003c3e8403f8ada0614044402f807e00bc4e3804715d500be02580451391002e0058a66804f009c017403f95da27340248af0804b0094135400b930a01245344007807e013c003800b053100b600381f90c52000c26a802c801707c408e865507d600ec0318019001607dc014c2c1010200a2027c00f03e1012e183881680930c2c40b4047861e205a022c315102d010e17e881680830f54076403981c61b9a018c3df0dcd00b600a81f6804b108404d401d802200b200bc01d0dcd004601284df002e07545a8801703ea0044107804505460afa00bc4df004a136426e80410f9e00e400b82b900b600c2020cb51008100e627084df09b213743e788c70205)) (q (ReplayFast.packedGroup 3 0x160f8800d008e005c01b809d03e2005c22a81f1008e005c01b803b00220064001801f035a0c8c18e8a6b130a29a45338075000a008452381470bce13d44214021803200340058b370f9a00040c18a64803f07c400b80370022006c00c804702ba02545234017802e0354371401783e2006c007800d00060f040ff81f1002b000c00c83a70027013400c80630089004631d81f1000602dc1e0857c801707c4005844f0df207c4008801b001e0034005841d0c7600542278453008e051c0108a4705ee299a008c00f0da6002e27a81f1001a011c005801308a6005c008801914d6008c0128021003e1ce43868713005a) (q (ReplayFast.packedGroup 2 0x1354006801b001e000400e841c800315b40f88005000e0d8400d8019001600340238003074e00441c085c509f2002409881790002024442c80e4802307c400c8003074e00ec009400783e2001400c800f00161b3c003803b008629a2003c00f0f0900160078005014607c401b80150036003c006800703fd) (ReplayFast.packedGroup 0 0x27781f10006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19206 : (runProg 6 (evenMask 217) (s19206,get4 s19206 0) p19206).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4725 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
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
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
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
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  intro h12 h64 h74 h76 h79 h84 h94 h103 h111 h116 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u103 (R u71 Z322 71) 103)
  have u69 := (R u103 (R u71 Z326 71) 103)
  have u67 := (R u103 (R u71 Z329 71) 103)
  have u87 := (R u103 (R u71 Z332 71) 103)
  have u39 := (R u103 Z1977 103)
  have u104 := (R u111 (R u103 (R u71 Z2012 71) 103) 111)
  have u101 := (R u111 (R u103 (R u71 Z2018 71) 103) 111)
  have u99 := (R u111 (R u103 (R u71 Z2021 71) 103) 111)
  have u119 := (R u111 (R u103 (R u71 Z2023 71) 103) 111)
  have u47 := (R u111 Z2401 111)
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
  have good : Claims4 f s19206 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5550 u127 127),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u57 Z1239 57),Z6922,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u111 Z2481 111),Z3881⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z5988,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R (R Z1470 u30 30) u61 61),Z7217,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2836,(R (R (R Z4812 u12 12) u76 76) u127 127)⟩,⟨⟨(R (R Z701 u74 74) u94 94),Z6316,(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,(R Z1788 u39 39),Z3321,(R (R (R Z4898 u12 12) u76 76) u120 120)⟩,⟨⟨Z975,(R Z6736 u74 74),Z975,Z975⟩,(R (R Z2159 u46 46) u58 58),Z3574,(R Z5158 u84 84)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z5669 u120 120),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R (R Z1310 u30 30) u58 58),Z6988,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,Z2560,(R (R (R Z4748 u12 12) u76 76) u120 120)⟩,⟨⟨Z387,Z6056,Z387,Z387⟩,⟨(R (R Z1600 u79 79) u87 87),Z7491,(R (R Z1600 u79 79) u87 87),(R (R Z1600 u79 79) u87 87)⟩,(R u121 Z2961 121),(R (R (R Z4835 u12 12) u76 76) u120 120)⟩,⟨⟨(R (R (R Z806 u72 72) u76 76) u79 79),Z6408,(R (R (R Z806 u72 72) u76 76) u79 79),(R (R (R Z806 u72 72) u76 76) u79 79)⟩,(R u116 Z1860 116),Z3382,Z4931⟩,⟨⟨Z1058,(R Z6800 u101 101),Z1058,Z1058⟩,(R u111 Z2222 111),Z3645,(R Z5207 u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5796,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1372,(R Z7082 u74 74),Z1372,Z1372⟩,Z2632,(R (R Z4768 u12 12) u76 76)⟩,⟨⟨(R Z514 u12 12),(R (R Z6148 u74 74) u101 101),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z7581 u99 99),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,(R u121 Z3046 121),(R (R Z4854 u12 12) u76 76)⟩,⟨⟨Z873,Z6496,Z873,Z873⟩,Z1968,Z3445,Z5013⟩,⟨⟨Z1109,(R Z6833 u101 101),Z1109,Z1109⟩,Z2274,Z3712,(R Z5339 u127 127)⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),Z5864,(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨Z1399,(R (R Z7102 u74 74) u104 104),Z1399,Z1399⟩,Z2719,(R (R Z4793 u12 12) u76 76)⟩,⟨⟨Z625,Z6240,Z625,Z625⟩,⟨Z1744,Z7633,Z1744,Z1744⟩,(R u126 Z3198 126),(R (R Z4874 u12 12) u76 76)⟩,⟨⟨(R Z914 u84 84),(R Z6600 u119 119),(R Z914 u84 84),(R Z914 u84 84)⟩,(R u57 Z2086 57),Z3515,(R Z5069 u84 84)⟩,⟨⟨(R u7 Z1143 7),(R Z6885 u74 74),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u126 Z2380 126),Z3786,(R Z5470 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5565 u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u121 Z1265 121),Z6928,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R (R Z2506 u104 104) u128 128),(R (R (R Z4733 u12 12) u76 76) u84 84)⟩,⟨⟨(R u7 Z314 7),(R Z6004 u99 99),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1496 u94 94),Z7297,(R Z1496 u94 94),(R Z1496 u94 94)⟩,Z2888,(R (R Z4818 u12 12) u76 76)⟩,⟨⟨(R u7 Z707 7),(R Z6348 u119 119),(R u7 Z707 7),(R u7 Z707 7)⟩,Z1820,Z3328,(R (R (R (R Z4902 u12 12) u76 76) u120 120) u127 127)⟩,⟨⟨Z982,(R Z6740 u74 74),Z982,Z982⟩,Z2173,Z3589,(R (R Z5171 u84 84) u127 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5719,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z7058 u74 74),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,(R (R Z2585 u54 54) u58 58),(R (R (R Z4752 u12 12) u76 76) u84 84)⟩,⟨⟨(R u1 Z396 1),(R Z6076 u99 99),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u127 127),Z7508,(R (R (R Z1605 u79 79) u87 87) u127 127),(R (R (R Z1605 u79 79) u87 87) u127 127)⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z4839 u12 12) u76 76)⟩,⟨⟨(R u1 Z814 1),(R Z6424 u99 99),(R u1 Z814 1),(R u1 Z814 1)⟩,Z1879,Z3388,(R Z4949 u120 120)⟩,⟨⟨(R Z1074 u69 69),Z6807,(R Z1074 u69 69),(R Z1074 u69 69)⟩,Z2244,Z3653,Z5243⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5831 u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1379,(R Z7086 u74 74),Z1379,Z1379⟩,(R u116 Z2643 116),(R (R Z4778 u12 12) u76 76)⟩,⟨⟨Z519,Z6176,Z519,Z519⟩,⟨(R u1 Z1672 1),Z7588,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u121 Z3059 121),(R (R Z4860 u12 12) u76 76)⟩,⟨⟨Z882,(R Z6512 u101 101),Z882,Z882⟩,(R (R Z1973 u101 101) u104 104),Z3470,Z5032⟩,⟨⟨Z1118,(R Z6841 u99 99),Z1118,Z1118⟩,Z2282,Z3725,Z5397⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5869 u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1409,(R (R Z7130 u74 74) u99 99),Z1409,Z1409⟩,(R (R Z2771 u101 101) u119 119),(R (R Z4797 u12 12) u76 76)⟩,⟨⟨(R (R Z649 u69 69) u79 79),Z6256,(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨Z1755,(R Z7723 u104 104),Z1755,Z1755⟩,(R u64 (R u62 Z3265 62) 64),(R (R Z4881 u12 12) u76 76)⟩,⟨⟨Z938,(R (R Z6652 u99 99) u119 119),Z938,Z938⟩,(R u121 Z2112 121),Z3522,(R Z5081 u84 84)⟩,⟨⟨(R u7 Z1149 7),(R Z6889 u74 74),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u126 Z2388 126),Z3823,(R Z5496 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5581 u120 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u121 Z1274 121),Z6938,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u121 Z2535 121),(R (R Z4738 u12 12) u76 76)⟩,⟨⟨(R u7 Z337 7),(R Z6028 u119 119),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1557,Z7303,Z1557,Z1557⟩,(R u121 Z2951 121),(R (R (R Z4825 u12 12) u76 76) u127 127)⟩,⟨⟨(R u7 Z719 7),Z6364,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1827,Z3353,(R Z4910 u84 84)⟩,⟨⟨(R Z994 u52 52),Z6751,(R Z994 u52 52),(R Z994 u52 52)⟩,(R Z2187 u74 74),Z3610,(R (R Z5184 u84 84) u120 120)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5771 u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1339 u74 74) u94 94),(R Z7064 u74 74),(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,Z2593,(R (R (R Z4759 u12 12) u76 76) u84 84)⟩,⟨⟨(R u65 Z428 65),(R Z6104 u74 74),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1623,(R Z7526 u104 104),Z1623,Z1623⟩,(R u57 Z3019 57),(R (R Z4845 u12 12) u76 76)⟩,⟨⟨(R u65 Z840 65),Z6452,(R u65 Z840 65),(R u65 Z840 65)⟩,(R Z1895 u39 39),Z3417,Z4968⟩,⟨⟨Z1079,(R Z6812 u101 101),Z1079,Z1079⟩,Z2254,Z3675,(R Z5307 u120 120)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z5840 u120 120),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1388,(R Z7091 u74 74),Z1388,Z1388⟩,(R u116 Z2695 116),(R (R (R Z4783 u12 12) u76 76) u127 127)⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u79 79),Z6192,(R (R (R Z544 u67 67) u76 76) u79 79),(R (R (R Z544 u67 67) u76 76) u79 79)⟩,⟨Z1712,(R Z7592 u104 104),Z1712,Z1712⟩,(R u116 Z3105 116),(R (R Z4864 u12 12) u76 76)⟩,⟨⟨Z899,(R Z6544 u99 99),Z899,Z899⟩,Z2041,Z3488,Z5047⟩,⟨⟨(R Z1126 u94 94),(R Z6847 u119 119),(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R Z2293 u76 76),Z3756,(R Z5414 u127 127)⟩⟩,⟨⟨⟨Z268,Z5956,Z268,Z268⟩,⟨Z1424,(R (R Z7147 u74 74) u104 104),Z1424,Z1424⟩,(R u126 Z2815 126),(R (R Z4804 u12 12) u76 76)⟩,⟨⟨Z653,(R Z6272 u101 101),Z653,Z653⟩,⟨Z1759,(R (R Z7749 u99 99) u104 104),Z1759,Z1759⟩,(R u64 (R u62 Z3275 62) 64),(R (R Z4887 u12 12) u76 76)⟩,⟨⟨Z958,(R Z6700 u119 119),Z958,Z958⟩,(R u121 Z2121 121),Z3547,(R (R Z5101 u84 84) u127 127)⟩,⟨⟨Z1203,(R Z6893 u74 74),Z1203,Z1203⟩,(R u126 Z2394 126),Z3835,(R (R Z5507 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5647 u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u121 Z1280 121),Z6948,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u121 Z2544 121),(R (R Z4744 u12 12) u76 76)⟩,⟨⟨(R u7 Z341 7),Z6040,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1574,Z7407,Z1574,Z1574⟩,(R u121 Z2957 121),(R (R Z4831 u12 12) u76 76)⟩,⟨⟨Z782,(R Z6380 u101 101),Z782,Z782⟩,Z1836,Z3372,(R (R Z4920 u84 84) u127 127)⟩,⟨⟨Z1044,Z6794,Z1044,Z1044⟩,(R Z2212 u47 47),Z3635,(R (R (R Z5191 u84 84) u120 120) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5787 u120 120) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1363,(R Z7074 u74 74),Z1363,Z1363⟩,Z2611,(R (R (R Z4764 u12 12) u76 76) u84 84)⟩,⟨⟨Z459,(R Z6120 u74 74),Z459,Z459⟩,⟨Z1649,(R Z7557 u104 104),Z1649,Z1649⟩,(R u57 Z3031 57),(R (R Z4849 u12 12) u76 76)⟩,⟨⟨(R u65 Z851 65),(R Z6468 u99 99),(R u65 Z851 65),(R u65 Z851 65)⟩,Z1928,Z3427,(R Z4990 u127 127)⟩,⟨⟨Z1103,Z6818,Z1103,Z1103⟩,(R Z2267 u12 12),Z3696,(R (R Z5311 u120 120) u127 127)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z5852 u127 127),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1392,(R Z7097 u74 74),Z1392,Z1392⟩,(R (R u116 (R Z2714 u84 84) 116) u120 120),(R (R Z4789 u12 12) u76 76)⟩,⟨⟨Z609,(R Z6212 u101 101),Z609,Z609⟩,⟨Z1729,Z7608,Z1729,Z1729⟩,(R u126 (R u121 Z3155 121) 126),(R (R Z4868 u12 12) u76 76)⟩,⟨⟨Z910,Z6572,Z910,Z910⟩,(R Z2052 u39 39),Z3503,(R Z5058 u84 84)⟩,⟨⟨(R u7 Z1135 7),(R (R Z6864 u99 99) u104 104),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R (R (R Z2318 u46 46) u47 47) u61 61),Z3780,Z5426⟩⟩,⟨⟨⟨Z292,Z5972,Z292,Z292⟩,⟨(R (R Z1444 u76 76) u84 84),(R (R Z7163 u74 74) u104 104),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,Z2826,(R (R Z4808 u12 12) u76 76)⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z6300,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1763,(R Z7808 u104 104),Z1763,Z1763⟩,Z3317,(R (R (R Z4891 u12 12) u76 76) u120 120)⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R Z6732 u74 74),(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,Z2136,Z3568,(R (R Z5114 u84 84) u127 127)⟩,⟨⟨(R (R (R Z1229 u72 72) u84 84) u87 87),(R Z6897 u74 74),(R (R (R Z1229 u72 72) u84 84) u87 87),(R (R (R Z1229 u72 72) u84 84) u87 87)⟩,(R u111 (R u103 Z2438 103) 111),Z3861,(R Z5531 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5561,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u57 Z1242 57),Z6924,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u111 Z2484 111),(R (R (R Z3979 u12 12) u76 76) u84 84)⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z5992,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1485,(R Z7283 u104 104),Z1485,Z1485⟩,Z2838,(R (R Z4815 u12 12) u76 76)⟩,⟨⟨(R Z702 u94 94),(R Z6324 u99 99),(R Z702 u94 94),(R Z702 u94 94)⟩,(R Z1791 u39 39),Z3322,(R (R Z4899 u12 12) u76 76)⟩,⟨⟨Z976,(R Z6737 u74 74),Z976,Z976⟩,(R (R Z2161 u46 46) u58 58),Z3575,(R (R Z5164 u84 84) u127 127)⟩⟩,⟨⟨⟨Z35,(R Z5677 u120 120),Z35,Z35⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z7039 u74 74),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z4749 u12 12) u76 76)⟩,⟨⟨(R u1 Z389 1),Z6060,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1602 u79 79) u127 127),(R Z7494 u99 99),(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,(R u121 Z2962 121),(R (R Z4836 u12 12) u76 76)⟩,⟨⟨(R (R Z808 u72 72) u79 79),Z6410,(R (R Z808 u72 72) u79 79),(R (R Z808 u72 72) u79 79)⟩,(R u116 Z1864 116),Z3384,Z4937⟩,⟨⟨(R (R Z1070 u69 69) u87 87),(R Z6801 u104 104),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,(R u111 Z2228 111),Z3647,Z5216⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5804 u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1373,(R Z7083 u74 74),Z1373,Z1373⟩,(R Z2634 u52 52),(R (R Z4771 u12 12) u76 76)⟩,⟨⟨(R Z515 u12 12),(R (R Z6152 u74 74) u104 104),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1659,(R Z7582 u101 101),Z1659,Z1659⟩,(R u121 Z3047 121),(R (R (R Z4856 u12 12) u76 76) u120 120)⟩,⟨⟨Z875,Z6500,Z875,Z875⟩,Z1969,Z3446,Z5016⟩,⟨⟨Z1112,Z6835,Z1112,Z1112⟩,Z2276,Z3713,Z5348⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),(R Z5866 u120 120),(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84)⟩,⟨Z1403,(R Z7103 u74 74),Z1403,Z1403⟩,Z2735,(R (R Z4794 u12 12) u76 76)⟩,⟨⟨Z635,Z6244,Z635,Z635⟩,⟨Z1746,Z7639,Z1746,Z1746⟩,(R u126 Z3207 126),(R (R (R Z4875 u12 12) u76 76) u127 127)⟩,⟨⟨(R Z916 u84 84),(R Z6604 u99 99),(R Z916 u84 84),(R Z916 u84 84)⟩,(R u57 Z2089 57),Z3517,(R (R Z5070 u84 84) u120 120)⟩,⟨⟨(R u7 Z1145 7),(R Z6886 u74 74),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u126 Z2382 126),Z3787,(R Z5480 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5577,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u121 Z1268 121),Z6932,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u57 Z2509 57),(R (R Z4734 u12 12) u76 76)⟩,⟨⟨(R (R u7 Z317 7) u39 39),(R Z6008 u101 101),(R (R u7 Z317 7) u39 39),(R (R u7 Z317 7) u39 39)⟩,⟨(R Z1497 u94 94),Z7299,(R Z1497 u94 94),(R Z1497 u94 94)⟩,(R u57 Z2945 57),(R (R Z4821 u12 12) u76 76)⟩,⟨⟨(R u7 Z710 7),Z6352,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1822,Z3339,(R (R (R Z4903 u12 12) u76 76) u127 127)⟩,⟨⟨Z984,(R (R Z6741 u74 74) u99 99),Z984,Z984⟩,Z2183,Z3591,(R Z5172 u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5732,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1316,(R Z7060 u74 74),Z1316,Z1316⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z4755 u12 12) u76 76) u84 84)⟩,⟨⟨(R u1 Z398 1),(R Z6080 u101 101),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1606,Z7512,Z1606,Z1606⟩,(R u126 (R u121 Z2996 121) 126),(R (R Z4840 u12 12) u76 76)⟩,⟨⟨(R u1 Z817 1),(R Z6428 u101 101),(R u1 Z817 1),(R u1 Z817 1)⟩,Z1888,Z3390,Z4960⟩,⟨⟨(R (R Z1075 u69 69) u87 87),Z6808,(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,Z2245,Z3661,Z5279⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5832 u120 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1381,(R Z7087 u74 74),Z1381,Z1381⟩,(R u116 Z2648 116),(R (R Z4779 u12 12) u76 76)⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),Z6180,(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,⟨(R u65 Z1694 65),Z7589,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u121 Z3060 121),(R (R Z4861 u12 12) u76 76)⟩,⟨⟨Z887,(R Z6516 u104 104),Z887,Z887⟩,(R (R Z1974 u101 101) u104 104),Z3471,Z5036⟩,⟨⟨Z1121,(R Z6842 u101 101),Z1121,Z1121⟩,Z2285,Z3729,(R Z5407 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5870 u120 120) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1412,(R (R Z7132 u74 74) u104 104),Z1412,Z1412⟩,(R u126 Z2803 126),(R (R (R Z4798 u12 12) u76 76) u127 127)⟩,⟨⟨(R Z650 u69 69),Z6260,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1756,(R Z7741 u99 99),Z1756,Z1756⟩,(R u64 (R u62 Z3266 62) 64),(R (R (R Z4882 u12 12) u76 76) u127 127)⟩,⟨⟨Z940,(R (R Z6656 u101 101) u104 104),Z940,Z940⟩,(R u121 Z2115 121),Z3531,(R (R Z5085 u84 84) u120 120)⟩,⟨⟨Z1182,(R Z6890 u74 74),Z1182,Z1182⟩,(R u126 Z2390 126),Z3824,(R Z5498 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5583 u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u121 Z1276 121),(R Z6939 u99 99),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u121 Z2538 121),(R (R Z4739 u12 12) u76 76)⟩,⟨⟨(R u7 Z338 7),(R Z6030 u74 74),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1564,Z7316,Z1564,Z1564⟩,(R u121 Z2954 121),(R (R Z4826 u12 12) u76 76)⟩,⟨⟨(R u7 Z722 7),Z6368,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1829,Z3355,(R Z4914 u84 84)⟩,⟨⟨(R Z996 u52 52),Z6753,(R Z996 u52 52),(R Z996 u52 52)⟩,(R Z2188 u74 74),Z3611,(R (R Z5186 u84 84) u127 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5773 u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1340 u74 74) u94 94),(R Z7068 u74 74),(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,(R u116 Z2598 116),(R (R (R Z4761 u12 12) u76 76) u84 84)⟩,⟨⟨(R u65 Z430 65),(R Z6108 u74 74),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1637,(R Z7541 u104 104),Z1637,Z1637⟩,(R u57 Z3021 57),(R (R (R Z4846 u12 12) u76 76) u120 120)⟩,⟨⟨(R u65 Z843 65),Z6456,(R u65 Z843 65),(R u65 Z843 65)⟩,(R Z1897 u39 39),Z3422,Z4971⟩,⟨⟨Z1082,(R Z6813 u104 104),Z1082,Z1082⟩,Z2256,Z3689,Z5308⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z5842 u127 127),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1389,(R (R Z7094 u74 74) u119 119),Z1389,Z1389⟩,(R u116 Z2700 116),(R (R Z4784 u12 12) u76 76)⟩,⟨⟨Z599,Z6196,Z599,Z599⟩,⟨Z1723,Z7593,Z1723,Z1723⟩,(R u116 Z3106 116),(R (R (R Z4865 u12 12) u76 76) u120 120)⟩,⟨⟨Z907,(R Z6548 u101 101),Z907,Z907⟩,Z2042,Z3489,(R Z5051 u120 120)⟩,⟨⟨(R Z1127 u94 94),(R Z6856 u99 99),(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R Z2294 u76 76),Z3763,Z5420⟩⟩,⟨⟨⟨Z269,(R Z5960 u74 74),Z269,Z269⟩,⟨Z1427,(R Z7148 u74 74),Z1427,Z1427⟩,(R u126 Z2816 126),(R (R Z4805 u12 12) u76 76)⟩,⟨⟨Z654,(R Z6276 u104 104),Z654,Z654⟩,⟨Z1760,(R Z7759 u104 104),Z1760,Z1760⟩,(R u64 (R u62 Z3276 62) 64),(R (R (R Z4888 u12 12) u76 76) u127 127)⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R Z6713 u74 74),(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,(R u121 Z2123 121),Z3550,(R Z5107 u84 84)⟩,⟨⟨Z1205,(R (R Z6894 u74 74) u99 99),Z1205,Z1205⟩,(R u111 Z2428 111),Z3840,Z5517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5648,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1282,Z6955,Z1282,Z1282⟩,(R u121 Z2547 121),(R (R Z4745 u12 12) u76 76)⟩,⟨⟨(R u7 Z342 7),Z6044,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1577,Z7413,Z1577,Z1577⟩,(R u121 Z2958 121),(R (R Z4832 u12 12) u76 76)⟩,⟨⟨(R Z783 u12 12),(R Z6384 u104 104),(R Z783 u12 12),(R Z783 u12 12)⟩,(R Z1839 u52 52),Z3373,Z4921⟩,⟨⟨Z1046,Z6795,Z1046,Z1046⟩,(R u111 Z2216 111),Z3641,Z5193⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5788 u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1365,(R (R Z7075 u74 74) u99 99),Z1365,Z1365⟩,Z2613,(R (R (R (R Z4765 u12 12) u76 76) u84 84) u120 120)⟩,⟨⟨(R Z461 u12 12),(R Z6124 u74 74),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R Z1654 u94 94) u128 128),Z7567,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,(R u57 Z3032 57),(R (R Z4850 u12 12) u76 76)⟩,⟨⟨(R u65 Z853 65),(R Z6472 u101 101),(R u65 Z853 65),(R u65 Z853 65)⟩,Z1931,Z3428,Z5007⟩,⟨⟨Z1105,Z6819,Z1105,Z1105⟩,Z2269,Z3707,(R Z5312 u127 127)⟩⟩,⟨⟨⟨(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R Z5857 u120 120),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84)⟩,⟨Z1393,(R Z7098 u74 74),Z1393,Z1393⟩,(R (R u116 (R Z2715 u84 84) 116) u120 120),(R (R Z4790 u12 12) u76 76)⟩,⟨⟨Z615,(R Z6216 u104 104),Z615,Z615⟩,⟨Z1734,(R (R Z7613 u99 99) u104 104),Z1734,Z1734⟩,(R u126 (R u121 Z3156 121) 126),(R (R Z4870 u12 12) u76 76)⟩,⟨⟨(R Z911 u84 84),(R Z6576 u99 99),(R Z911 u84 84),(R Z911 u84 84)⟩,(R Z2053 u39 39),Z3505,(R Z5063 u84 84)⟩,⟨⟨(R u7 Z1137 7),(R Z6865 u99 99),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u111 Z2334 111),Z3782,Z5427⟩⟩,⟨⟨⟨Z293,Z5976,Z293,Z293⟩,⟨Z1447,Z7202,Z1447,Z1447⟩,Z2827,(R (R Z4809 u12 12) u76 76)⟩,⟨⟨Z680,Z6304,Z680,Z680⟩,⟨Z1764,(R (R Z7823 u99 99) u104 104),Z1764,Z1764⟩,Z3318,(R (R (R Z4893 u12 12) u76 76) u127 127)⟩,⟨⟨Z971,(R Z6733 u74 74),Z971,Z971⟩,Z2145,Z3569,(R Z5115 u84 84)⟩,⟨⟨(R (R (R (R Z1231 u72 72) u84 84) u87 87) u120 120),(R (R Z6900 u74 74) u119 119),(R (R (R (R Z1231 u72 72) u84 84) u87 87) u120 120),(R (R (R (R Z1231 u72 72) u84 84) u87 87) u120 120)⟩,(R (R u111 (R Z2450 u79 79) 111) u127 127),Z3866,Z5537⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5562,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u57 Z1244 57),(R Z6925 u99 99),(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R u111 Z2487 111),(R Z4409 u120 120)⟩,⟨⟨(R u7 Z304 7),Z5996,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1487,Z7293,Z1487,Z1487⟩,(R Z2851 u39 39),(R (R Z4816 u12 12) u76 76)⟩,⟨⟨(R (R Z703 u74 74) u94 94),(R Z6328 u101 101),(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,Z1818,Z3323,(R (R (R Z4900 u12 12) u76 76) u127 127)⟩,⟨⟨Z978,(R Z6738 u74 74),Z978,Z978⟩,(R (R Z2162 u46 46) u58 58),Z3579,(R Z5168 u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5679 u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1312 u58 58),(R Z7054 u74 74),(R Z1312 u58 58),(R Z1312 u58 58)⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z4750 u12 12) u76 76) u127 127)⟩,⟨⟨(R u1 Z392 1),Z6064,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u127 127),Z7497,(R (R (R Z1603 u79 79) u87 87) u127 127),(R (R (R Z1603 u79 79) u87 87) u127 127)⟩,(R u121 Z2963 121),(R (R (R Z4837 u12 12) u76 76) u127 127)⟩,⟨⟨(R (R (R Z809 u72 72) u76 76) u79 79),Z6412,(R (R (R Z809 u72 72) u76 76) u79 79),(R (R (R Z809 u72 72) u76 76) u79 79)⟩,(R (R Z1866 u99 99) u104 104),Z3385,Z4946⟩,⟨⟨(R (R Z1072 u69 69) u87 87),Z6802,(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,(R Z2239 u99 99),Z3649,Z5222⟩⟩,⟨⟨⟨(R Z87 u74 74),Z5828,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1375,(R Z7084 u74 74),Z1375,Z1375⟩,(R Z2635 u52 52),(R (R Z4772 u12 12) u76 76)⟩,⟨⟨(R Z517 u12 12),(R (R Z6168 u74 74) u119 119),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u1 Z1663 1),Z7584,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 Z3048 121),(R (R Z4857 u12 12) u76 76)⟩,⟨⟨Z877,Z6504,Z877,Z877⟩,(R (R Z1971 u101 101) u104 104),Z3456,Z5021⟩,⟨⟨Z1114,(R Z6838 u119 119),Z1114,Z1114⟩,Z2279,Z3715,(R Z5362 u127 127)⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R (R Z5867 u120 120) u127 127),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1405,(R Z7118 u74 74),Z1405,Z1405⟩,(R (R Z2766 u101 101) u119 119),(R (R Z4795 u12 12) u76 76)⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z6248,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z1749,(R Z7691 u101 101),Z1749,Z1749⟩,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R Z4878 u12 12) u76 76)⟩,⟨⟨Z917,(R (R Z6632 u99 99) u101 101),Z917,Z917⟩,(R u57 Z2095 57),Z3519,(R (R Z5072 u84 84) u127 127)⟩,⟨⟨(R u7 Z1146 7),(R Z6887 u74 74),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u126 Z2384 126),Z3789,Z5488⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5578 u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u121 Z1270 121),Z6933,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u57 Z2512 57),(R (R Z4735 u12 12) u76 76)⟩,⟨⟨(R u7 Z335 7),(R Z6012 u104 104),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1498 u94 94),(R Z7300 u99 99),(R Z1498 u94 94),(R Z1498 u94 94)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z4822 u12 12) u76 76)⟩,⟨⟨(R u7 Z713 7),Z6356,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1823,Z3351,(R Z4904 u84 84)⟩,⟨⟨Z987,(R (R Z6743 u74 74) u104 104),Z987,Z987⟩,(R Z2185 u74 74),Z3593,(R (R Z5182 u84 84) u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5758 u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1336 u94 94),(R (R Z7061 u74 74) u99 99),(R Z1336 u94 94),(R Z1336 u94 94)⟩,(R u116 Z2589 116),(R (R (R Z4756 u12 12) u76 76) u84 84)⟩,⟨⟨(R u65 Z424 65),(R Z6084 u104 104),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1614,(R Z7515 u99 99),Z1614,Z1614⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z4842 u12 12) u76 76)⟩,⟨⟨(R u1 Z819 1),(R Z6432 u104 104),(R u1 Z819 1),(R u1 Z819 1)⟩,(R Z1893 u39 39),Z3413,Z4961⟩,⟨⟨Z1076,Z6810,Z1076,Z1076⟩,Z2250,Z3663,Z5292⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5834 u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1384,(R (R Z7088 u74 74) u99 99),Z1384,Z1384⟩,(R (R Z2665 u99 99) u119 119),(R (R Z4780 u12 12) u76 76)⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u79 79),Z6184,(R (R (R Z541 u67 67) u76 76) u79 79),(R (R (R Z541 u67 67) u76 76) u79 79)⟩,⟨(R u65 Z1695 65),(R Z7590 u99 99),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z3071,(R (R Z4862 u12 12) u76 76)⟩,⟨⟨Z895,(R Z6532 u119 119),Z895,Z895⟩,(R Z1975 u101 101),Z3472,Z5042⟩,⟨⟨(R Z1123 u94 94),(R Z6843 u104 104),(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R Z2290 u76 76),Z3732,(R Z5412 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5871 u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1415 u12 12),(R (R Z7145 u74 74) u99 99),(R Z1415 u12 12),(R Z1415 u12 12)⟩,(R u126 Z2806 126),(R (R Z4801 u12 12) u76 76)⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z6264,(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1757,(R Z7743 u104 104),Z1757,Z1757⟩,(R u64 (R u62 Z3267 62) 64),(R (R Z4885 u12 12) u76 76)⟩,⟨⟨Z942,(R (R Z6672 u101 101) u119 119),Z942,Z942⟩,(R u121 Z2117 121),Z3545,(R (R Z5087 u84 84) u127 127)⟩,⟨⟨Z1195,(R Z6891 u74 74),Z1195,Z1195⟩,(R u126 Z2391 126),Z3830,(R Z5500 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5585 u120 120) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u121 Z1277 121),(R Z6941 u104 104),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u121 Z2541 121),(R (R Z4741 u12 12) u76 76)⟩,⟨⟨(R u7 Z339 7),(R Z6032 u74 74),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1566,Z7322,Z1566,Z1566⟩,(R u121 Z2955 121),(R (R Z4828 u12 12) u76 76)⟩,⟨⟨Z758,Z6372,Z758,Z758⟩,Z1831,Z3357,(R Z4915 u84 84)⟩,⟨⟨Z1023,Z6764,Z1023,Z1023⟩,Z2189,Z3613,(R (R Z5187 u84 84) u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5778 u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1341,(R Z7069 u74 74),Z1341,Z1341⟩,(R u116 Z2599 116),(R (R (R Z4762 u12 12) u76 76) u84 84)⟩,⟨⟨(R u65 Z431 65),(R Z6112 u74 74),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1638,(R (R Z7547 u99 99) u104 104),Z1638,Z1638⟩,(R u57 Z3022 57),(R (R Z4847 u12 12) u76 76)⟩,⟨⟨(R u65 Z845 65),Z6460,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1924,Z3424,Z4975⟩,⟨⟨Z1088,Z6814,Z1088,Z1088⟩,Z2259,Z3690,(R Z5309 u127 127)⟩⟩,⟨⟨⟨Z164,(R Z5850 u120 120),Z164,Z164⟩,⟨Z1390,(R Z7095 u74 74),Z1390,Z1390⟩,(R u116 Z2706 116),(R (R Z4786 u12 12) u76 76)⟩,⟨⟨Z602,Z6200,Z602,Z602⟩,⟨Z1724,(R Z7596 u119 119),Z1724,Z1724⟩,(R u116 Z3117 116),(R (R Z4866 u12 12) u76 76)⟩,⟨⟨Z908,(R Z6552 u104 104),Z908,Z908⟩,Z2044,Z3498,(R Z5053 u127 127)⟩,⟨⟨(R Z1128 u94 94),(R Z6858 u104 104),(R Z1128 u94 94),(R Z1128 u94 94)⟩,Z2295,Z3775,Z5423⟩⟩,⟨⟨⟨Z270,Z5964,Z270,Z270⟩,⟨Z1433,(R (R (R Z7153 u74 74) u99 99) u104 104),Z1433,Z1433⟩,(R u126 Z2818 126),(R (R Z4806 u12 12) u76 76)⟩,⟨⟨Z657,(R Z6292 u119 119),Z657,Z657⟩,⟨Z1761,(R (R Z7798 u99 99) u104 104),Z1761,Z1761⟩,(R u64 (R u62 Z3278 62) 64),(R (R Z4889 u12 12) u76 76)⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),Z6715,(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,(R u121 Z2125 121),Z3563,(R Z5110 u84 84)⟩,⟨⟨Z1206,(R (R Z6895 u74 74) u101 101),Z1206,Z1206⟩,(R u111 (R u103 Z2429 103) 111),Z3854,(R Z5518 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5651 u120 120) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1288,Z6961,Z1288,Z1288⟩,(R u121 Z2548 121),(R (R Z4746 u12 12) u76 76)⟩,⟨⟨(R u7 Z343 7),Z6048,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1578,(R Z7479 u104 104),Z1578,Z1578⟩,(R u121 Z2959 121),(R (R Z4833 u12 12) u76 76)⟩,⟨⟨Z800,(R Z6400 u119 119),Z800,Z800⟩,(R u116 Z1858 116),Z3375,Z4923⟩,⟨⟨Z1047,Z6796,Z1047,Z1047⟩,Z2219,Z3642,Z5201⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5793 u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1369,(R (R Z7077 u74 74) u104 104),Z1369,Z1369⟩,Z2625,(R (R (R Z4766 u12 12) u76 76) u84 84)⟩,⟨⟨(R Z462 u12 12),(R Z6128 u74 74),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1655 u94 94) u128 128),Z7568,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,(R u57 Z3033 57),(R (R Z4852 u12 12) u76 76)⟩,⟨⟨Z864,(R Z6476 u104 104),Z864,Z864⟩,Z1937,Z3441,Z5008⟩,⟨⟨Z1106,Z6829,Z1106,Z1106⟩,Z2270,Z3708,Z5321⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u76 76),(R (R Z5861 u120 120) u127 127),(R (R (R Z189 u67 67) u72 72) u76 76),(R (R (R Z189 u67 67) u72 72) u76 76)⟩,⟨Z1394,(R Z7099 u74 74),Z1394,Z1394⟩,(R (R u116 (R Z2717 u84 84) 116) u120 120),(R (R Z4791 u12 12) u76 76)⟩,⟨⟨Z618,(R Z6232 u119 119),Z618,Z618⟩,⟨Z1735,(R Z7614 u99 99),Z1735,Z1735⟩,(R u126 (R u121 Z3157 121) 126),(R (R Z4871 u12 12) u76 76)⟩,⟨⟨(R Z912 u84 84),(R Z6580 u101 101),(R Z912 u84 84),(R Z912 u84 84)⟩,(R Z2055 u39 39),Z3509,(R Z5066 u84 84)⟩,⟨⟨(R u7 Z1139 7),(R Z6874 u104 104),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R Z2346 u101 101),Z3783,(R Z5442 u127 127)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z5980,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1461,Z7204,Z1461,Z1461⟩,Z2830,(R (R (R Z4810 u12 12) u76 76) u120 120)⟩,⟨⟨Z687,Z6308,Z687,Z687⟩,Z1773,Z3319,(R (R (R Z4895 u12 12) u76 76) u120 120)⟩,⟨⟨Z972,(R Z6734 u74 74),Z972,Z972⟩,Z2151,Z3570,(R Z5138 u84 84)⟩,⟨⟨(R (R (R (R Z1233 u72 72) u84 84) u87 87) u120 120),Z6918,(R (R (R (R Z1233 u72 72) u84 84) u87 87) u120 120),(R (R (R (R Z1233 u72 72) u84 84) u87 87) u120 120)⟩,Z2454,Z3868,Z5538⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5563 u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u57 Z1248 57),(R Z6927 u104 104),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2493,(R (R Z4725 u120 120) u127 127)⟩,⟨⟨(R u7 Z305 7),Z6000,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1495 u94 94),Z7294,(R Z1495 u94 94),(R Z1495 u94 94)⟩,(R u64 Z2886 64),(R (R Z4817 u12 12) u76 76)⟩,⟨⟨(R (R Z704 u74 74) u94 94),(R Z6332 u104 104),(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,Z1819,Z3326,(R (R (R Z4901 u12 12) u76 76) u120 120)⟩,⟨⟨Z981,(R Z6739 u74 74),Z981,Z981⟩,Z2164,Z3581,(R (R Z5169 u84 84) u120 120)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5714 u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z7055 u74 74),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,(R (R Z2584 u52 52) u58 58),(R (R (R Z4751 u12 12) u76 76) u84 84)⟩,⟨⟨(R u1 Z395 1),Z6068,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u127 127),(R Z7505 u99 99),(R (R (R Z1604 u79 79) u87 87) u127 127),(R (R (R Z1604 u79 79) u87 87) u127 127)⟩,(R u121 Z2964 121),(R (R Z4838 u12 12) u76 76)⟩,⟨⟨Z811,Z6416,Z811,Z811⟩,Z1876,Z3386,Z4947⟩,⟨⟨(R (R Z1073 u69 69) u87 87),Z6806,(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,Z2242,Z3651,(R Z5232 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5829 u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1378,(R Z7085 u74 74),Z1378,Z1378⟩,(R Z2637 u52 52),(R (R Z4774 u12 12) u76 76)⟩,⟨⟨(R Z518 u12 12),Z6172,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u1 Z1666 1),(R Z7587 u119 119),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u121 Z3058 121),(R (R Z4859 u12 12) u76 76)⟩,⟨⟨Z879,(R Z6508 u99 99),Z879,Z879⟩,(R (R Z1972 u101 101) u104 104),Z3469,Z5031⟩,⟨⟨Z1115,Z6840,Z1115,Z1115⟩,Z2280,Z3722,(R Z5394 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5868 u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1407,(R Z7129 u74 74),Z1407,Z1407⟩,(R Z2770 u101 101),(R (R (R Z4796 u12 12) u76 76) u120 120)⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z6252,(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨Z1753,(R Z7696 u119 119),Z1753,Z1753⟩,(R u64 Z3220 64),(R (R (R Z4880 u12 12) u76 76) u120 120)⟩,⟨⟨Z926,(R (R Z6636 u99 99) u104 104),Z926,Z926⟩,(R u57 Z2099 57),Z3521,(R Z5073 u84 84)⟩,⟨⟨(R u7 Z1148 7),(R Z6888 u74 74),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u126 Z2386 126),Z3792,(R Z5491 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5580 u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u121 Z1271 121),Z6936,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u57 Z2518 57),(R (R Z4736 u12 12) u76 76)⟩,⟨⟨(R u7 Z336 7),Z6016,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1553,(R Z7302 u104 104),Z1553,Z1553⟩,(R u121 Z2950 121),(R (R (R Z4823 u12 12) u76 76) u120 120)⟩,⟨⟨(R u7 Z716 7),Z6360,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1825,Z3352,(R Z4905 u84 84)⟩,⟨⟨(R Z992 u52 52),Z6750,(R Z992 u52 52),(R Z992 u52 52)⟩,(R Z2186 u74 74),Z3608,(R Z5183 u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5760 u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1337 u74 74) u94 94),(R (R Z7063 u74 74) u104 104),(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,(R u116 Z2590 116),(R (R (R Z4758 u12 12) u76 76) u84 84)⟩,⟨⟨(R u65 Z427 65),(R Z6100 u119 119),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u64 Z1615 64),Z7518,(R u64 Z1615 64),(R u64 Z1615 64)⟩,(R u126 (R u121 Z2998 121) 126),(R (R Z4843 u12 12) u76 76)⟩,⟨⟨(R u1 Z823 1),(R Z6448 u119 119),(R u1 Z823 1),(R u1 Z823 1)⟩,(R Z1894 u39 39),Z3415,(R Z4963 u120 120)⟩,⟨⟨Z1077,(R Z6811 u99 99),Z1077,Z1077⟩,Z2253,Z3665,(R Z5304 u120 120)⟩⟩,⟨⟨⟨Z141,(R (R Z5836 u120 120) u127 127),Z141,Z141⟩,⟨Z1386,(R (R Z7090 u74 74) u104 104),Z1386,Z1386⟩,(R u116 Z2694 116),(R (R (R Z4781 u12 12) u76 76) u120 120)⟩,⟨⟨(R (R Z543 u67 67) u76 76),Z6188,(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R (R Z1706 u99 99) u101 101),(R Z7591 u101 101),(R (R Z1706 u99 99) u101 101),(R (R Z1706 u99 99) u101 101)⟩,(R (R Z3095 u52 52) u58 58),(R (R Z4863 u12 12) u76 76)⟩,⟨⟨Z897,Z6536,Z897,Z897⟩,(R Z1976 u104 104),Z3475,(R Z5046 u127 127)⟩,⟨⟨(R Z1124 u94 94),Z6844,(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R Z2292 u76 76),Z3733,Z5413⟩⟩,⟨⟨⟨Z247,(R (R Z5872 u120 120) u127 127),Z247,Z247⟩,⟨Z1421,(R (R Z7146 u74 74) u101 101),Z1421,Z1421⟩,(R u126 Z2807 126),(R (R Z4803 u12 12) u76 76)⟩,⟨⟨Z652,(R Z6268 u99 99),Z652,Z652⟩,⟨Z1758,Z7744,Z1758,Z1758⟩,(R u64 (R u62 Z3268 62) 64),(R (R (R Z4886 u12 12) u76 76) u120 120)⟩,⟨⟨Z943,(R (R Z6688 u104 104) u119 119),Z943,Z943⟩,(R u121 Z2119 121),Z3546,(R Z5096 u84 84)⟩,⟨⟨Z1201,(R Z6892 u74 74),Z1201,Z1201⟩,(R u126 Z2393 126),Z3833,(R Z5502 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5644 u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u121 Z1279 121),Z6942,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u121 Z2542 121),(R (R Z4742 u12 12) u76 76)⟩,⟨⟨(R u7 Z340 7),Z6036,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1569,(R Z7406 u104 104),Z1569,Z1569⟩,(R u121 Z2956 121),(R (R Z4829 u12 12) u76 76)⟩,⟨⟨(R Z779 u12 12),(R Z6376 u99 99),(R Z779 u12 12),(R Z779 u12 12)⟩,Z1833,Z3359,(R (R Z4918 u84 84) u120 120)⟩,⟨⟨Z1032,Z6793,Z1032,Z1032⟩,Z2198,Z3620,(R (R Z5189 u84 84) u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5786 u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1358,(R Z7072 u74 74),Z1358,Z1358⟩,(R u116 Z2602 116),(R (R (R Z4763 u12 12) u76 76) u84 84)⟩,⟨⟨(R Z436 u74 74),(R Z6116 u74 74),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1640,(R Z7548 u99 99),Z1640,Z1640⟩,(R u57 Z3030 57),(R (R (R Z4848 u12 12) u76 76) u127 127)⟩,⟨⟨(R u65 Z849 65),Z6464,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1925,Z3425,(R Z4978 u127 127)⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R Z6817 u119 119),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,(R Z2266 u12 12),Z3691,(R Z5310 u120 120)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z5851 u120 120) u127 127),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1391,(R Z7096 u74 74),Z1391,Z1391⟩,(R (R u116 Z2713 116) u120 120),(R (R Z4787 u12 12) u76 76)⟩,⟨⟨Z606,(R Z6208 u99 99),Z606,Z606⟩,⟨Z1726,(R Z7607 u104 104),Z1726,Z1726⟩,(R Z3120 u128 128),(R (R (R Z4867 u12 12) u76 76) u127 127)⟩,⟨⟨Z909,(R Z6568 u119 119),Z909,Z909⟩,Z2047,Z3501,(R Z5057 u84 84)⟩,⟨⟨(R u7 Z1132 7),Z6859,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2313,Z3776,Z5425⟩⟩,⟨⟨⟨Z272,Z5968,Z272,Z272⟩,⟨(R (R Z1441 u76 76) u84 84),(R (R (R Z7158 u74 74) u101 101) u104 104),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,(R Z2821 u120 120),(R (R Z4807 u12 12) u76 76)⟩,⟨⟨Z663,Z6296,Z663,Z663⟩,⟨Z1762,(R Z7799 u99 99),Z1762,Z1762⟩,(R u64 (R u62 Z3279 62) 64),(R (R Z4890 u12 12) u76 76)⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z6716,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,Z2131,Z3564,(R (R Z5112 u84 84) u120 120)⟩,⟨⟨Z1207,(R (R Z6896 u74 74) u104 104),Z1207,Z1207⟩,(R u111 (R u103 Z2432 103) 111),Z3859,(R Z5520 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5660 u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1302,Z6978,Z1302,Z1302⟩,Z2556,(R (R Z4747 u12 12) u76 76)⟩,⟨⟨(R u7 Z344 7),Z6052,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1580,Z7490,Z1580,Z1580⟩,(R u121 Z2960 121),(R (R Z4834 u12 12) u76 76)⟩,⟨⟨(R (R (R Z805 u72 72) u76 76) u79 79),Z6404,(R (R (R Z805 u72 72) u76 76) u79 79),(R (R (R Z805 u72 72) u76 76) u79 79)⟩,Z1859,Z3380,Z4926⟩,⟨⟨Z1049,(R Z6799 u99 99),Z1049,Z1049⟩,(R u111 Z2221 111),Z3644,(R Z5205 u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5795 u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1370,(R Z7078 u74 74),Z1370,Z1370⟩,Z2630,(R (R (R (R Z4767 u12 12) u76 76) u84 84) u127 127)⟩,⟨⟨Z493,(R Z6136 u74 74),Z493,Z493⟩,⟨(R (R Z1656 u94 94) u128 128),Z7578,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,(R u57 Z3034 57),(R (R Z4853 u12 12) u76 76)⟩,⟨⟨Z869,(R Z6492 u119 119),Z869,Z869⟩,(R (R Z1945 u46 46) u54 54),Z3443,Z5012⟩,⟨⟨Z1108,(R Z6832 u99 99),Z1108,Z1108⟩,Z2271,Z3710,(R Z5337 u120 120)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),(R Z5863 u120 120),(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨Z1396,(R (R Z7100 u74 74) u99 99),Z1396,Z1396⟩,(R (R u116 (R Z2718 u84 84) 116) u120 120),(R (R Z4792 u12 12) u76 76)⟩,⟨⟨Z620,Z6236,Z620,Z620⟩,⟨Z1743,(R Z7623 u104 104),Z1743,Z1743⟩,(R u126 Z3197 126),(R (R (R Z4873 u12 12) u76 76) u120 120)⟩,⟨⟨(R Z913 u84 84),(R Z6584 u104 104),(R Z913 u84 84),(R Z913 u84 84)⟩,Z2083,Z3512,(R Z5068 u84 84)⟩,⟨⟨(R u7 Z1141 7),(R Z6884 u74 74),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u126 Z2377 126),Z3784,Z5458⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z5984,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R (R Z1469 u30 30) u61 61),Z7216,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2832,(R (R Z4811 u12 12) u76 76)⟩,⟨⟨Z693,Z6312,Z693,Z693⟩,(R Z1787 u39 39),Z3320,(R (R (R Z4897 u12 12) u76 76) u127 127)⟩,⟨⟨Z973,(R Z6735 u74 74),Z973,Z973⟩,(R (R Z2157 u46 46) u58 58),Z3572,(R (R Z5156 u84 84) u127 127)⟩,⟨⟨(R (R (R Z1234 u72 72) u84 84) u120 120),Z6919,(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,Z2472,Z3875,(R Z5541 u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19206 ok19206)
