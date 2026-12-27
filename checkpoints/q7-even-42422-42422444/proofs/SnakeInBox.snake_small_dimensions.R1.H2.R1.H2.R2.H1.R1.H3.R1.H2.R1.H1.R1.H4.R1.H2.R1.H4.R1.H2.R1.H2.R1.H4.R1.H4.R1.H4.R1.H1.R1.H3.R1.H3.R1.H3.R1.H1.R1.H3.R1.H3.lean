import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s21541 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 1026915281496997932) (lf 286739) (lf 286739)) (node (lf 130304007577771) (lf 1117004866230616140) (lf 130304007577771) (lf 130304007577771)) (node (lf 137453719216282) (lf 16845226058) (lf 137453719216282) (lf 137453719216282)) (node (lf 3391803) (lf 882795691884707876) (lf 3391803) (lf 3391803))) (node (node (lf 1204243) (lf 9150422830154240180278) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407855654) (lf 9150639029324633423974) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 108203214782563297027211302) (lf 828737104535552008) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3408249) (lf 882806688343162936) (lf 3408249) (lf 3408249))) (node (node (lf 18143888236565) (lf 9150503897146556252218) (lf 18143888236565) (lf 18143888236565)) (node (lf 15235326147) (lf 1103483073708097556) (lf 15235326147) (lf 15235326147)) (node (lf 2056439) (lf 747674510265991180) (lf 2056439) (lf 2056439)) (lf 117656200593419)) (node (node (lf 1026919682631049378) (lf 1035951066443415616) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 14430134419) (lf 1103500666968145956) (lf 14430134419) (lf 14430134419)) (node (lf 925793) (lf 792726996127137814) (lf 925793) (lf 925793)) (lf 8412670146501176623132))) (node (node (node (lf 1409392645) (lf 918833285130879028) (lf 1409392645) (lf 1409392645)) (node (lf 4228243499) (lf 1117009264277127252) (lf 4228243499) (lf 4228243499)) (node (lf 69825498701911) (lf 7010429355525432049672) (lf 69825498701911) (lf 69825498701911)) (node (lf 3440973) (lf 828753595867791398) (lf 3440973) (lf 3440973))) (node (node (lf 14295408787) (lf 1116992771199664182) (lf 14295408787) (lf 14295408787)) (node (lf 66524279136309) (lf 1103472077786349576) (lf 66524279136309) (lf 66524279136309)) (node (lf 7584161893) (lf 972852292611670024) (lf 7584161893) (lf 7584161893)) (node (lf 810742494416699403) (lf 104460987187262) (lf 810742494416699403) (lf 810742494416699403))) (node (node (lf 8117414157133615939732) (lf 1035930177333149754) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1026932878448541828) (lf 16844931094) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8121147495) (lf 855760899980902412) (lf 8121147495) (lf 8121147495)) (lf 136347898544139)) (node (node (lf 7046750245) (lf 128651317035072) (lf 7046750245) (lf 7046750245)) (node (lf 9003002018649834406036) (lf 1130500274902138922) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3244301) (lf 828746998529589274) (lf 3244301) (lf 3244301)) (lf 8634112140179386712092))) (node (node (node (lf 319495) (lf 8486421107193269551156) (lf 319495) (lf 319495)) (node (lf 3959873587) (lf 1080981566769725526) (lf 3959873587) (lf 3959873587)) (node (lf 15772459235) (lf 720650714149552136) (lf 15772459235) (lf 15772459235)) (node (lf 3473755) (lf 91266847686694) (lf 3473755) (lf 3473755))) (node (node (lf 84023517546408279781031942) (lf 9150566945342316298294) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1414164371814629402) (lf 134699302060040) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 16175177963) (lf 7969660049559096819724) (lf 16175177963) (lf 16175177963)) (node (lf 1008906378532012043) (lf 6980091974) (lf 1008906378532012043) (lf 1008906378532012043))) (node (node (lf 53330676293649) (lf 8456306752) (lf 53330676293649) (lf 53330676293649)) (node (lf 48933166948361) (lf 1103500666297057306) (lf 48933166948361) (lf 48933166948361)) (node (lf 2039929) (lf 720657311219318804) (lf 2039929) (lf 2039929)) (lf 7896026204447548293148)) (node (node (lf 7046897673) (lf 1117010363385823304) (lf 7046897673) (lf 7046897673)) (node (lf 16510550231) (lf 134701986414640) (lf 16510550231) (lf 16510550231)) (node (lf 3473693) (lf 882793492593016864) (lf 3473693) (lf 3473693)) (lf 819749694476828716))) (node (node (node (lf 112711552966797) (lf 1026919679543509044) (lf 112711552966797) (lf 112711552966797)) (node (lf 1387139475112755220) (lf 1026943868799320160) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 130307497435301) (lf 7969741112153366380552) (lf 130307497435301) (lf 130307497435301)) (node (lf 3359083) (lf 828759093157494832) (lf 3359083) (lf 3359083))) (node (node (lf 972878685320413320) (lf 1080963974583681078) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 35738356244535) (lf 134699570216972) (lf 35738356244535) (lf 35738356244535)) (node (lf 13503584177088541573166) (lf 720652910891106316) (lf 13503584177088541573166) (lf 13503584177088541573166)) (lf 8456241163)) (node (node (lf 15235113123) (lf 1117009263874179136) (lf 15235113123) (lf 15235113123)) (node (lf 1062970472097415308) (lf 137999447474208) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2007229) (lf 81370840350740) (lf 2007229) (lf 2007229)) (lf 1026906483658850332)) (node (node (lf 128654404575394) (lf 1117024657037197384) (lf 128654404575394) (lf 128654404575394)) (node (lf 136903762043093) (lf 138001460822078) (lf 136903762043093) (lf 136903762043093)) (node (lf 3440941) (lf 765702101304426532) (lf 3440941) (lf 3440941)) (lf 1080958476085624876)))) (node (node (node (node (lf 1204357) (lf 1053936879261270060) (lf 1204357) (lf 1204357)) (node (lf 97318390243469) (lf 963886876946251860) (lf 97318390243469) (lf 97318390243469)) (node (lf 14832853205) (lf 16845226088) (lf 14832853205) (lf 14832853205)) (node (lf 3350935) (lf 90166933405732) (lf 3350935) (lf 3350935))) (node (node (lf 5570224147) (lf 954863182198341686) (lf 5570224147) (lf 5570224147)) (node (lf 135802505339063) (lf 1117019159881777254) (lf 135802505339063) (lf 135802505339063)) (node (lf 135255434215590) (lf 7969849198544423469064) (lf 135255434215590) (lf 135255434215590)) (node (lf 3539321) (lf 101161378562104) (lf 3539321) (lf 3539321))) (node (node (lf 1279039888305635348) (lf 8043744288718243676218) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 55530505183301) (lf 1103500665894404116) (lf 55530505183301) (lf 55530505183301)) (node (lf 2056419) (lf 765688907433328652) (lf 2056419) (lf 2056419)) (lf 119855223881739)) (node (node (lf 1368103) (lf 123153758814272) (lf 1368103) (lf 1368103)) (node (lf 1744981) (lf 137999716040740) (lf 1744981) (lf 1744981)) (node (lf 3227907) (lf 104459913379862) (lf 3227907) (lf 3227907)) (lf 8412679153700431380508))) (node (node (node (lf 9463472261) (lf 1008905279020466228) (lf 9463472261) (lf 9463472261)) (node (lf 7449600047) (lf 9150566962934502342742) (lf 7449600047) (lf 7449600047)) (node (lf 12913288357382577635358) (lf 74771488489480) (lf 12913288357382577635358) (lf 12913288357382577635358)) (node (lf 3375445) (lf 828753598283710502) (lf 3375445) (lf 3375445))) (node (node (lf 12147990677) (lf 8486421108292781178934) (lf 12147990677) (lf 12147990677)) (node (lf 4362543157) (lf 1130500272620437512) (lf 4362543157) (lf 4362543157)) (node (lf 8121098345) (lf 666609712141336588) (lf 8121098345) (lf 8121098345)) (node (lf 1053936877918584843) (lf 104460584730686) (lf 1053936877918584843) (lf 1053936877918584843))) (node (node (lf 2214846491) (lf 1080966173606936634) (lf 2214846491) (lf 2214846491)) (node (lf 56630687899719) (lf 16845226006) (lf 56630687899719) (lf 56630687899719)) (node (lf 8523800663) (lf 76972122783756) (lf 8523800663) (lf 8523800663)) (lf 8412490002516081475612)) (node (node (lf 3825524745) (lf 1035940071326974024) (lf 3825524745) (lf 3825524745)) (node (lf 1761367) (lf 138000118366250) (lf 1761367) (lf 1761367)) (node (lf 3260687) (lf 6125057710773940551712) (lf 3260687) (lf 3260687)) (lf 9150638988642703196188))) (node (node (node (lf 9740205138888510980100) (lf 954862085505450036) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12148170899) (lf 1008926171754922074) (lf 12148170899) (lf 12148170899)) (node (lf 15504007331) (lf 6789140484234552836104) (lf 15504007331) (lf 15504007331)) (node (lf 3318163) (lf 91266847850534) (lf 3318163) (lf 3318163))) (node (node (lf 12416360585) (lf 8634085132875273601078) (lf 12416360585) (lf 12416360585)) (node (lf 9224227824150620029098) (lf 1130484879725854732) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16175177957) (lf 738667307118805004) (lf 16175177957) (lf 16175177957)) (node (lf 1053944574500093959) (lf 6980091978) (lf 1053944574500093959) (lf 1053944574500093959))) (node (node (lf 15033704604) (lf 1008918473160097856) (lf 15033704604) (lf 15033704604)) (node (lf 50032947060803) (lf 137999044902938) (lf 50032947060803) (lf 50032947060803)) (node (lf 136905708437688) (lf 6494001592850987663380) (lf 136905708437688) (lf 136905708437688)) (lf 819740902544556060)) (node (node (lf 10920940896786848186376) (lf 119855223881800) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 48934106603593) (lf 1103489673193881656) (lf 48934106603593) (lf 48934106603593)) (node (lf 3211553) (lf 87967910314016) (lf 3211553) (lf 3211553)) (lf 819749698637578284))) (node (node (node (lf 112161730035853) (lf 1080962875072053300) (lf 112161730035853) (lf 112161730035853)) (node (lf 103915996881045) (lf 9150666047623862812768) (lf 103915996881045) (lf 103915996881045)) (node (lf 9003074083391570215076) (lf 6494019600652427411464) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3539307) (lf 855780693203468336) (lf 3539307) (lf 3539307))) (node (node (lf 85231410240267290920763402) (lf 963872580610555962) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 69823216672799) (lf 137998105296908) (lf 69823216672799) (lf 69823216672799)) (node (lf 16175177905) (lf 6789140486433576091660) (lf 16175177905) (lf 16175177905)) (lf 954875276826345483)) (node (node (lf 6778363941) (lf 1026938369496236096) (lf 6778363941) (lf 6778363941)) (node (lf 16107962572) (lf 1130494776941264932) (lf 16107962572) (lf 16107962572)) (node (lf 1126034063100707004) (lf 87967909806102) (lf 1126034063100707004) (lf 1126034063100707004)) (lf 1116978477548437532)) (node (node (lf 1417261) (lf 9150539935839179931724) (lf 1417261) (lf 1417261)) (node (lf 16711885015) (lf 134703328510020) (lf 16711885015) (lf 16711885015)) (node (lf 3178801) (lf 7010555471708161441828) (lf 3178801) (lf 3178801)) (lf 94566456295468)))) (node (node (node (node (lf 1597587) (lf 819754092523339828) (lf 1597587) (lf 1597587)) (node (lf 8707655931444491223180) (lf 9150593983432754987092) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15101305037) (lf 6124949611188743929864) (lf 15101305037) (lf 15101305037)) (node (lf 3227975) (lf 6789194543922755797030) (lf 3227975) (lf 3227975))) (node (node (lf 14161240211) (lf 1026920777310011446) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651925158) (lf 1117024657439916144) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66527500755045) (lf 882780298453483528) (lf 66527500755045) (lf 66527500755045)) (node (lf 3383707) (lf 101162049847352) (lf 3383707) (lf 3383707))) (node (node (lf 88521223397517) (lf 8486484160886587736122) (lf 88521223397517) (lf 88521223397517)) (node (lf 125907840311491) (lf 137999044263958) (lf 125907840311491) (lf 125907840311491)) (node (lf 1859763) (lf 792710504929165324) (lf 1859763) (lf 1859763)) (lf 1053967664244621323)) (node (node (lf 127005875298467) (lf 1117018059967332416) (lf 127005875298467) (lf 127005875298467)) (node (lf 1531270608053633044) (lf 1130507971215212582) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3547567) (lf 7382548502) (lf 3547567) (lf 3547567)) (lf 8265123215508996046876))) (node (node (node (lf 10000375941) (lf 1080962874132135988) (lf 10000375941) (lf 10000375941)) (node (lf 7583834161) (lf 9150593984532266614870) (lf 7583834161) (lf 7583834161)) (node (lf 15101305049) (lf 6789095448238279049224) (lf 15101305049) (lf 15101305049)) (node (lf 3539285) (lf 855775196047982630) (lf 3539285) (lf 3539285))) (node (node (lf 14295670933) (lf 9150539923744552026166) (lf 14295670933) (lf 14295670933)) (node (lf 12416639157) (lf 1103489669972656136) (lf 12416639157) (lf 12416639157)) (node (lf 1630363545429098570) (lf 6124985642184786214924) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 98960341893131) (lf 107759522070596) (lf 98960341893131) (lf 98960341893131))) (node (node (lf 2080595991) (lf 117653516124224) (lf 2080595991) (lf 2080595991)) (node (lf 12027736550504384708614) (lf 1103473178505953306) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7986667575) (lf 7010456383720266088468) (lf 7986667575) (lf 7986667575)) (lf 810733699129049116)) (node (node (lf 3288637449) (lf 1026937269984591944) (lf 3288637449) (lf 3288637449)) (node (lf 48934106488855) (lf 134701583761450) (lf 48934106488855) (lf 48934106488855)) (node (lf 3162391) (lf 747685503771656224) (lf 3162391) (lf 3162391)) (lf 6715425585324827770924))) (node (node (node (lf 352267) (lf 963869284760207412) (lf 352267) (lf 352267)) (node (lf 12550824099) (lf 1035947769519194202) (lf 12550824099) (lf 12550824099)) (node (lf 57731139264581) (lf 738665111987978248) (lf 57731139264581) (lf 57731139264581)) (node (lf 3424613) (lf 7969786166841337839658) (lf 3424613) (lf 3424613))) (node (node (lf 14563942537) (lf 8486529194683838267446) (lf 14563942537) (lf 14563942537)) (node (lf 9224227823600260169882) (lf 1130493675819008012) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15906676909) (lf 76972793446412) (lf 15906676909) (lf 15906676909)) (node (lf 117653516058631) (lf 7382827102) (lf 117653516058631) (lf 117653516058631))) (node (node (lf 2886000675) (lf 1117004865827602496) (lf 2886000675) (lf 2886000675)) (node (lf 42336231399437) (lf 1130500274231050272) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056427) (lf 747678908312502292) (lf 2056427) (lf 2056427)) (lf 8633913981795782049820)) (node (node (lf 90068884478223274941366282) (lf 123153758814280) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 66526426882121) (lf 138001058086968) (lf 66526426882121) (lf 66526426882121)) (node (lf 3408169) (lf 7010510435711887654948) (lf 3408169) (lf 3408169)) (lf 94562832351276))) (node (node (node (lf 385041) (lf 7822257256844736544822) (lf 385041) (lf 385041)) (node (lf 9002857884217955877012) (lf 8855473108646722584676) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 61029942616135) (lf 792708305905909768) (lf 61029942616135) (lf 61029942616135)) (node (lf 3482023) (lf 972874283515314224) (lf 3482023) (lf 3482023))) (node (node (lf 120409073885339) (lf 1035930175722225722) (lf 120409073885339) (lf 120409073885339)) (node (lf 1564854) (lf 134700106694676) (lf 1564854) (lf 1564854)) (node (lf 811059) (lf 738667309669056524) (lf 811059) (lf 811059)) (lf 1053954470104891403)) (node (node (lf 99517413499043) (lf 1117010363385823296) (lf 99517413499043) (lf 99517413499043)) (node (lf 6107619411) (lf 1103483074781839396) (lf 6107619411) (lf 6107619411)) (node (lf 69826438225983) (lf 828752495148040214) (lf 69826438225983) (lf 69826438225983)) (lf 1026906483658915868)) (node (node (lf 26941055082509) (lf 1008918475173527628) (lf 26941055082509) (lf 26941055082509)) (node (lf 16711950553) (lf 134704670638150) (lf 16711950553) (lf 16711950553)) (node (lf 3424565) (lf 7010591500505180471332) (lf 3424565) (lf 3424565)) (lf 954857687458938924)))) (node (node (node (node (lf 872488965) (lf 819754096684089396) (lf 872488965) (lf 872488965)) (node (lf 3288719403) (lf 9150621005030519259220) (lf 3288719403) (lf 3288719403)) (node (lf 14832738461) (lf 630578720930889736) (lf 14832738461) (lf 14832738461)) (node (lf 3457353) (lf 792724800862027814) (lf 3457353) (lf 3457353))) (node (node (lf 10182836931262867980292) (lf 1116992771199598646) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1107989974220161190) (lf 134699301388296) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 7584161895) (lf 972852292208869384) (lf 7584161895) (lf 7584161895)) (node (lf 1026906483658555403) (lf 882809987549134910) (lf 1026906483658555403) (lf 1026906483658555403))) (node (node (lf 103914386186381) (lf 1008908579568877626) (lf 103914386186381) (lf 103914386186381)) (node (lf 125907840311429) (lf 134701314785302) (lf 125907840311429) (lf 125907840311429)) (node (lf 2007269) (lf 828739302216630284) (lf 2007269) (lf 2007269)) (lf 1080992560946429963)) (node (node (lf 15436529831) (lf 1117019159478976576) (lf 15436529831) (lf 15436529831)) (node (lf 121510599237829) (lf 1103500667102363686) (lf 121510599237829) (lf 121510599237829)) (node (lf 3260681) (lf 7231844337501482516506) (lf 3260681) (lf 3260681)) (lf 1008892086894460956))) (node (node (node (lf 13221666949) (lf 1008905279020531764) (lf 13221666949) (lf 13221666949)) (node (lf 16107577516) (lf 1026938371241181270) (lf 16107577516) (lf 16107577516)) (node (lf 6913040483) (lf 6789122469836043321352) (lf 6913040483) (lf 6913040483)) (node (lf 3277145) (lf 91265773912102) (lf 3277145) (lf 3277145))) (node (node (lf 7822230220957683957892) (lf 9150548930943806783542) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 136351858475188) (lf 1103500665089097736) (lf 136351858475188) (lf 136351858475188)) (node (lf 13355938164155175485482) (lf 7010429357724455305228) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 1080962874132037643) (lf 6979928134) (lf 1080962874132037643) (lf 1080962874132037643))) (node (node (lf 6375596055) (lf 126450682888256) (lf 6375596055) (lf 6375596055)) (node (lf 57730333745223) (lf 1130504671874973722) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577781975) (lf 7010483405318030360596) (lf 16577781975) (lf 16577781975)) (lf 6863008536317934354460)) (node (node (lf 7046733833) (lf 981902372551442504) (lf 7046733833) (lf 7046733833)) (node (lf 135254427492562) (lf 134701986136112) (lf 135254427492562) (lf 135254427492562)) (node (lf 3326231) (lf 7231952427191074488352) (lf 3326231) (lf 3326231)) (lf 8855247897879028072492))) (node (node (node (lf 80999653353768227677749252) (lf 9150593965840568942644) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1387139475112869924) (lf 1080983765792981082) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 13134550210374361710628) (lf 6789149491433807593480) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3359079) (lf 93465468256298) (lf 3359079) (lf 3359079))) (node (node (lf 118757994430600) (lf 1035927978309894198) (lf 118757994430600) (lf 118757994430600)) (node (lf 12685058221) (lf 1130500272888872972) (lf 12685058221) (lf 12685058221)) (node (lf 69826572574823) (lf 693631313395269644) (lf 69826572574823) (lf 69826572574823)) (lf 126450682822667)) (node (node (lf 11476983971) (lf 1026937269984591936) (lf 11476983971) (lf 11476983971)) (node (lf 182524098150412) (lf 1103489671583268896) (lf 182524098150412) (lf 182524098150412)) (node (lf 2056413) (lf 855765297758978068) (lf 2056413) (lf 2056413)) (lf 918820090991345692)) (node (node (lf 129204227498147) (lf 125352782102600) (lf 129204227498147) (lf 129204227498147)) (node (lf 66526963769417) (lf 138001460576318) (lf 66526963769417) (lf 66526963769417)) (node (lf 3195179) (lf 747687705076613156) (lf 3195179) (lf 3195179)) (lf 1008900880973955116))) (node (node (node (lf 3288473613) (lf 8412553067204515938358) (lf 3288473613) (lf 3288473613)) (node (lf 34638441930775) (lf 1053967665586847844) (lf 34638441930775) (lf 34638441930775)) (node (lf 108203214782563847118798918) (lf 7231952413996934955016) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3506547) (lf 855785091249979448) (lf 3506547) (lf 3506547))) (node (node (lf 119859250954395) (lf 102263037624378) (lf 119859250954395) (lf 119859250954395)) (node (lf 4765294659) (lf 1130491477332590612) (lf 4765294659) (lf 4765294659)) (node (lf 2056437) (lf 6789149493632830849036) (lf 2056437) (lf 2056437)) (lf 1026937269984591883)) (node (node (lf 125906229502117) (lf 1080983764853276736) (lf 125906229502117) (lf 125906229502117)) (node (lf 14295916739) (lf 134701180829732) (lf 14295916739) (lf 14295916739)) (node (lf 1040449) (lf 855775192826560534) (lf 1040449) (lf 1040449)) (lf 8412634117704157593628)) (node (node (lf 1351104630041640972) (lf 9150621000632472748108) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1558297154224275530) (lf 16845226054) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3359031) (lf 828752498772082724) (lf 3359031) (lf 3359031)) (lf 1008900882987483180))))) (node (node (node (node (node (lf 548883) (lf 9150620983040286703660) (lf 548883) (lf 548883)) (node (lf 95119232770189) (lf 8265105231896812109908) (lf 95119232770189) (lf 95119232770189)) (node (lf 1126020867820241050) (lf 134704670769240) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3440955) (lf 882795693897973796) (lf 3440955) (lf 3440955))) (node (node (lf 1543675923) (lf 837769594705231926) (lf 1543675923) (lf 1543675923)) (node (lf 93696104703966975552176150) (lf 1053968765098475622) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 16510673122) (lf 828737105206640648) (lf 16510673122) (lf 16510673122)) (node (lf 3449251) (lf 882806689014251576) (lf 3449251) (lf 3449251))) (node (node (lf 18143888236557) (lf 918836587021303866) (lf 18143888236557) (lf 18143888236557)) (node (lf 124258908405955) (lf 1130504671472320532) (lf 124258908405955) (lf 124258908405955)) (node (lf 2023651) (lf 747674510937079820) (lf 2023651) (lf 2023651)) (lf 1053962166686400519)) (node (node (lf 1026915284114751620) (lf 1053965465221333056) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14698569923) (lf 134701181026340) (lf 14698569923) (lf 14698569923)) (node (lf 925761) (lf 101162049536022) (lf 925761) (lf 925761)) (lf 8486457122796149047324))) (node (node (node (lf 2483134469) (lf 954862082686713908) (lf 2483134469) (lf 2483134469)) (node (lf 7449468971) (lf 8265123247394833252438) (lf 7449468971) (lf 7449468971)) (node (lf 69825364451415) (lf 666607517949919240) (lf 69825364451415) (lf 69825364451415)) (node (lf 3457357) (lf 7969822193439333613606) (lf 3457357) (lf 3457357))) (node (node (lf 99516339626131) (lf 100064014434358) (lf 99516339626131) (lf 99516339626131)) (node (lf 4362543159) (lf 1103473177297993736) (lf 4362543159) (lf 4362543159)) (node (lf 66527500738633) (lf 972852293282758664) (lf 66527500738633) (lf 66527500738633)) (node (lf 94562295316491) (lf 972881979022852158) (lf 94562295316491) (lf 94562295316491))) (node (node (lf 8117414157133615939724) (lf 9150639005135377612858) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1026937276495052932) (lf 134704670638102) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8121147479) (lf 855760901994168332) (lf 8121147479) (lf 8121147479)) (lf 6641602571436743295004)) (node (node (lf 3825606695) (lf 1117024657037197376) (lf 3825606695) (lf 3825606695)) (node (lf 9002984002601856041108) (lf 1130504672948715562) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3162383) (lf 7969849208440028119066) (lf 3162383) (lf 3162383)) (lf 8855473069064303984668))) (node (node (node (lf 581639) (lf 7896161325630509187124) (lf 581639) (lf 581639)) (node (lf 12282405043) (lf 1117010363788755030) (lf 12282405043) (lf 12282405043)) (node (lf 15369789635) (lf 6125057697579801018376) (lf 15369789635) (lf 15369789635)) (node (lf 3490139) (lf 972868785286086694) (lf 3490139) (lf 3490139))) (node (node (lf 10805747849) (lf 981884782781349942) (lf 10805747849) (lf 10805747849)) (node (lf 1414164371814563866) (lf 134699302109192) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15906726117) (lf 666609716973174796) (lf 15906726117) (lf 15906726117)) (node (lf 100064014286859) (lf 7382745158) (lf 100064014286859) (lf 100064014286859))) (node (node (lf 10625612834976808796176) (lf 954875276826345536) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 57729259970569) (lf 1130522264061280282) (lf 57729259970569) (lf 57729259970569)) (node (lf 13872496543862660726840) (lf 7010501419716539875348) (lf 13872496543862660726840) (lf 13872496543862660726840)) (lf 8264961085922410414108)) (node (node (lf 10920940896786848202788) (lf 117656200593480) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 16510542034) (lf 138000521297968) (lf 16510542034) (lf 16510542034)) (node (lf 3490077) (lf 882793492861452320) (lf 3490077) (lf 3490077)) (lf 8412535047308448284716))) (node (node (node (lf 94568470126724) (lf 1035926878798266420) (lf 94568470126724) (lf 94568470126724)) (node (lf 103916265447589) (lf 8855473106447699329120) (lf 103916265447589) (lf 103916265447589)) (node (lf 1099008066820260036) (lf 747672311242735624) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3441003) (lf 7969822198936891752496) (lf 3441003) (lf 3441003))) (node (node (lf 1269787) (lf 1116992771602710582) (lf 1269787) (lf 1269787)) (node (lf 69823350956091) (lf 134699570249740) (lf 69823350956091) (lf 69823350956091)) (node (lf 13503584177088541540398) (lf 7969714092754625363980) (lf 13503584177088541540398) (lf 13503584177088541540398)) (lf 112155286896651)) (node (node (lf 1351717) (lf 116556688949312) (lf 1351717) (lf 1351717)) (node (lf 1974477) (lf 134700912672800) (lf 1974477) (lf 1974477)) (node (lf 1941725) (lf 81370840547348) (lf 1941725) (lf 1941725)) (lf 1035913683047809052)) (node (node (lf 128655344107691) (lf 131949851967560) (lf 128655344107691) (lf 128655344107691)) (node (lf 14564384981) (lf 138001460871230) (lf 14564384981) (lf 14564384981)) (node (lf 3457325) (lf 765702101572861988) (lf 3457325) (lf 3457325)) (lf 1116987273641459756)))) (node (node (node (node (lf 1335429) (lf 9150666019036560490540) (lf 1335429) (lf 1335429)) (node (lf 103915728511117) (lf 9150566961834990714964) (lf 103915728511117) (lf 103915728511117)) (node (lf 14832853197) (lf 5460866824533992112136) (lf 14832853197) (lf 14832853197)) (node (lf 3547567) (lf 972867686445547556) (lf 3547567) (lf 3547567))) (node (node (lf 10403094675) (lf 963870381587300406) (lf 10403094675) (lf 10403094675)) (node (lf 135802102669479) (lf 9150666053121420951658) (lf 135802102669479) (lf 135802102669479)) (node (lf 16510673062) (lf 855758702299824136) (lf 16510673062) (lf 16510673062)) (node (lf 3187075) (lf 101162049650744) (lf 3187075) (lf 3187075))) (node (node (lf 1279039888305635340) (lf 9150548933142830039098) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 55531042054213) (lf 134700107366420) (lf 55531042054213) (lf 55531042054213)) (node (lf 2056403) (lf 7969759128750899150860) (lf 2056403) (lf 2056403)) (lf 1026943867054456843)) (node (node (lf 6912598055) (lf 1035953265466703936) (lf 6912598055) (lf 6912598055)) (node (lf 48933972254741) (lf 1130496976098770982) (lf 48933972254741) (lf 48933972254741)) (node (lf 3285391) (lf 104460584468502) (lf 3285391) (lf 3285391)) (lf 8486466129995403804700))) (node (node (node (lf 10000343173) (lf 1026919677798383668) (lf 10000343173) (lf 10000343173)) (node (lf 1450033) (lf 981902374967394390) (lf 1450033) (lf 1450033)) (node (lf 1843297) (lf 972852292208476168) (lf 1843297) (lf 1843297)) (node (lf 3391829) (lf 855775193363628070) (lf 3391829) (lf 3391829))) (node (node (lf 14295474325) (lf 9150503894947532996662) (lf 14295474325) (lf 14295474325)) (node (lf 66524816023605) (lf 1103483072902791176) (lf 66524816023605) (lf 66524816023605)) (node (lf 7584161865) (lf 5682263784414951669772) (lf 7584161865) (lf 7584161865)) (node (lf 1080958476085461003) (lf 104460987465790) (lf 1080958476085461003) (lf 1080958476085461003))) (node (node (lf 2214846487) (lf 1116994970625966138) (lf 2214846487) (lf 2214846487)) (node (lf 12027664485213765386246) (lf 1103469879971020826) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 8523800631) (lf 76972794036236) (lf 8523800631) (lf 8523800631)) (lf 8633850931400998748188)) (node (node (lf 7046897703) (lf 112158642372680) (lf 7046897703) (lf 7046897703)) (node (lf 48934106587159) (lf 138000118399018) (lf 48934106587159) (lf 48934106587159)) (node (lf 3293455) (lf 738678306798600224) (lf 3293455) (lf 3293455)) (lf 9150666010240467468316))) (node (node (node (lf 1122436) (lf 8043744285419708792884) (lf 1122436) (lf 1122436)) (node (lf 12550856883) (lf 1026940570264436826) (lf 12550856883) (lf 12550856883)) (node (lf 15772442819) (lf 7231862342004387381256) (lf 15772442819) (lf 15772442819)) (node (lf 3514795) (lf 91266847932454) (lf 3514795) (lf 3514795))) (node (node (lf 14563844233) (lf 8855446061760190873654) (lf 14563844233) (lf 14563844233)) (node (lf 9224227824150620029082) (lf 1130488178260787212) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16175177933) (lf 747674506507763724) (lf 16175177933) (lf 16175177933)) (node (lf 1080966172666970123) (lf 7382827082) (lf 1080966172666970123) (lf 1080966172666970123))) (node (node (lf 1335331) (lf 1026932871938015296) (lf 1335331) (lf 1335331)) (node (lf 58829979623499) (lf 137999044952090) (lf 58829979623499) (lf 58829979623499)) (node (lf 1121531563521802424) (lf 6789149498030877360148) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 837755296893321244)) (node (node (lf 1400875) (lf 1026943867054456904) (lf 1400875) (lf 1400875)) (node (lf 66526426882133) (lf 134702523007032) (lf 66526426882133) (lf 66526426882133)) (node (lf 3244321) (lf 87968313049120) (lf 3244321) (lf 3244321)) (lf 837764092986343468))) (node (node (node (lf 918828892453707908) (lf 1116991672091082804) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 9002857885867424759972) (lf 1080987064327864416) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1099008066820014244) (lf 765686710423339016) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3162479) (lf 855780693606121520) (lf 3162479) (lf 3162479))) (node (node (lf 85232590957989897477251082) (lf 981886979388473402) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12819316918) (lf 134699570495500) (lf 12819316918) (lf 12819316918)) (node (lf 16175169712) (lf 7010501415318493364236) (lf 16175169712) (lf 16175169712)) (lf 981896874993221643)) (node (node (lf 3557072901) (lf 1035945568885194816) (lf 3557072901) (lf 3557072901)) (node (lf 1728595) (lf 1103475378200330276) (lf 1728595) (lf 1728595)) (node (lf 8523735135) (lf 747687700647411734) (lf 8523735135) (lf 8523735135)) (lf 85770363207708)) (node (node (lf 26941055131685) (lf 954875279644983372) (lf 26941055131685) (lf 26941055131685)) (node (lf 136904298930389) (lf 134703328591940) (lf 136904298930389) (lf 136904298930389)) (node (lf 3309873) (lf 792723699068698660) (lf 3309873) (lf 3309873)) (lf 8486421102795223040044)))) (node (node (node (node (lf 1597603) (lf 8264961099116549947444) (lf 1597603) (lf 1597603)) (node (lf 8707709976289488486540) (lf 1008922873220038740) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15101304989) (lf 6272523563778688778248) (lf 15101304989) (lf 15101304989)) (node (lf 3260743) (lf 7010555472807673069606) (lf 3260743) (lf 3260743))) (node (node (lf 945853788618653843) (lf 1035927976698970166) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 1107989974287311026) (lf 1103458883646619656) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 57731273498697) (lf 7969876220142187741192) (lf 57731273498697) (lf 57731273498697)) (node (lf 810733698323546123) (lf 101162452582456) (lf 810733698323546123) (lf 810733698323546123))) (node (node (lf 121506840682651) (lf 8634058113476532584506) (lf 121506840682651) (lf 121506840682651)) (node (lf 125908377182403) (lf 134700912082966) (lf 125908377182403) (lf 125908377182403)) (node (lf 1728691) (lf 7969786150348663422988) (lf 1728691) (lf 1728691)) (lf 1080989262411497483)) (node (node (lf 12215181474) (lf 125352782102592) (lf 12215181474) (lf 12215181474)) (node (lf 1531272257522401300) (lf 134701315047462) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3383707) (lf 118754235842582) (lf 3383707) (lf 3383707)) (lf 9150566931048665137180))) (node (node (node (lf 11074117765) (lf 1116991671687970868) (lf 11074117765) (lf 11074117765)) (node (lf 91882494649641645491191824) (lf 1008923972731666518) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 15101272225) (lf 6051252706886319079432) (lf 15101272225) (lf 15101272225)) (node (lf 3359063) (lf 882796792738512934) (lf 3359063) (lf 3359063))) (node (node (lf 99516339626117) (lf 954863185017077814) (lf 99516339626117) (lf 99516339626117)) (node (lf 136901614297269) (lf 134699301781512) (lf 136901614297269) (lf 136901614297269)) (node (lf 1630363545429098538) (lf 6272559594774731063308) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 918833285130780683) (lf 107759119450180) (lf 918833285130780683) (lf 918833285130780683))) (node (node (lf 4228112411) (lf 119852807815232) (lf 4228112411) (lf 4228112411)) (node (lf 48933166964805) (lf 1130494776270176282) (lf 48933166964805) (lf 48933166964805)) (node (lf 16712130791) (lf 7231817312605183361044) (lf 16712130791) (lf 16712130791)) (lf 7896017197248293535772)) (node (node (lf 7046832165) (lf 1035944469373550664) (lf 7046832165) (lf 7046832165)) (node (lf 47834326425623) (lf 138000118644778) (lf 47834326425623) (lf 47834326425623)) (node (lf 3211543) (lf 747685505382268960) (lf 3211543) (lf 3211543)) (lf 810742495222071340))) (node (node (node (lf 614411) (lf 8265123228703135580212) (lf 614411) (lf 614411)) (node (lf 12550824083) (lf 9150639022727563657306) (lf 12550824083) (lf 12550824083)) (node (lf 57731139018789) (lf 738665112659066888) (lf 57731139018789) (lf 57731139018789)) (node (lf 3457381) (lf 792726999885283370) (lf 3457381) (lf 3457381))) (node (node (lf 14564139169) (lf 9150611981338590085174) (lf 14564139169) (lf 14564139169)) (node (lf 12685107381) (lf 1103473177566429196) (lf 12685107381) (lf 12685107381)) (node (lf 15906480301) (lf 7010456379322219577356) (lf 15906480301) (lf 15906480301)) (lf 123151745286151)) (node (node (lf 11208532131) (lf 112158642372672) (lf 11208532131) (lf 11208532131)) (node (lf 182524098199620) (lf 1103483074513403936) (lf 182524098199620) (lf 182524098199620)) (node (lf 2056411) (lf 747678908983590932) (lf 2056411) (lf 2056411)) (lf 9150422815860589019164)) (node (node (lf 90068884532267570048622602) (lf 1035953265466703944) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 53332287332425) (lf 134702523285560) (lf 53332287332425) (lf 53332287332425)) (node (lf 3457321) (lf 747687702794911780) (lf 3457321) (lf 3457321)) (lf 954857684640202796))) (node (node (node (lf 9961448981879765155846) (lf 7896044233139708969014) (lf 9961448981879765155846) (lf 9961448981879765155846)) (node (lf 9002857885867424645268) (lf 9150621013826612281444) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 61029942616103) (lf 7969786148149640167432) (lf 61029942616103) (lf 61029942616103)) (node (lf 3359091) (lf 7231979461982978293816) (lf 3359091) (lf 3359091))) (node (node (lf 120409073868947) (lf 1053944574500143162) (lf 120409073868947) (lf 120409073868947)) (node (lf 12819316918) (lf 1103466581033435156) (lf 12819316918) (lf 12819316918)) (node (lf 679987) (lf 7969732107153134878732) (lf 679987) (lf 679987)) (lf 1080976068271767563)) (node (node (lf 125905692565667) (lf 117656200593472) (lf 125905692565667) (lf 125905692565667)) (node (lf 5839151171) (lf 1103486373316771876) (lf 5839151171) (lf 5839151171)) (node (lf 1040505) (lf 855774093314916374) (lf 1040505) (lf 1040505)) (lf 1116978477548503068)) (node (node (lf 11068262641749675245580) (lf 8486529206778466173004) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1117015867454570708) (lf 16845094982) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3473717) (lf 7231952429390097743908) (lf 3473717) (lf 3473717)) (lf 9150566939844758159404)))) (node (node (node (node (lf 1409359877) (lf 837768491032854580) (lf 1409359877) (lf 1409359877)) (node (lf 4228259887) (lf 1035944470984310868) (lf 4228259887) (lf 4228259887)) (node (lf 8265136760400524181660) (lf 630578721601978376) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3162443) (lf 7010591501604692099110) (lf 3162443) (lf 3162443))) (node (node (lf 10182981046450943836164) (lf 100064014368822) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1515577) (lf 1130488177992351752) (lf 1515577) (lf 1515577)) (node (lf 8121032807) (lf 74773099495432) (lf 8121032807) (lf 8121032807)) (node (lf 1053928081825431563) (lf 972881979022819390) (lf 1053928081825431563) (lf 1053928081825431563))) (node (node (lf 88521223348365) (lf 1026922978078392378) (lf 88521223348365) (lf 88521223348365)) (node (lf 125908377182341) (lf 138000118136854) (lf 125908377182341) (lf 125908377182341)) (node (lf 2007253) (lf 828739304229896204) (lf 2007253) (lf 2007253)) (lf 1117021358502264843)) (node (node (lf 3288653861) (lf 126452293746752) (lf 3288653861) (lf 3288653861)) (node (lf 119311307415701) (lf 137999850127398) (lf 119311307415701) (lf 119311307415701)) (node (lf 3326217) (lf 720660607472500762) (lf 3326217) (lf 3326217)) (lf 8486529180390187106332))) (node (node (node (lf 13221798021) (lf 1026919677798449204) (lf 13221798021) (lf 13221798021)) (node (lf 1466419) (lf 9150621006130030886998) (lf 1466419) (lf 1466419)) (node (lf 7181475939) (lf 7231844327605877866504) (lf 7181475939) (lf 7181475939)) (node (lf 3359067) (lf 91266445000742) (lf 3359067) (lf 3359067))) (node (node (lf 10256632915856606773254) (lf 963870384271835190) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1531963) (lf 1130522262853320712) (lf 1531963) (lf 1531963)) (node (lf 137454793089250) (lf 7231790286609372577804) (lf 137454793089250) (lf 137454793089250)) (node (lf 98964502642699) (lf 7382581318) (lf 98964502642699) (lf 98964502642699))) (node (node (lf 6375858207) (lf 128649974579264) (lf 6375858207) (lf 6375858207)) (node (lf 48933166964745) (lf 1130507970409906202) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577781943) (lf 7231844334202947633172) (lf 16577781943) (lf 16577781943)) (lf 819740898383806492)) (node (node (lf 3825606665) (lf 1008923970718318664) (lf 3825606665) (lf 3825606665)) (node (lf 14497276114) (lf 138000521019440) (lf 14497276114) (lf 14497276114)) (node (lf 3195163) (lf 828750297064472608) (lf 3195163) (lf 3195163)) (lf 9150395803058917769260))) (node (node (node (lf 81000833945388945089052676) (lf 1008905281033994292) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1387139475112869908) (lf 1117012562812010586) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1603336999258325028) (lf 7010510420318724866056) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3408231) (lf 93465468452906) (lf 3408231) (lf 3408231))) (node (node (lf 118759605141652) (lf 9150639002936354357302) (lf 118759605141652) (lf 118759605141652)) (node (lf 12685058205) (lf 1103483073171226636) (lf 12685058205) (lf 12685058205)) (node (lf 69826438324327) (lf 7969687071156861091852) (lf 69826438324327) (lf 69826438324327)) (lf 128649974513675)) (node (node (lf 12013854883) (lf 1035944469373550656) (lf 12013854883) (lf 12013854883)) (node (lf 14832738501) (lf 134700912394272) (lf 14832738501) (lf 14832738501)) (node (lf 2056381) (lf 855765300040679444) (lf 2056381) (lf 2056381)) (lf 963856087936139292)) (node (node (lf 129205167038635) (lf 1117019159478976584) (lf 129205167038635) (lf 129205167038635)) (node (lf 12691900407449987498068) (lf 1103500668712976446) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 3244331) (lf 747687705479266340) (lf 3244331) (lf 3244331)) (lf 1026915279751872556))) (node (node (node (lf 2214731785) (lf 8486340043499488362550) (lf 2214731785) (lf 2214731785)) (node (lf 31339772698647) (lf 9150666049822886068324) (lf 31339772698647) (lf 31339772698647)) (node (lf 108203214782563847118798886) (lf 828737102924939272) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3539315) (lf 882806686732550200) (lf 3539315) (lf 3539315))) (node (node (lf 981886983818403986) (lf 981886979388538938) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 5033730115) (lf 1103472078591655956) (lf 5033730115) (lf 5033730115)) (node (lf 2007267) (lf 7010510422517748121612) (lf 2007267) (lf 2007267)) (lf 1053958868151468043)) (node (node (lf 125905692565637) (lf 1117012562409111616) (lf 125905692565637) (lf 125905692565637)) (node (lf 14295916691) (lf 137999715713060) (lf 14295916691) (lf 14295916691)) (node (lf 991345) (lf 91264163037206) (lf 991345) (lf 991345)) (lf 8486421093999130017820)) (node (node (lf 1351106279510409228) (lf 1035940072937799756) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1558297154224275482) (lf 16845094986) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3408183) (lf 7231979450987862016036) (lf 3408183) (lf 3408183)) (lf 8486529189186280128556))))) (node (node (node (node (node (lf 548899) (lf 1035922480751755308) (lf 548899) (lf 548899)) (node (lf 130303739125925) (lf 8412679184486756958292) (lf 130303739125925) (lf 130303739125925)) (node (lf 137453652033690) (lf 16845176926) (lf 137453652033690) (lf 137453652033690)) (node (lf 3473723) (lf 90166933372964) (lf 3473723) (lf 3473723))) (node (node (lf 1812111379) (lf 100060390490166) (lf 1812111379) (lf 1812111379)) (node (lf 101717107957927) (lf 9150666050922397696102) (lf 101717107957927) (lf 101717107957927)) (node (lf 135255434215590) (lf 7231979435594699227144) (lf 135255434215590) (lf 135255434215590)) (node (lf 3473785) (lf 101160036384824) (lf 3473785) (lf 3473785))) (node (node (lf 15944730714125) (lf 9150539925943575281722) (lf 15944730714125) (lf 15944730714125)) (node (lf 1613893) (lf 1103486372243030036) (lf 1613893) (lf 1613893)) (node (lf 2023635) (lf 747674511339733004) (lf 2023635) (lf 2023635)) (lf 1053962166686400523)) (node (node (lf 1026919682161262724) (lf 1080987063388209216) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 14698569875) (lf 134701181108260) (lf 14698569875) (lf 14698569875)) (node (lf 794689) (lf 104458302767126) (lf 794689) (lf 794689)) (lf 954848891365916700))) (node (node (node (lf 2483200005) (lf 963869282075672628) (lf 2483200005) (lf 2483200005)) (node (lf 4228243495) (lf 8486484176279750525014) (lf 4228243495) (lf 4228243495)) (node (lf 69825364451359) (lf 666607518621007880) (lf 69825364451359) (lf 69825364451359)) (node (lf 3490125) (lf 828753597209968678) (lf 3490125) (lf 3490125))) (node (node (lf 117108525670547) (lf 7896125297933001785398) (lf 117108525670547) (lf 117108525670547)) (node (lf 66524816023607) (lf 1130494775062216712) (lf 66524816023607) (lf 66524816023607)) (node (lf 8121032805) (lf 74773770780680) (lf 8121032805) (lf 8121032805)) (node (lf 918828887084204043) (lf 972881979425620030) (lf 918828887084204043) (lf 918828887084204043))) (node (node (lf 8117414155484147122316) (lf 1053944575842664506) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8412670172895966150788) (lf 16845094934) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8121147447) (lf 882782497745174540) (lf 8121147447) (lf 8121147447)) (lf 7822194192156302082076)) (node (node (lf 3288653833) (lf 131949851967552) (lf 3288653833) (lf 3288653833)) (node (lf 9003002017000365523092) (lf 1130507971483648042) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3211535) (lf 855768597904474138) (lf 3211535) (lf 3211535)) (lf 9150620974244193681436))) (node (node (node (lf 1122313) (lf 8265096207105371308084) (lf 1122313) (lf 1122313)) (node (lf 12550840499) (lf 8486511200076538052698) (lf 12550840499) (lf 12550840499)) (node (lf 15369789603) (lf 6272631650169745866760) (lf 15369789603) (lf 15369789603)) (node (lf 3539291) (lf 972868785957175334) (lf 3539291) (lf 3539291))) (node (node (lf 12416458901) (lf 8412724203990356328502) (lf 12416458901) (lf 12416458901)) (node (lf 1414162721943142426) (lf 137997836992520) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15906726093) (lf 666609717644263436) (lf 15906726093) (lf 15906726093)) (node (lf 102258876825611) (lf 7382827078) (lf 102258876825611) (lf 102258876825611))) (node (node (lf 10625756950164884652048) (lf 963882476215304256) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 57730333745161) (lf 137999044821018) (lf 57730333745161) (lf 57730333745161)) (node (lf 136905775325369) (lf 738671709057744916) (lf 136905775325369) (lf 136905775325369)) (lf 8412535038512355262492)) (node (node (lf 10920940896786177097736) (lf 1008926169741606984) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 1777753) (lf 138000521347120) (lf 1777753) (lf 1777753)) (node (lf 3522845) (lf 882793494874718240) (lf 3522845) (lf 3522845)) (lf 8486322023603420708908))) (node (node (node (lf 112160656171140) (lf 9150639001836842729524) (lf 112160656171140) (lf 112160656171140)) (node (lf 103916265447573) (lf 1035951068054077536) (lf 103916265447573) (lf 103916265447573)) (node (lf 1099008066820260004) (lf 747672311913824264) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3457387) (lf 828759095439196208) (lf 3457387) (lf 3457387))) (node (node (lf 50029725442067) (lf 102259413745722) (lf 50029725442067) (lf 50029725442067)) (node (lf 69823350956087) (lf 137998105133068) (lf 69823350956087) (lf 69823350956087)) (node (lf 1974385) (lf 720652913172807692) (lf 1974385) (lf 1974385)) (lf 128649974579211)) (node (node (lf 3557072931) (lf 981902372551442496) (lf 3557072931) (lf 3557072931)) (node (lf 1974497) (lf 137999447605280) (lf 1974497) (lf 1974497)) (node (lf 1941693) (lf 855768595756695574) (lf 1941693) (lf 1941693)) (lf 1053928081825726492)) (node (node (lf 1053944578930204834) (lf 136347898544200) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 136904298930391) (lf 134703328313412) (lf 136904298930391) (lf 136904298930391)) (node (lf 3506477) (lf 7969759141945038684196) (lf 3506477) (lf 3506477)) (lf 94566456229932)))) (node (node (node (node (lf 1597573) (lf 1080958477025542188) (lf 1597573) (lf 1597573)) (node (lf 6936768500368374268044) (lf 981901275455766612) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14832853149) (lf 630578716099051528) (lf 14832853149) (lf 14832853149)) (node (lf 3162439) (lf 90166933569572) (lf 3162439) (lf 3162439))) (node (node (lf 12013707411) (lf 981884780365217846) (lf 12013707411) (lf 12013707411)) (node (lf 135802505322663) (lf 1080992561886003306) (lf 135802505322663) (lf 135802505322663)) (node (lf 135255434215590) (lf 855758702970912776) (lf 135255434215590) (lf 135255434215590)) (node (lf 3219847) (lf 101162452303928) (lf 3219847) (lf 3219847))) (node (node (lf 1279038238836817932) (lf 963872583295090746) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 55531042086981) (lf 137998642298900) (lf 55531042086981) (lf 55531042086981)) (node (lf 2056371) (lf 765688909446594572) (lf 2056371) (lf 2056371)) (lf 1053965465221333003)) (node (node (lf 6912663591) (lf 1053967664244621376) (lf 6912663591) (lf 6912663591)) (node (lf 1531272257522516036) (lf 1130500274633703462) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3318163) (lf 118753161953302) (lf 3318163) (lf 3318163)) (lf 8855401011470265925660))) (node (node (node (lf 11074084997) (lf 1035926877187342388) (lf 11074084997) (lf 11074084997)) (node (lf 4362477613) (lf 8412724221582542372950) (lf 4362477613) (lf 4362477613)) (node (lf 53332690018337) (lf 74773099102216) (lf 53332690018337) (lf 53332690018337)) (node (lf 3473749) (lf 855775194974240806) (lf 3473749) (lf 3473749))) (node (node (lf 12147925125) (lf 918834387998048310) (lf 12147925125) (lf 12147925125)) (node (lf 8120639541) (lf 1130504670667014152) (lf 8120639541) (lf 8120639541)) (node (lf 8121032777) (lf 5903624713299868942348) (lf 8121032777) (lf 8121032777)) (node (lf 94566456066059) (lf 972885277557702724) (lf 94566456066059) (lf 94566456066059))) (node (node (lf 4228128799) (lf 112155286896704) (lf 4228128799) (lf 4228128799)) (node (lf 12027736542807803314182) (lf 1130491477735243802) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7986798679) (lf 76973196771340) (lf 7986798679) (lf 7986798679)) (lf 9150359765465805717532)) (node (node (lf 7046750217) (lf 963886874261880904) (lf 7046750217) (lf 7046750217)) (node (lf 52232775721031) (lf 1103500667370799146) (lf 52232775721031) (lf 52232775721031)) (node (lf 3195157) (lf 6494001599448057430048) (lf 3195157) (lf 3195157)) (lf 1080949680932519964))) (node (node (node (lf 106507) (lf 8265105214304626065460) (lf 106507) (lf 106507)) (node (lf 12282388643) (lf 8634112174264247173210) (lf 12282388643) (lf 12282388643)) (node (lf 15772442787) (lf 738665110377365512) (lf 15772442787) (lf 15772442787)) (node (lf 3375461) (lf 7010555475006696325162) (lf 3375461) (lf 3375461))) (node (node (lf 14564139157) (lf 9150593966940080570422) (lf 14564139157) (lf 14564139157)) (node (lf 9224227824150619963546) (lf 1130491476795719692) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16175177901) (lf 765688905285681164) (lf 16175177901) (lf 16175177901)) (node (lf 102263037575179) (lf 118754235891800) (lf 102263037575179) (lf 102263037575179))) (node (node (lf 2617548835) (lf 1035940071326974016) (lf 2617548835) (lf 2617548835)) (node (lf 12175328519691862294538) (lf 1103472079396962336) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1121531563521802424) (lf 7010510426915794632724) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 7527109337371195686940)) (node (node (lf 58827831877675) (lf 1035951066443415624) (lf 58827831877675) (lf 58827831877675)) (node (lf 53332287348809) (lf 138001057923128) (lf 53332287348809) (lf 53332287348809)) (node (lf 3277089) (lf 6494001601647080685604) (lf 3277089) (lf 3277089)) (lf 9150422824656682041388))) (node (node (node (lf 139271) (lf 837769590544482358) (lf 139271) (lf 139271)) (node (lf 9002857885867424759956) (lf 1117015861346893920) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1892455) (lf 6789194527430081380360) (lf 1892455) (lf 1892455)) (node (lf 3285391) (lf 882802290296651824) (lf 3285391) (lf 3285391))) (node (node (lf 85232590957989897410068490) (lf 1008908577555349562) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12819316918) (lf 134699570544652) (lf 12819316918) (lf 12819316918)) (node (lf 974899) (lf 7231862344203410636812) (lf 974899) (lf 974899)) (lf 1008918473160097803)) (node (node (lf 6778429477) (lf 1053959967663112256) (lf 6778429477) (lf 6778429477)) (node (lf 5839167571) (lf 1130496975964553252) (lf 5839167571) (lf 5839167571)) (node (lf 8523735103) (lf 765702099425329174) (lf 8523735103) (lf 8523735103)) (lf 954848888547246108)) (node (node (lf 26941055131661) (lf 963882478899740748) (lf 26941055131661) (lf 26941055131661)) (node (lf 15101272277) (lf 134703328641092) (lf 15101272277) (lf 15101272277)) (node (lf 3375413) (lf 7969786163542802956324) (lf 3375413) (lf 3375413)) (lf 9150503889449974857772)))) (node (node (node (node (lf 106663500726404) (lf 8412535051706494795828) (lf 106663500726404) (lf 106663500726404)) (node (lf 8707709974640019669132) (lf 8486529211176512684116) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14832804045) (lf 6493884492663606050824) (lf 14832804045) (lf 14832804045)) (node (lf 3293511) (lf 792724798580326438) (lf 3293511) (lf 3293511))) (node (node (lf 1220629) (lf 1053942375476887606) (lf 1220629) (lf 1220629)) (node (lf 1107986675685277862) (lf 1130480481410842632) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 7047274597) (lf 882780300064096264) (lf 7047274597) (lf 7047274597)) (node (lf 837755296490422283) (lf 882809985267433534) (lf 837755296490422283) (lf 837755296490422283))) (node (node (lf 86322065875085) (lf 9150566947541339553850) (lf 86322065875085) (lf 86322065875085)) (node (lf 125908377247941) (lf 137999446966294) (lf 125908377247941) (lf 125908377247941)) (node (lf 9224480056518695862450) (lf 792710507210866700) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 125352782102539)) (node (node (lf 15436406946) (lf 1053968763756265536) (lf 15436406946) (lf 15436406946)) (node (lf 119311307530437) (lf 137999849930790) (lf 119311307530437) (lf 119311307530437)) (node (lf 3178761) (lf 6980091926) (lf 3178761) (lf 3178761)) (lf 981870489130188828))) (node (node (node (lf 13221601413) (lf 98964502741044) (lf 13221601413) (lf 13221601413)) (node (lf 1450156) (lf 8634103164865969160278) (lf 1450156) (lf 1450156)) (node (lf 123709823844512) (lf 6125039683181291503624) (lf 123709823844512) (lf 123709823844512)) (node (lf 3424599) (lf 91264431734822) (lf 3424599) (lf 3424599))) (node (node (lf 117108525670533) (lf 8265105215404137693238) (lf 117108525670533) (lf 117108525670533)) (node (lf 16711622839) (lf 137997836664840) (lf 16711622839) (lf 16711622839)) (node (lf 1630363545428901930) (lf 6493920523659648335884) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 1026919677798285323) (lf 972885278631592004) (lf 1026919677798285323) (lf 1026919677798285323))) (node (node (lf 6375596059) (lf 123151745351744) (lf 6375596059) (lf 6375596059)) (node (lf 57729259987013) (lf 1130496975293464602) (lf 57729259987013) (lf 57729259987013)) (node (lf 16712130775) (lf 693635711173345300) (lf 16712130775) (lf 16712130775)) (lf 8412526031313100505116)) (node (node (lf 3825508361) (lf 1117009263874179144) (lf 3825508361) (lf 3825508361)) (node (lf 52232641372183) (lf 138000118693930) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227927) (lf 747685506053357600) (lf 3227927) (lf 3227927)) (lf 810742495758942252))) (node (node (node (lf 1155085) (lf 981883683269722164) (lf 1155085) (lf 1155085)) (node (lf 6863008549520194945170) (lf 1053962168028708954) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1603338648727339076) (lf 738665113061720072) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3506533) (lf 7231979454286396899370) (lf 3506533) (lf 3506533))) (node (node (lf 14564139145) (lf 1026920779055136822) (lf 14564139145) (lf 14564139145)) (node (lf 12685107373) (lf 1130494775330652172) (lf 12685107373) (lf 12685107373)) (node (lf 62129856929895) (lf 7231817308207136849932) (lf 62129856929895) (lf 62129856929895)) (lf 123151745286155)) (node (node (lf 11476967587) (lf 963886874261880896) (lf 11476967587) (lf 11476967587)) (node (lf 182524098199564) (lf 1103486373048336416) (lf 182524098199564) (lf 182524098199564)) (node (lf 2056379) (lf 792714905257377812) (lf 2056379) (lf 2056379)) (lf 837755301054070812)) (node (node (lf 90068884532267569981440010) (lf 1080989262411497544) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 66526963769429) (lf 1103489673596534846) (lf 66526963769429) (lf 66526963769429)) (node (lf 3522857) (lf 7969741127546529169444) (lf 3522857) (lf 3522857)) (lf 963864884029161516))) (node (node (node (lf 1140957193) (lf 8043618185729653817398) (lf 1140957193) (lf 1140957193)) (node (lf 1499191) (lf 1035953267077333092) (lf 1499191) (lf 1499191)) (node (lf 57731273252903) (lf 792708308187611144) (lf 57731273252903) (lf 57731273252903)) (node (lf 3391859) (lf 855785088968278072) (lf 3391859) (lf 3391859))) (node (node (lf 102265051635858) (lf 1080966172667019322) (lf 102265051635858) (lf 102265051635858)) (node (lf 35738356228145) (lf 1130488178797658132) (lf 35738356228145) (lf 35738356228145)) (node (lf 1666396739890462770) (lf 738667311682322444) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 1117004865827602443)) (node (node (lf 125906229436579) (lf 1008926169741606976) (lf 125906229436579) (lf 125906229436579)) (node (lf 14430150867) (lf 1130507971080994852) (lf 14430150867) (lf 14430150867)) (node (lf 1040497) (lf 90166933094422) (lf 1040497) (lf 1040497)) (lf 7822338307344378200092)) (node (node (lf 1351106279510458404) (lf 9150611993433217990732) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1794139) (lf 16442523718) (lf 1794139) (lf 1794139)) (node (lf 3506485) (lf 828752496087728164) (lf 3506485) (lf 3506485)) (lf 8486511174787770613804)))) (node (node (node (node (lf 2483101701) (lf 837768495193604148) (lf 2483101701) (lf 2483101701)) (node (lf 7449485359) (lf 9150639019429028773972) (lf 7449485359) (lf 7449485359)) (node (lf 53332690034775) (lf 6124985639985762959368) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195211) (lf 7231952430489609371686) (lf 3195211) (lf 3195211))) (node (node (lf 10537312403) (lf 1008906378532159542) (lf 10537312403) (lf 10537312403)) (node (lf 35737953558581) (lf 1103469878763061256) (lf 35737953558581) (lf 35737953558581)) (node (lf 7047274569) (lf 74773770584072) (lf 7047274569) (lf 7047274569)) (node (lf 1080949679992307723) (lf 104459913445438) (lf 1080949679992307723) (lf 1080949679992307723))) (node (node (lf 6936696433977169445004) (lf 8634112156672061128762) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1026937276964839618) (lf 134702522892310) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 2007221) (lf 7231979437793722482700) (lf 2007221) (lf 2007221)) (lf 128651317035019)) (node (node (lf 3825524773) (lf 1080992560946430016) (lf 3825524773) (lf 3825524773)) (node (lf 121510330671253) (lf 134701315375142) (lf 121510330671253) (lf 121510330671253)) (node (lf 3178765) (lf 7969714100451206758426) (lf 3178765) (lf 3178765)) (lf 9150611967044938924060))) (node (node (node (lf 73735) (lf 1116991671688036404) (lf 73735) (lf 73735)) (node (lf 3691421747) (lf 1035945570495938646) (lf 3691421747) (lf 3691421747)) (node (lf 7181492323) (lf 720650711867850760) (lf 7181492323) (lf 7181492323)) (node (lf 3391835) (lf 972868784883318822) (lf 3391835) (lf 3391835))) (node (node (lf 10256777031044682629126) (lf 8265123229802647207990) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 34638576050203) (lf 134699301978120) (lf 34638576050203) (lf 34638576050203)) (node (lf 137454793089194) (lf 666609715362562060) (lf 137454793089194) (lf 137454793089194)) (node (lf 100059853537291) (lf 118754235842630) (lf 100059853537291) (lf 100059853537291))) (node (node (lf 1318945) (lf 131948912115776) (lf 1318945) (lf 1318945)) (node (lf 57729259986953) (lf 137999044624410) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577650871) (lf 720657308937617428) (lf 16577650871) (lf 16577650871)) (lf 7527091322972686172188)) (node (node (lf 7046897713) (lf 1026938369496236104) (lf 7046897713) (lf 7046897713)) (node (lf 135254427492562) (lf 138000521052208) (lf 135254427492562) (lf 135254427492562)) (node (lf 3244315) (lf 828750299346173984) (lf 3244315) (lf 3244315)) (lf 810742499382820908))) (node (node (node (lf 81000834017446539126980612) (lf 8855464075059188760628) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11363446580124630417428) (lf 8486529217773582450784) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1603338648727093284) (lf 7231871349203642138632) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3457383) (lf 7010591507102250238000) (lf 3457383) (lf 3457383))) (node (node (lf 118759605043336) (lf 1053942376819408950) (lf 118759605043336) (lf 118759605043336)) (node (lf 12684992669) (lf 1130507969470382092) (lf 12684992669) (lf 12684992669)) (node (lf 61030076833839) (lf 7010483400919983849484) (lf 61030076833839) (lf 61030076833839)) (lf 131948912050187)) (node (node (lf 15235080355) (lf 1053958868151468096) (lf 15235080355) (lf 15235080355)) (node (lf 15906480325) (lf 137999447310368) (lf 15906480325) (lf 15906480325)) (node (lf 2007277) (lf 882786895791685652) (lf 2007277) (lf 2007277)) (lf 981870486714056732)) (node (node (lf 129205167022243) (lf 126452293746760) (lf 129205167022243) (lf 129205167022243)) (node (lf 12691900407449987498056) (lf 138001460740158) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3260715) (lf 7010528450110397169700) (lf 3260715) (lf 3260715)) (lf 1035922479140831276))) (node (node (node (lf 3288473609) (lf 8633913996089433210934) (lf 3288473609) (lf 3288473609)) (node (lf 30239992635415) (lf 1080989263351119972) (lf 30239992635415) (lf 30239992635415)) (node (lf 108203214755541699262988326) (lf 828737103193374728) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3252619) (lf 882806687000985656) (lf 3252619) (lf 3252619))) (node (node (lf 119859250946194) (lf 1053944574500208698) (lf 119859250946194) (lf 119859250946194)) (node (lf 5033746499) (lf 1103473178103300116) (lf 5033746499) (lf 5033746499)) (node (lf 2007251) (lf 747674508655378444) (lf 2007251) (lf 2007251)) (lf 1080980466318344203)) (node (node (lf 125906229436549) (lf 119855223881792) (lf 125906229436549) (lf 125906229436549)) (node (lf 14698602707) (lf 134701180862500) (lf 14698602707) (lf 14698602707)) (node (lf 991329) (lf 972868784883023894) (lf 991329) (lf 991329)) (lf 9150503880653881835548)) (node (node (lf 97318390292645) (lf 9150639015030982262860) (lf 97318390292645) (lf 97318390292645)) (node (lf 1558295504352788506) (lf 16442523722) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3522871) (lf 7969849213937586257956) (lf 3522871) (lf 3522871)) (lf 8855464070661142249516))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 9150638997438796218412) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 103915728511141) (lf 9150548947436481200212) (lf 103915728511141) (lf 103915728511141)) (node (lf 15101305051) (lf 16845226078) (lf 15101305051) (lf 15101305051)) (node (lf 3506491) (lf 90166262317092) (lf 3506491) (lf 3506491))) (node (node (lf 1812127763) (lf 918834384642506806) (lf 1812127763) (lf 1812127763)) (node (lf 105015777091751) (lf 1080990362862747750) (lf 105015777091751) (lf 105015777091751)) (node (lf 15503999142) (lf 855758700689211400) (lf 15503999142) (lf 15503999142)) (node (lf 3506553) (lf 972878680487936056) (lf 3506553) (lf 3506553))) (node (node (lf 18143888187405) (lf 954865384040333370) (lf 18143888187405) (lf 18143888187405)) (node (lf 46734412161093) (lf 134700107120660) (lf 46734412161093) (lf 46734412161093)) (node (lf 2023603) (lf 765688907164893196) (lf 2023603) (lf 2023603)) (lf 1080983764853276683)) (node (node (lf 1026919682631049348) (lf 1117015860944044096) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 8043744303020015894674) (lf 134701181157412) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3195139) (lf 972881979022753814) (lf 3195139) (lf 3195139)) (lf 8265105201110486532124))) (node (node (node (lf 4630683653) (lf 981883680853590068) (lf 4630683653) (lf 4630683653)) (node (lf 7449468967) (lf 8634058128869695373398) (lf 7449468967) (lf 7449468967)) (node (lf 12913288357932669026334) (lf 855758700152012808) (lf 12913288357932669026334) (lf 12913288357932669026334)) (node (lf 3539277) (lf 828753597881057318) (lf 3539277) (lf 3539277))) (node (node (lf 117110136283283) (lf 8412634131997808754742) (lf 117110136283283) (lf 117110136283283)) (node (lf 8120639543) (lf 1130496974085505032) (lf 8120639543) (lf 8120639543)) (node (lf 7047258185) (lf 74774173515784) (lf 7047258185) (lf 7047258185)) (node (lf 1026915279751708683) (lf 972881980096708670) (lf 1026915279751708683) (lf 1026915279751708683))) (node (node (lf 8117414157133615890572) (lf 9150666026733141884986) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1026937276964839556) (lf 16442523670) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 8523800679) (lf 76972793839628) (lf 8523800679) (lf 8523800679)) (lf 7895981168451274506268)) (node (node (lf 7046832167) (lf 136347898544192) (lf 7046832167) (lf 7046832167)) (node (lf 9003002018649834291348) (lf 1103489672254357546) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3244303) (lf 855768598575562778) (lf 3244303) (lf 3244303)) (lf 1035913684658733084))) (node (node (node (lf 4899086345) (lf 9150539922645040398388) (lf 4899086345) (lf 4899086345)) (node (lf 12148170915) (lf 9150593986731289870426) (lf 12148170915) (lf 12148170915)) (node (lf 15772475619) (lf 6493992579054663139336) (lf 15772475619) (lf 15772475619)) (node (lf 3277151) (lf 91266445197350) (lf 3277151) (lf 3277151))) (node (node (lf 14563942549) (lf 8486511180285328752694) (lf 14563942549) (lf 14563942549)) (node (lf 105015911211163) (lf 1103463281961631756) (lf 105015911211163) (lf 105015911211163)) (node (lf 15906726061) (lf 666609718046916620) (lf 15906726061) (lf 15906726061)) (node (lf 1026922976333217803) (lf 118753564753994) (lf 1026922976333217803) (lf 1026922976333217803))) (node (node (lf 15100813469) (lf 981896874993221696) (lf 15100813469) (lf 15100813469)) (node (lf 99135754527523827993837576) (lf 134700510019610) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 136905708437720) (lf 738671709728833556) (lf 136905708437720) (lf 136905708437720)) (lf 9150404801462079504412)) (node (node (lf 10920940896786848202760) (lf 1035947767908483144) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 53332287348821) (lf 1130507972423172152) (lf 53332287348821) (lf 53332287348821)) (node (lf 3178785) (lf 87967910117408) (lf 3178785) (lf 3178785)) (lf 9150404810258172526636))) (node (node (node (lf 112161729912964) (lf 1053941277307781172) (lf 112161729912964) (lf 112161729912964)) (node (lf 101716973625493) (lf 1053965466563592288) (lf 101716973625493) (lf 101716973625493)) (node (lf 1099004218327990436) (lf 747672312316477448) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3506539) (lf 7969849220534656024624) (lf 3506539) (lf 3506539))) (node (node (lf 50031738724379) (lf 954865381221597242) (lf 50031738724379) (lf 50031738724379)) (node (lf 69823216705591) (lf 1103500665357533196) (lf 69823216705591) (lf 69823216705591)) (node (lf 7584210993) (lf 6125057699778824273932) (lf 7584210993) (lf 7584210993)) (lf 131948912115723)) (node (node (lf 3557138469) (lf 1008923970718318656) (lf 3557138469) (lf 3557138469)) (node (lf 16175079629) (lf 1103473179177041956) (lf 16175079629) (lf 16175079629)) (node (lf 1810621) (lf 84668703784982) (lf 1810621) (lf 1810621)) (lf 1080949679992602652)) (node (node (lf 128655344099490) (lf 8486457149184428113996) (lf 128655344099490) (lf 128655344099490)) (node (lf 15101272279) (lf 1103500669115629636) (lf 15101272279) (lf 15101272279)) (node (lf 3522861) (lf 765702103586127908) (lf 3522861) (lf 3522861)) (lf 1116987273641525292)))) (node (node (node (node (lf 1335443) (lf 1116987274044571692) (lf 1335443) (lf 1335443)) (node (lf 8707709976289488486564) (lf 8412724220483030745172) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15101305045) (lf 6051162634893771505672) (lf 15101305045) (lf 15101305045)) (node (lf 3211591) (lf 90167336304676) (lf 3211591) (lf 3211591))) (node (node (lf 14161191059) (lf 1008906378532094006) (lf 14161191059) (lf 14161191059)) (node (lf 855785096552530086) (lf 1117021358905032810) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 62129454243941) (lf 855758703373565960) (lf 62129454243941) (lf 62129454243941)) (node (lf 3416479) (lf 972878681561825336) (lf 3416479) (lf 3416479))) (node (node (lf 88521223397525) (lf 8265123232001670463546) (lf 88521223397525) (lf 88521223397525)) (node (lf 117111747289283) (lf 134700509380630) (lf 117111747289283) (lf 117111747289283)) (node (lf 1859795) (lf 7010555458514021908492) (lf 1859795) (lf 1859795)) (lf 123153758814219)) (node (node (lf 88859811120685952352403462) (lf 1080989262411497536) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1531272257522515988) (lf 1103483074916057126) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3514795) (lf 6979895318) (lf 3514795) (lf 3514795)) (lf 9150548916650155622428))) (node (node (node (lf 13221568645) (lf 1053941275965259828) (lf 13221568645) (lf 13221568645)) (node (lf 7583703085) (lf 8486511197877514797142) (lf 7583703085) (lf 7583703085)) (node (lf 6510338081) (lf 74773770190856) (lf 6510338081) (lf 6510338081)) (node (lf 3490133) (lf 855775195645329446) (lf 3490133) (lf 3490133))) (node (node (lf 14295408773) (lf 8412670160794827784246) (lf 14295408773) (lf 14295408773)) (node (lf 8120705081) (lf 1130507969201946632) (lf 8120705081) (lf 8120705081)) (node (lf 61030076604459) (lf 6051198665889813790732) (lf 61030076604459) (lf 61030076604459)) (node (lf 837768490630152203) (lf 107759119417412) (lf 837768490630152203) (lf 837768490630152203))) (node (node (lf 6375612447) (lf 116553870278720) (lf 6375612447) (lf 6375612447)) (node (lf 12027736550504451858438) (lf 1130493676758532122) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 7986798647) (lf 81370839957524) (lf 7986798647) (lf 7986798647)) (lf 774704906270769180)) (node (node (lf 3825606693) (lf 1008922871206674504) (lf 3825606693) (lf 3825606693)) (node (lf 52232775720983) (lf 138000118562858) (lf 52232775720983) (lf 52232775720983)) (node (lf 3227925) (lf 6789149504627947126816) (lf 3227925) (lf 3227925)) (lf 1116978477951549468))) (node (node (node (lf 221195) (lf 9150548929844295155764) (lf 221195) (lf 221195)) (node (lf 12282388627) (lf 9150621008329054142554) (lf 12282388627) (lf 12282388627)) (node (lf 1876069) (lf 7969732104954111623176) (lf 1876069) (lf 1876069)) (node (lf 3391845) (lf 792726997603581994) (lf 3391845) (lf 3391845))) (node (node (lf 12416458889) (lf 1008906380545622070) (lf 12416458889) (lf 12416458889)) (node (lf 9224218816401005428890) (lf 1103472078054785036) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15906676941) (lf 792710503452557324) (lf 15906676941) (lf 15906676941)) (node (lf 116553870213131) (lf 118754638626904) (lf 116553870213131) (lf 116553870213131))) (node (node (lf 2885984291) (lf 1080976068271767616) (lf 2885984291) (lf 2885984291)) (node (lf 1679437) (lf 1103473178908606496) (lf 1679437) (lf 1679437)) (node (lf 136905573990584) (lf 747678906701889556) (lf 136905573990584) (lf 136905573990584)) (lf 8043618171436002656284)) (node (node (lf 90067113590792198824411146) (lf 1117015860944044104) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 66526963769431) (lf 1103500668310323256) (lf 66526963769431) (lf 66526963769431)) (node (lf 3227943) (lf 6789149506826970382372) (lf 3227943) (lf 3227943)) (lf 837764097147093036))) (node (node (node (lf 253969) (lf 837769591081353270) (lf 253969) (lf 253969)) (node (lf 9002839869819446395028) (lf 8634112179761805312100) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 57731273482311) (lf 7010555456314998652936) (lf 57731273482311) (lf 57731273482311)) (node (lf 3309935) (lf 96764003139632) (lf 3309935) (lf 3309935))) (node (node (lf 102814874558611) (lf 1026922976333267002) (lf 102814874558611) (lf 102814874558611)) (node (lf 1564858) (lf 137998105427980) (lf 1564858) (lf 1564858)) (node (lf 811091) (lf 738667309400621068) (lf 811091) (lf 811091)) (lf 1026932871938015243)) (node (node (lf 55528894341157) (lf 1080981565829988416) (lf 55528894341157) (lf 55528894341157)) (node (lf 6107603027) (lf 1103478676735262756) (lf 6107603027) (lf 6107603027)) (node (lf 8523604031) (lf 792723697592205334) (lf 8523604031) (lf 8523604031)) (lf 1008892084880998428)) (node (node (lf 24741897609229) (lf 9150566957436944203852) (lf 24741897609229) (lf 24741897609229)) (node (lf 16711885013) (lf 16844931142) (lf 16711885013) (lf 16711885013)) (node (lf 3391797) (lf 792723701350400036) (lf 3391797) (lf 3391797)) (lf 9150539918246993887276)))) (node (node (node (node (lf 1089541) (lf 9150404814656219037748) (lf 1089541) (lf 1089541)) (node (lf 8707709976289488437388) (lf 9150611997831264501844) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14832803997) (lf 7010393326728413020168) (lf 14832803997) (lf 14832803997)) (node (lf 3342663) (lf 7969786164642314584102) (lf 3342663) (lf 3342663))) (node (node (lf 46732801187861) (lf 1080963973643763766) (lf 46732801187861) (lf 46732801187861)) (node (lf 1107989974287311014) (lf 1103463281693196296) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 62129454243913) (lf 882780300735184904) (lf 62129454243913) (lf 62129454243913)) (node (lf 85766202163211) (lf 7969876249829001691198) (lf 85766202163211) (lf 85766202163211))) (node (node (lf 121506572230805) (lf 981886981804605498) (lf 121506572230805) (lf 121506572230805)) (node (lf 117111747289221) (lf 134701180551190) (lf 117111747289221) (lf 117111747289221)) (node (lf 2040053) (lf 7010591487311040937996) (lf 2040053) (lf 2040053)) (lf 126452293746699)) (node (node (lf 126456052375714) (lf 1080990361923141696) (lf 126456052375714) (lf 126456052375714)) (node (lf 117112149942421) (lf 137999849963558) (lf 117112149942421) (lf 117112149942421)) (node (lf 3227913) (lf 7010483408616565243930) (lf 3227913) (lf 3227913)) (lf 8486511165991677591580))) (node (node (node (lf 11074183301) (lf 954862082686779444) (lf 11074183301) (lf 11074183301)) (node (lf 1966257) (lf 9150611998930776129622) (lf 1966257) (lf 1966257)) (node (lf 1859683) (lf 6493974564656153624584) (lf 1859683) (lf 1859683)) (node (lf 3178841) (lf 972868784883286054) (lf 3178841) (lf 3178841))) (node (node (lf 117110136283269) (lf 8634040096878999814198) (lf 117110136283269) (lf 117110136283269)) (node (lf 16711622837) (lf 137997836697608) (lf 16711622837) (lf 16711622837)) (node (lf 1630361895557480490) (lf 6789068428839538032652) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 1053941275965161483) (lf 107759522349124) (lf 1053941275965161483) (lf 1053941275965161483))) (node (node (lf 4228112407) (lf 125351037042752) (lf 4228112407) (lf 4228112407)) (node (lf 40136939708425) (lf 1130500273828397082) (lf 40136939708425) (lf 40136939708425)) (node (lf 16712130743) (lf 7969687075554907602964) (lf 16712130743) (lf 16712130743)) (lf 8633886960198017777692)) (node (node (lf 7046897701) (lf 116556688949320) (lf 7046897701) (lf 7046897701)) (node (lf 103367511432038939215151174) (lf 1130507971886301232) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3277079) (lf 792721502327144480) (lf 3277079) (lf 3277079)) (lf 8486313016404165951532))) (node (node (node (lf 42334217805837) (lf 8634085131775761973300) (lf 42334217805837) (lf 42334217805837)) (node (lf 1482805) (lf 9150666044325327929434) (lf 1482805) (lf 1482805)) (node (lf 1603338648727339044) (lf 6494001586253917896712) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3539301) (lf 882798992432857130) (lf 3539301) (lf 3539301))) (node (node (lf 101165808386184) (lf 9150620988537844842550) (lf 101165808386184) (lf 101165808386184)) (node (lf 12685107357) (lf 1130496974353940492) (lf 12685107357) (lf 12685107357)) (node (lf 69826572574827) (lf 693631313126834188) (lf 69826572574827) (lf 69826572574827)) (lf 125351036977163)) (node (node (lf 12013838499) (lf 1008922871206674496) (lf 12013838499) (lf 12013838499)) (node (lf 1495237412451287052) (lf 1130507970812559392) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2056429) (lf 828743702276407316) (lf 2056429) (lf 2056429)) (lf 85766739329052)) (node (node (lf 102815948431523) (lf 1117018059967332424) (lf 102815948431523) (lf 102815948431523)) (node (lf 66526426865737) (lf 138001460543550) (lf 66526426865737) (lf 66526426865737)) (node (lf 3162411) (lf 747687704405524516) (lf 3162411) (lf 3162411)) (lf 981879282807078956))) (node (node (node (lf 2214731789) (lf 8264979114614571089974) (lf 2214731789) (lf 2214731789)) (node (lf 34638441930791) (lf 8855491123045232099428) (lf 34638441930791) (lf 34638441930791)) (node (lf 61029808136231) (lf 7010591485112017682440) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424627) (lf 7969849224932702535736) (lf 3424627) (lf 3424627))) (node (node (lf 119857237680274) (lf 1116994970222854202) (lf 119857237680274) (lf 119857237680274)) (node (lf 35738356162593) (lf 1103469879568367636) (lf 35738356162593) (lf 35738356162593)) (node (lf 2023669) (lf 6494001588452941152268) (lf 2023669) (lf 2023669)) (lf 112158642372619)) (node (node (lf 99517413499013) (lf 1035947767908483136) (lf 99517413499013) (lf 99517413499013)) (node (lf 14698586323) (lf 1103489671851704356) (lf 14698586323) (lf 14698586323)) (node (lf 1040481) (lf 828753594659684374) (lf 1040481) (lf 1040481)) (lf 7896125283639350624284)) (node (node (lf 1351106279510458380) (lf 1026932873683042380) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 52232909840411) (lf 16442572870) (lf 52232909840411) (lf 52232909840411)) (node (lf 3522869) (lf 828752498369429540) (lf 3522869) (lf 3522869)) (lf 9150593961442522431532)))) (node (node (node (node (lf 4630585349) (lf 98960878862388) (lf 4630585349) (lf 4630585349)) (node (lf 3154468903) (lf 1080980467258097748) (lf 3154468903) (lf 3154468903)) (node (lf 69825498701915) (lf 6493920521460625080328) (lf 69825498701915) (lf 69825498701915)) (node (lf 3391821) (lf 828753595599355942) (lf 3391821) (lf 3391821))) (node (node (lf 12147925139) (lf 1080963973643829302) (lf 12147925139) (lf 12147925139)) (node (lf 3825655861) (lf 1130491476527284232) (lf 3825655861) (lf 3825655861)) (node (lf 62129454227529) (lf 74773770616840) (lf 62129454227529) (lf 62129454227529)) (node (lf 85770362912779) (lf 104460584534078) (lf 85770362912779) (lf 85770362912779))) (node (node (lf 8117288054694580748428) (lf 9150620990736868098106) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 954875284410613892) (lf 138001460477974) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 8523817079) (lf 855760899712466956) (lf 8523817079) (lf 8523817079)) (lf 131949851967499)) (node (node (lf 2617548809) (lf 1117021358502264896) (lf 2617548809) (lf 2617548809)) (node (lf 9003002018649834406084) (lf 137999850258470) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3195149) (lf 7231952423892539605018) (lf 3195149) (lf 3195149)) (lf 1026906485403975708))) (node (node (node (lf 188423) (lf 98964502806580) (lf 188423) (lf 188423)) (node (lf 3959857203) (lf 1053959969005453398) (lf 3959857203) (lf 3959857203)) (node (lf 15504023779) (lf 720650713478463496) (lf 15504023779) (lf 15504023779)) (node (lf 3440987) (lf 91266445033510) (lf 3440987) (lf 3440987))) (node (node (lf 10256777044239291965446) (lf 8634058111277509328950) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1414164371814629418) (lf 137997836861448) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1126029664987136170) (lf 666609715630997516) (lf 1126029664987136170) (lf 1126029664987136170)) (node (lf 954863182198259723) (lf 118754638495814) (lf 954863182198259723) (lf 954863182198259723))) (node (node (lf 53330676293661) (lf 136347495497792) (lf 53330676293661) (lf 53330676293661)) (node (lf 57730333745221) (lf 137999044657178) (lf 57730333745221) (lf 57730333745221)) (node (lf 1117028512710705334) (lf 7969714097152671875092) (lf 1117028512710705334) (lf 1117028512710705334)) (lf 7822239228152575868956)) (node (node (lf 7046832137) (lf 1035945568885194824) (lf 7046832137) (lf 7046832137)) (node (lf 135254427492562) (lf 138000521216048) (lf 135254427492562) (lf 135254427492562)) (node (lf 3375389) (lf 855771897110446112) (lf 3375389) (lf 3375389)) (lf 6863008545114027376684))) (node (node (node (lf 95118293049477) (lf 9150611980239078457396) (lf 95118293049477) (lf 95118293049477)) (node (lf 1387137825643986964) (lf 9150612004428334268512) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 125909316706469) (lf 747672309632122888) (lf 125909316706469) (lf 125909316706469)) (node (lf 3539303) (lf 7231952435987167510576) (lf 3539303) (lf 3539303))) (node (node (lf 118759605141640) (lf 9150666024534118629430) (lf 118759605141640) (lf 118759605141640)) (node (lf 1564735) (lf 1103489670241091596) (lf 1564735) (lf 1564735)) (node (lf 69826438291503) (lf 7231844329804901122060) (lf 69826438291503) (lf 69826438291503)) (lf 136347495432203)) (node (node (lf 12013887651) (lf 1080980466318344256) (lf 12013887651) (lf 12013887651)) (node (lf 13758931085) (lf 1103500666699710496) (lf 13758931085) (lf 13758931085)) (node (lf 2007261) (lf 882786897804951572) (lf 2007261) (lf 2007261)) (lf 1008892084880932892)) (node (node (lf 102266125508770) (lf 128651317035080) (lf 102266125508770) (lf 102266125508770)) (node (lf 123709622509781) (lf 134702925938750) (lf 123709622509781) (lf 123709622509781)) (node (lf 3375405) (lf 7231889378995314442276) (lf 3375405) (lf 3375405)) (lf 1053936877918748716))) (node (node (node (lf 3288604689) (lf 8855274924974350483510) (lf 3288604689) (lf 3288604689)) (node (lf 34638307581975) (lf 1117018060370149476) (lf 34638307581975) (lf 34638307581975)) (node (lf 108203214782563847118569510) (lf 7969822176946659196936) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3375481) (lf 7969876246530466807864) (lf 3375481) (lf 3375481))) (node (node (lf 1286173) (lf 102263037689914) (lf 1286173) (lf 1286173)) (node (lf 14161584323) (lf 1103475377126588436) (lf 14161584323) (lf 14161584323)) (node (lf 2007219) (lf 747674508923813900) (lf 2007219) (lf 2007219)) (lf 116556688949259)) (node (node (lf 810742502000967812) (lf 1026943867054456896) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 14430134467) (lf 137999715745828) (lf 14430134467) (lf 14430134467)) (node (lf 991297) (lf 91266444738582) (lf 991297) (lf 991297)) (lf 7896161312436369653788)) (node (node (lf 97318390292621) (lf 1080976069211586636) (lf 97318390292621) (lf 97318390292621)) (node (lf 137453719216338) (lf 16845176906) (lf 137453719216338) (lf 137453719216338)) (node (lf 3359035) (lf 855774096133701668) (lf 3359035) (lf 3359035)) (lf 9150611975841031946284))))))
set_option maxRecDepth 524288 in
private def p21541 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16dc2eb80f91e0e3c94087800f04e21d944338167101116de2b981630252156c27c85530a1a15442aa85b701f23c1c792810f001e09c430081670eca20242bc87de8ecb156c2ab85510aaa1cde0f382148c0315442f4c8670af220ba2dbc5d70bfe04a402285b70bbb0ad42a88579133d175e2ff8129008a16dc15a85511ecd16de7ae80d6829b1a3c3004129829a2cdc0948af50b6e2a6c0648b39037a2d222dbc14d15f22cda0a6c12915ea0534119c02b0095053654d814d02522bd40668b3903822d220a6cb43029a08cc5a445b1841208d2119c03d02522bd42ff8275038206e40d68b39165e2ccc133803702a60a1c0bf8b11167603140f4820903fa3d2c5968acb166a3cc403d8019044201242ca868b0b62175c05d800103a104a62ff8275012a3ba409480cf01a62c4454d8b43007e006c78c8b3b026e3d6c2d8868b0b2a2be459b8235029a012403a8acb04122cbc0dc8b48829b0d145a44129825208cc59b855b0ab202540908ee90bfe0ad42f48acd1ea62cbc13a814d167621f45888f2b046a00fc7ad8b351e6207a42db8221029e19b42ee414d84662cdc2ad8559012a048477485ff056a17a45668f53165e09d41438b33162208d4020814d1eb607a40ff85b7166a3cc4336821f0bbb17740e845e98aa21d942bf87a88467156c2ac809502422cb42ff8ee905620a6c2a8855504661cdc3b2875105ee2c5459d819b050e2cca119cb2d0ab202542ff8ee9056213e42a8850b04660e842f482f716760a1c59980d903363cdc59745e992ba20ba119c095159a2cb403f85ff1dd20ac413a855101aa2c440948a9b007e3d6c0d881a50b622cbc599868b00660a1c0a985e9167605fc10d82f703d208cc7b4c57513413ba677485fe92bb025c4ae4f5384123d12774c50d0a0222fe78c8292916f2ccc0d28b3690cb2c942b88b2890af17cc2e9c6710ba517fe2ff8f6d1ee9163e2c7862e8bff15442aa85ff1dd215e447945ff8aa217fc44a85ff0aa2155412088b710ca058c1768857053622fc7a9882e917f215c2a882b71ed1215e59d855b09f2154c2868555178e215c45f826c90cb156c27c850d10ca09c42a9855505da2cec45fc09f015203ea432c5ff09f214242ab85510aaa0bb44178b7502da11944c6485789f214042a8829b054e0a7c432854b07e215dc42b463d8d1e18f245bc5ff0aa226822ffc4f90a12155c2a8855505da22dc5e388bf04820b042ff86910bda15fc7bc82b70af2219c12c816302da119453c4f798aa215e45474f718b0a299a45fc5511ee122de2aa82ed09f2154c280855105360abc15188db11ba22fc2a583e9116e108c5ee462b8d1e18aa7bbc23f04b53dce11f82c09edb15442aa8f731eda3ba27bac5510aaa3dcc479487d96662cec28685010aa21554588829904fe21f47b9c5511ee60b8417389a09ee7154446e82e311293dc62bc88dc9edf160c5464f6d85ca21f27b5c23f04b13da62b9899e9ecf26847b2c57f151d3d8e12082e705813d8659a84af167d3b9e7738a9a9eab0ed40438f549ebf2f440de8c0496d306c45b44f5d81163c1a57cc1bf16912b365668af9159204045654af9820e040c57a4acd95f22cb40828acc962b08fc7a941299e962c440948b149eb702ec043808315e93d5e0e88f2180e63c842ec4ad78d16175a568cf5715a22b5a7acc0bb16353d5e0f881ed16d9165e33e85969eab00fc03985ab01813d4e12c868705813d4634885fe9e9f267c2b989a09e9b033c5534f4b825604c45964ad183d62b422f7c5ef04b13d265cb847717dd167e346859e9e8f115c0c3c4f5030e19327a2c03300c53d0e34685d880b701cc02d85a30d1616727a0c02900c53cfe2ad8559005200ac0924f3d8b4e01ca79dc14b03cd0cc617e83b506613ce600781e696a33c945a8458b807e162a2c6c58d00e53cde016804a9e6b00fc05d458b8b1601ca2f5c67d0b6916ae2da867d0b4d162e2c585a88b1b16ac119858d0bd53cce098813516493cc6027805116693cbe34585b09e5b0a1c0c94f2b8aaa1544794c15903cd162e2c585b701753c9e09880ba9e4b044478e4f238d1a16ea306c68b0c193c8634685a49e3f00a40254f1d8aaa154c07c4f1b8b9216b634685ac9e33155417741878d2219ca0c0c1810016061a78bc15303253c560a981949e2700bc0254f11901e15e43f14f078aaa154c07e45fd8aaa0bb22c8c5910bf91a1e78385fe82bb146c1f0854a82b7056c0ae85148b1f163c3434f0f8d1e17ba786c51d1e190ede2968329076d3c36121826c9e170b5c0548f088bf31a442fc4f098a2e091415b826c9e0f1a442f64f058a360914058826c9e0708f40c682808cef19dc27a463b8c761a442df45938b2618ec1fc46438c86192c3034f018c523bfe348863a8a8f145c2a34633876e18a434886328be31a0c2f84efd8a560b941404efb87923be61b6838c9def0024008831e82af055c0aa8ef09deb3bc4779c15503c10b3e2aa82d5059d3bc62aa82ce9ddf184c776c66d0b6d3bae169824504d51536299854c8a9f145c2a74ee98aa215544924171813e05c400a43c1878214141dd4ee7956e0fdc55f4ee582fa05d400a4ee388320b742b44ee1883215a276fc6810c9f1a3c3274edd882215a276dc34b07f93b661bc837b00293b5e12082e1057d3b5620e837107f13b4e0c682a30385) (ReplayFast.packedGroup 6 0x17642578b5d1e4a2b922d4c5010a1212345d785bb0b5116ae000810f16962ccc7b088bf033e2cba10cc001021e00f410c805100e6169c33e85b50b5612bc5cb8865164116ae01e8b2910ca2e7a10cc03d04322e2c58d805304fe01cc2d58f5891d704dc5948b2110eb12bc58d486584fe02ea2eccb651e4a2bba2ddcbb508ee2e2a2d4cbb517162c6c2b8827f11b1109e3068594831f00042a985510aaa2cec0c78ba4843300042a985510aaa2cfc5d5818f9e7203f2072c13702762c92000cf1901ca00040c78f7b17ad063e0c78000839f2e445f185530a1214042a8848d17ae11dc5264001800201f40e78bb7178a08645df41cf81ca000403a8ee9039e0d267958f791729073e000807512ba073c5bf42198ae200040728553008e27220e7c0e50aa61424280848d15aa11dc52881cf0ae20cf460241cf8aa6271a0c7c2bd000203942a98555008e23ea075cf230c1d0216286850100070a6432340019e32039447e8f2b172a16a42e7804f007a0d240c788fd1e56086403985a50d1a187407284270b52173c027803d0692063c47e8f2b043201cc2d2868d0c3a17642dd80e5057a03b407580030002021407f81cf03d207b40f585550aa6039415e8917009e243c796857100c62c3401b8b888b5323f479580e50b522e52323c87511d516a647e8f2b174a173c027803d0692063c10c80730b5219b432385a50d1a16ec07280e310c923f61a488fd12260af45c649138a021424246818f01ca154c2a885551226245c48884db17fd23f61a48bbb11fa2e2a5ddc1a506912e360d28b9086933c640c78bbb031e2edc099804f007a2f1411480730b4a1a3430e80e5171a3cac5d08349121d2fce33a865a971b1404284848d0aa62edc5c68bc5177e2f862b8847714a10d265db8b7b1789063e799855505de0d240c78f2b01ca2e565d48bf917ae2fcc5bdc5530aaa0af42b8891686933c640c78f2b009e00f41a48f5d00e61694346861d031e3cac4874349831e3cac072804f007a3d7403985a50d1a18741a48ba5084f2f8c4848bd88693013c01e807301ca154c2aa8b7b0b5219b432380e50aa6109c1a4490f81ca013c6038baf17f6242617e834c8c23154c2aa8917121e108448445cf826604d45ee418f8aaa0bbc0c78bdd026a063c5c8804f007a2f645eb8b3917c60bf423b80730b4e19f4308832d067a2f82214c1031e0d063e59c8ad50266013c01e80730b5219b432380e50aa61424280848d031e2e6c5cf85710852294419489c8831f04cc027803d00e6169c33e85cf01ca154c2a88555172a11dc4888a51057a0b9c2b88baf1e76063a5cac0e50aa61554603834916f70af42b78916885315c42144ad581ca154c2aa8bf3172a2fe42b88917057a2ea445f819f16f525765c5895d15a93ba656e895d17492f0e03985ab01792dfe5da895d15dd2da617b88f2966f06940d68bc291fb15442aa81e702aa2da21a4cbb51e562e7c0cf8b368437086c1128b8c81cb2dfc6038bfb01ca01f403a8bbf15d23c645ee895d175e12bc15e85510aaa011c47e41d59736301c28485010aa215545f9848d08ee2472072cb7f17f6039478c8bdc81cb2dfc60380e51e563ba45d740e596fe301c0278133007a08a403985a50d1a17645cd80e5175e12bc15e815103a903965bf8b9b180e013c099803d045201cc07281a5177d03962d2868d0b0e168c345859d16fe013c01e85510aaa25740f181e715d207a40a5801900ba01641a480e5000d2f8e78c8be297ff2e7c0d28bc480bb006402e45b797de15542db8bff08e224825bfc3f716fe2eac2aa8f7f17de0af47ad4b7f87ee15442aa8f2b03ce2e5c0aa819f16fd2b6603e807515b12d0e572821303da2d0a7bfc2ef17b13df660383b516513dee28585010786154c2a88bdd163e2f8c1da8f67144d3de628585010786154c5d28b1b175e2ed41da857114553d6e6008bfb0ae23d6a213c571084e3dd62c2897c9dd30af42a885551dd13db659283f716413d765968f5c9ecf12bc5ec4f5d974a088c5f14a9b876a02f2432cf310aa6155454d891701da021c4324a9b95360af458d8baf0ae20ed42144f5b8a1614041e185530aaa245c48683f7076a2c827a9c10f1e973d845a54f2d95ca2bbc1fb834d895e0d32783c5530ae20fdc3ca4b2d84422cb2774c4af0ada24925a4c5a300e52d0e17b82bd0f95086610c821b17492ce659c822704522e4259ccb9f044a2f8a33ac68f0cea13d23efc67d0b6a1f7a43ac5530aaa21d417082e5122d23ae2a98555111a25f417388ea966f2ed445f8b888433088410c8bb6966b00f400f834300912cb61148bb495f32e9413c8ba295eb2f6413c8bcc90eb154c2aa88c305c621d22dec5eb0b792b2e7b688f295372a6c5a548bf82aa22fa54dc2bd1769185e0aa82128c13182430b495d8aa215540ff81e2917f15442aa81fd03c921f60a98f2c90cf00f403a8059009220262cb85a08fbf021c05d4765857a073a300c051039d17be0ca85b78a121404241410f821e15cc2db45dd8d1e17ba2ebcf070116049a2dbc5ff0a1a140445f810f0bba17fa087c1290bfe156c27c85530a1a15442aa85d701f2043c2db886704da0acc7b345b782523c1c00785510aaa24942db85ff0a1a140445f850d0a12140414d8b1505be0a6424181948b6f04a42ad84f90aa614342a8855502c6)) (q (ReplayFast.packedGroup 6 0x19722dbc6710c4516ae33886188b5319c4329454b8d22152a2d3c6910cc1169634886588b47192433745898cda18e22c3c66d0b9913d633d84f48a9b19e427a454b8ce613d2003c589000d1526043803f1e4d057629a815c89f30b4c78444bf85a63c1225ec5170a99119628c846484df147413742718a3a09c2165c55505950e8628d83a08977154425f44018aa61002201c55308050ffe2a983fe88c71464231446b8a3211aa233c51908cd11a628c8468874f146c1d343a38a360e8a1cfc51b073d0e9628d83a4891b154425e444b8aa212ea136c51d04d909ce28e827284d7147413544298a2e1522202c5170a950b462aa82d0859b155416642c98aaa0b221a4c55308090bde299854685eb1474775429180022aea10dc0011559083e0008aa483a7000455741cf889600520c7c1f9025317cc08fc6710bc5047626785688177047c2b3811c810b17f400140739e32000a036c0090095008e04180ba8007008c2ec80028047000c2a9855501fa003c01185510aaa079a011c0030a1a140414c85530aaa03f400480e30bfe012c0008ab7154e12bc562400380063cac094806d000601cc0428bb700462f1c0c780011e6e2aba0c7c1af16e9008e036802300e502160008aaf010a156c2ab8f2b031d01b60e782bd00da01cc0e980cf0a1a14042aa82930c8e3db41078bbd179a2bd42dd420f87ee3d7c5df41d380063cac000821b1589073e039800100063cac553806d1742156c27c850d0a02169c5d182f516360a4c06880c315f2152c1368899055a20420c7c2351e3e0852042c0cf0a1a14041498f1680e7000c79580010ab6155c2a88073010a2abc5ec8bb7174a2f8c257804b005600b40148f3f041e2b44566872a821f29242bc8974810b01cc0018f2b000202142d58ab6810b000c03980851e56043c15e804b0ab2154c2ab85510aaa00ac0148f3f005e2b341b0874f0ea20d2c3a6410f97422ecc0d98f3716d9021679580010bde2aa2039c0031e563cc400085530aa2173c0368aaf17b22e945ab8bdd07ee2f8c7ae84af0e062f5c484861d0d1a169403980771e3e2b72036c0031e5601b45fd8bab057a30042b885b680db173c0018f2b1e622cb411a823703d2043c036818f180e2ebc25782bd010a074c13a85db0fbe2c920c7c5010a160fdc1a482bd06ca0f0c308410f9e562cb42e78f310aa215540878c07175e12bc15e86c91e42074a087cf2b165a173c79883f70c8e09d41a48b7b16523d540c740038006043a011c001019e2aba001c00300462edc5c88001155e066c025802d16e9039647a89a505ce225a042c5510aaa0af421440038006008c000850d0a02021455b8bbd18022fec2b880cf05222f3407282f51135021600180230002143428081cf0b52021455f8b9b019e0a445e882f504ee123210dc001154e3b9c5bd8abe839f00045628587180d000e011821b00062e5c5de8b5d00820bdc03f8bfb16ba3004099804f0aa615542b8807312fa23e42d180e70d16171c0a140038046073c001448d8ada226a0e7c1cf1e3e00042a98ac5153e3b9c55f82f70ae225f20e7c55b0ab2048c3a5855b0ab2048c0e78b6516c20fdc783848d01922b323a5c2f70e96021457481030ada1daa3a5c553180e2bbc1fb81030eb9073e0008ac5153e073c55f47398aee1daa2f7c0010aa215545628aa7153e12bc15e8b68810b0fdc04245bb85ea21b22d5cb5d1e3e16aa2dac3e7086916ae5d58bbd0ab6155c2aa8b428b5300045548587177d169e0008f4c800714342808bbf07ee000a2c3c3f7019e123628685010522191a214c4af1595073e2148a948047008c087cb4b16662cec28685090a02123459e847705322c4413f88d90ae22d12011c10f0396073c77488bf16ea008c5c8804117c62f6402785550aa2079c0a58bd705fa11dc58f8087000e161c346860f06622f720e7c555021e15440f381cf03ab002c02541cf8a02142424680010aa62a945628ab51dce2f8455f410f83aa04a428080010a1215442aa848d021e2abc5ec8b9117ae2f8c23b84af039e247407387a11e7e012a087c5010a1212340ea81290a1a0a642aa82bd021e2e5c5908c011e9209fc43d410f83aa043c09442198e720b943a541d58a1a140414c8ba517162c6c13f8bb50a1214045d4848d0b7615b446c410f857a15442aa810f095e24942b881d4821f1404284848d17f2301c1fb810e82533d2c094418f87ee2e52087c5530aaa0af45bd8911173e11d460440e5972e09dc5e640019e3203945ec800101ca043c4328b911e562e942578be281cb169c5f780e51e56063c000810f0432169c000810f1e5616a42578ba88b5306fc60445a7831e000408780e51e5616ac2f788eb165a16ac2a9855501fa0204000810f007a16a402980730b4e19f42da8875116e12bc7be80bc916f00f454d8bae90eb21d459445a9807a2eac5908bfb00a20ed45e14219977a2e842578bc481cb03940c78b390b52154c2aa80fd0102003c2f785510aaa079c10c4865831e2cda2f7c07b00fa2d4456c45a9800222da0c7c001021e16a45f18f67031e16a62d48f2b0b5617662a9855501fa003c2f745ab80023d4a2d4c001021e154c2a885550b522fe459e80fd001e079c5d484af17dd16a600080e51672043c2a9850d0a0215442aa85ab01fa0a64007808103ce086403d80750b52) (q (ReplayFast.packedGroup 6 0x60a687c15903c12fbe68781a51b351cd616c8bee8e530adc21447238e6a1c8c0b687288e6b059c0b487348b7b104c16e8d9681db16f40764f198832049a761c1071d853c261b7838c9e0f0f0c1f94431886215a2782c107028701dc0a14eeb870e145266dc1070202336a774c5050a8d3b9e09c83b501793b860d28e3a9d8707c402c4ead86160f247564ec186862f922c7c58f0a853ad62318eaf8a1e0e9273dc43f08c539260e68ed69bd318c42f1826098f704f406b4c7998f231ec1a08e7a98f30cec1998c788b1f163c1c64291852215a2648c339067e32426e9cdd31d5a0d147574dd386820d0c75e4dd1866e0cf419d8eb49b6f067c7224db382de36b61308da596da11726cdc19f1bd5325e64e8333192d365e2668568992732646498335194536460cd8c7087cb14d41f28546987f10fc232448b987e3192243c48b0a06121a66bccd71b3604146704cd7820e040466b4d6782da3daa6b2c16f08b918e631c809a986f0b5c61b4d558992118a69cc43908a934c6268856881330be404c4d0f9ba606c470a4ce38336067c6394cdd974a2ad2669c23d02da10e455a852f030d31d663a8e471c7211c47244c7598ea3b042398ec298eb11d423b8ed0987f066c63a4abf85ba2afa61bc40d01e2048260fc1a7188d30261698568980f30d40d38c36980b06b40df8dac980336cc61f81ad1b912ffe0fe823497f710342b44bf99aaa307c0d68d4897e709fc33c4bef89a205e4492826a97c713442354b3b8ac22cea5f0c2d505952f7617c833306552f6620b839e97af36dc0d28db497a30b5c7704bcd87ee03b25e3c5c70c8111462f685e30a961a2422885428c7718ec0854bc586f20c825e1c30b177f10ec22a4ac585622b125dec309094611525ddc30b122d2ede12480a704e12ed61f6891c976700d40354baf98b22eae70e83371c3d2ea621d8457174b1c5c32b4ba389a205e410a4ba187de10125cfc30507452e6e13c8dd0972f05a422e4b958a6610a25c8c3e516592e361f8840497170c345c4c54d16ff173c1c64b7b899215a2404c8090be92dd622b8b6d8b5217ca12dc23d04b52da620783df12112d960f781eb1a1d2d8667581ed1bd12d7621d845696af0d2c2584b518942115a5a5c34b07f12d261a584b6968b0e3c5a1c25b167b178c3184b3b8ce6085259cc5c70c092cde2d48454966705a455a4b2996522c965928d39020a3372597c14d0bf52ca65948d969013173c1c7405d80320124404805c965b14d42024b299a62041c6694b258202040c65c4b21820a338a58fc53507d2101258dc15903292c4601a806682bf057c0b08514865f11dc1974b0d844a04ec79e4af9858e03d257ac1fd02aa077a577caef18ea06a470c4aef837a068c0dd8c6495d315ec2b989e295cb219457285750af2268a572ca910b06269a56eca210af22582432c57b0ae615fc4d2437d86fa219256cc43b08b52b566c78d9108e635ea270c4af09c12b4601f8bc281d304c407485bd01792b3601d8014959714ec28a432d88e20cb20eac1d503292b1612182db04d92afe20c8061024d2aee15b826c956f0fc42a74ab58872115a557c36d078e0e3a556c5a50c992aa621c8f46954f0fc4552c41308692a7e20785689537103c1cf4a958a6e10a2526c377073d271e1f5891c864f13042b4431d863a0034193495d8a8e140c23247178bc6096236cc7170af21b62492c51108d1247620483770741245e315864f08aa13bc1c642c385c60b0a489c17904e1244629e83c2921f143c232846300760bfc18f490986ea0e8247ec24304dd23ee2d385de91d70c5423448bf8a7a0a4a45bc4d7096921d6206886490cf14f41f183bc90cb03c420147df888a00523b2c445088600523aec2d50ad11d4605583a08e9f025c086474d8bb207e23a5c1db09751cae22084648e0708fc16246c980a601341aa469180a60144346468f809e013409f810a8d1b10ec25b468b86de0ff2179c2c705e51a0e004817e8b3f2fcc23d41438286167c02c467d806a0192133c267006e061233dc67d026219ea33ec67d1aca04e46d2467d826e04cc09d8d668cf704d40998d88818300fc1da83311dde030233cc021007e01dc33b80231e5e167233bc10700b119ce28e8519030919c6223844a8cdf104c0934099803e0cdc19684270091009601280988cdb00a4032466b89a60d82332c0590b3e0512330c37d0cbb101c1ff46598986191a329c0f501f202441ff41cf889a073a328c4170ad1192e121826a8133059c04c45c9898a12ea2cfc59f0b9119262db83528c8f110425d46398b5e168231ac4c1097518be11f82be8c4b004c19046238a2e15a20abc15702fd08462a585ec841b08442b2820c8c3f0aec175461d86be019a180c30105fe145214bc5f90bd90a3e1478507052d05c605681708c3701443b2434d80a60d3230cc04d10cd008e095802280bb013402e4049807a0122074c04f01d1074602881d081db013c076432d80860cb202cc04d00b10cae021832a865f010c19740c1807e030205ec03f017902fe01f80be8c231a0c33b460b8d0618d22ffc6830ca117f6347861e800f19f400345af8cfa16ba2fbc68b169117be345866a8bcf1a2c30d45e38c1617da2ecc60b0bcd175630585d48b8b182c2e245cf8c9618ba2e6c64b0c49170e32585c28b8f19c433245bb8ce2) (ReplayFast.packedGroup 6 0x152a7c5c3f105ed3e2600581929f0f05a4701480986da20227c2c23d0a5e152a7c1c43d09b611e23efc46b08ca0c643ef4f81847a09627bfcb6d04c13bd62888ef49ef30fa47bc4f7d9012096a7bdc2b515293de629a85469ee30d9c7b787390ebd3dbe2bc85850f313db62bb888e9ed315dc49a4d098a8234227b3c2b508513ce679c88349ecb128c5e14f61847a0a7412c4f5f847a0a740b782589ebb0c244db4f5b8a821bb25d2c2a1174a336a398c5790e613d6620386229eab15046784d05831a34127a9c43d09b612c27a7c82b0af221827a6c05706ad3d2e2f1825e9e930c7c234429785020a5c12d4f47812e3b0e7618aa78afe2a9a780c6550cae178c2e78f0104bd3cee01980649e73136c4164f0189e60e42761c7af0af21da26f4c9510af228026f1c16d1569374e1868ef88a7314e42414dd18b0a15dc370475d8aaa1d72694cd210af215cc4bd4d2192fa15fc52d46438c860b12684c36717ad1bb668485790dd934264b1857f144129a668485830afe16145344d099a1215f42bd89849a13268c2c0898699e33d3c2bc8f6497af2f5c66cc57d0afe15cc4c44bd797ae15e4602c58514d92f5e4d38577130d2d965b28bcd8afe1ada5b2c86b0af220ca5b0c00d03092d461bf8014967f173c32a416182c205542324b3b887e14cc24149ad879e0f644d64b1187021452586c36f0d162b16780838c945f108c5174aa78ae61daa509c4f70ad1257e28b8ae492af255c2bc858514c1255e4c987038aee25fa343c7030d0e3daa47dc8fb12c615d44af48fb8af2160c50f48b7916e15e42c28a12916f255c2bb896288f30ca423c44b9887a136c25c46638c22198c25b46f3916e160c2c286f2916f22dc2bb8575130922de4d2858113111d364b9872b8aee259a38ec3670e371ba442d857910511c661858efa8e2b1c542bc8f6e8e2b3da44ce47078e0e1c462bc8f708e0f1c1c4c14405878a1012386c29d04b51c1e2bb89a08e0b05ec23446fb8df61bf62ba858310691bee434857910611bde48c857911d91bd62ba858313111bce535857913091bc61e983d513ad1bbe6f48392821304fc08446ed8ae62582375c57313251ba62c2857710691b9e2c085770b0a2692372c3d307aa0f1c4e046e38a3215a2364c3d307aa20f235bc5731069123e2478cdc8ccb01dc332407f80fe3b0a35ac55d16751aae6028bd68d4f2d945b046a580822c32350c07b0289030609c80c08cef37446e94135826a2f32333c147154d03a604380e88c37008433b42218442186a198c0430661186600c861881e310340784627891e2ad21bec40d06f91786264872a804700fc01145a7809e014c59f456f848a3ce225ac0a915890d562b784c106aa130c38986a10b4e01340298051098e12d4355456f86aa1a840278053009a01442f086671a52342466c86a70c4e1aac35286050d521b2c1638d210ade1c7a313c04d00a6169c26886268d4f199c0268053099a132435086a7030233c2353c4c9099a1a9a333c6a106aa178433385a7069e158c0278053162201a403380310d6a1aac35286050c821aa436580f10e0e0ff4345836b074a1bf235ac5a709920d3c033803300a6014435a86a71bc510be21781448d6b0d3c033800b03c103c607884008d4f05b40b386a68ccf199c2d345e18b4e014c02680510bc11aa602780510e05178638c85e109921c440b781f90bca17341ab83090dc91a960268051023e059c0fc466780a6013426884cd0c4f1c4c34886670b9a0d5c18486e68bc31c6426686a886ab1a842f083550aea1c722f0c4c3098e1a8435286270bb215d42f046a58d421b242d346698aea160c37045e1809a0144356871509cf05bc0fc44b582de17840fc43558b4e0d540298051096a1a4445b86ad09a21c5225ac5a706aa198c2ff85750d5a134438a843b0d650d56029804d00a2139c25a83550ccd139e02680510cd2139c0fb466980a601342f0c5e506ab17341aa45a780a601442d384c309a2132426786f10de61a942f088b70ded178602680510cd2176435a45a78bc2013402886ef09a6132c26286a70e261c442d386b5845e07da2d3c05300a2177c2d388b70e29178602680510bc21ad435b84cb098a1c64355869102de1d3433446b78d6a013402886f30d4a13040b786f103f223ec34846b5899a134c37945e18bc21adc26384d30d6a1bc22f0c5e1009a01440b781f90bbe169c34886e3098a1b9235bc6a5098a1aa435ac6910876198c2ff86b382da2d422f0c5e10d66131c26286a48d67178424f86b509a61acc37846b58d521ace348843b0cc617fc0b684568bc3127c0278053009a01440b781f90bc2177c2f885ff1dfe169c22b845d0d2213bc278830b07fa097c2bd8581012a1acc262871b0df61c144e3870c8d671bac37486ed138e1bd2350c6a11e761ae2350c4c10d6e132435a86910cce1734029804d09961acc1ab84cd0d42014433485d91e8e114c0fc4f47899a1a8426486b509821adc34886630bfe10ec0b484569e7715d435d4f3985a60b22599c49516653cce24a81691e63071455a8f2d8c9e1742795c00f00120612793c153032d3c9622084c308c93c8e28982949b3b00dc05c4cdb861a2b62590ccdb16423672790c40f0741366e29685230a522a2241dc53b087e120a3b8c83b1362025c3b844a9895612a44eb4d9782aa)))) (q (q (ReplayFast.packedGroup 6 0x238417089289bd30ca474445218a4228f25dec1a7037e31625d2c81105ce206a40bc837102d2e2e220874b898e1d2a56ece6318fe06947114851898e0b742a88ac4902f214440b82a310652b162098568906f0ab441b4a1d92820f444b9488d82ae0d9c4464947925e0f444aa488d958a2b923ebc7d70af2209e2ba87e08faf20342c187e48e2b369412c448588762ef20afc15702be051c552815688a315e4471415f82ae0fb40af43878d02150a0afc15f0a8233c41c3824b048a13fc11d815f087628742bf88651c021c5424287d706de11443e0888702de38223ebc7d7111a251c0b78ba4890b209c408882106de14945c5438782be1504678815f0afe12140af8a1d01e2055c16b83670a8215cc694838712a528767ad815e88a310ec22845ff847a3d4a242c86502bd0df629d848482bf057c2ff8a1d09fe380412582450e2a2b745b2837d1a523c440b78ef5100f0c346f4437d900e27f452988db133e0c341be4a1d82be17fc572493d87e2151a2ffc15707e217fa38ac51310e917fe283854687cb15e43f4437d9ebe2cf4784435393c615e449e415f82be0f9467883530e2a057c1f2837d05ae3f3469483870af225421a9c15f0e2a0f941be8a1d13d2282c1a589b506120d4c31085ff094e2efa38ac15f07ca1c527edc9e51eeb15e449f4ef59eea3c221f2c3e502ad057e0af8ac51de93f3652d838714013bd616b86ed01e234a467883871bd12b16333815682bf057c38ac15706ce2b920afc55505ae055c2098fc50e2a3f6c2aa82d702ae104c7e28fdd06de057c2998fe1158a15e449e8fcd132d2b164f18fcd150d057e7ee836f07ea055c2aa82d708263f1428b815f01c63f8477a857912de24f4211830b158a0fea77ac9e306163bd27f0c5830aea2504185849f16fd3f762aa82d702ae104c7e288fa9fb7155416b815708263f14078897992f215e42c18a5892f325f42ba89788c4f061c31342118a6208447af4fcd8616124c5bf4fb386de0dc45034bc7978e3b6a56ccad904b1114629284509f1b0c147d94f0b9f1a19320abc15717ad38261868cdb167e3c22703cfcd0c99114611e82a10a962e24228867f04b2114c2a14e0189962f42484c52b0a6228ca3fccb3d07211536298823d0a9905760b78fd882af055c4ab815712123f7478587f906fa1c1c087871b02da380420b815c9c033f4c38388b7063a0c341a581811c011fe67858fdd1212055c07887071fa6043c38d834b0302381c2bc87f91c122742703c967131205b42118e0695b32db456c4e09894e38227bacb3f15b124260ab85770b0a3dd420b8fdb01e225f44a987070fca0d2c785883502de3f840aec15d053624227f0c5770b0a1f9441a816f12fa1d3420e81811c0d3f6e7ba841705ae15547ed4f758b0a15dc7ee88b701e23dd22c9c5930c993f7e1a58e009fbb0b5c2aa84191fb73f1437948bd917a0b945244211847a08427ecc16d0f793f5e20c8fc49f630c2c4f54f678a663d9a7bfc537056610a2484c3e11f62242418280951efd3f5605583ef07413ede20f8fb69f8b132c3114fbb82de35940fc85d90cad3ebe7b08b6d16b93d4e0b78ba89deb129c5bf4b0d831a11ea41ccbc709611b261c88b3f177d1a362498ab48c8305bc7c0438786960c347848b0d0c5a038c2e3868d1de1057e2aa81e11de2003c009838702bd17c61868b7e82af2f5c7e28faf1f760b5c2aa87070de622dc7da840d021e0dbc7bd8fd306963c2c38d815701c63b6c31f86410be2171c3648b0d078a3bd2364c6f3060a20e473d8f5282af3c2c37984c905ae1b240ab4ef585ee3d4c77a88ce9fa725242bc89f0968b08f41b78b449f8b3eec45b8faf01e216142bb8f758e0e3dd44a98fc512813f46231803b02fd3f3e296836d17113b561948ebc8c17182c76a437f86fe14527e6ceff159505f6059817d04e13e6611e81671f313bd611e87f91f31055e77a815708c93bee1838efa8c9319243204fcb887e119a7e4c4c9187d3f1e264846a82af00ec0ab4fc586de0d2c1e98307071a3efe1a985b70c593e6e1a58b0c95970dbc76d4a118016004c18f49af8a3210fc565483993e20c1c4e84837854e0abc40846c98a2211140f043d987b220f442c83d3108d0f6641c86c907b220da41cc83907ae21124d6c2ad10a30a7c7df46e5935e1b944d688509407094c16449af935e3e6c7e249af940628441e889ae9f8b273c1e48a3090a3281c1e689b49097212c42a841d10a1212e210841f10953f0e15788349f830b2c129c25104a600527dfc2a911313ef62c1888e9e37026c78d814496f714645bd4fbb8a320b5c2aa84170ad213247d783689f730d2c1a94fb7884225927dac4c90c450e5628283950a8d3bd62318ef508d53ece1b5839e9f630dd41f0839e9f5f14642678bd08c17182c31f4fad899a1d727d5cb6d15693d4e2bc8f5313013ea6211841f146107860f08ef09f4f14441644edf9dbe150a7d2c09502191fe60b387f89cf7132473d4fa392a6015c3f24f7f9efe2b627d0c3ed17ad3cb679681c29f3f145c2aa824b0a6e14525bfcbbf16fe19527cec36d14513e6e2bf83cb12cd3dd67ba8a489f330a7c12c4bd18aaa2f427cbc9e50aee273a7caca7f0af226427c9c03b0645245e18689169f2315fc4a94b43820a0d5a346c1cb0d190e4e5a183929f1f15e449b4f8d86da) (q (ReplayFast.packedGroup 6 0xc8a213c42706551f9e21c8187830e11523cec35f06391dce1af867c8de3145c28d851d136a20f404b87728a7315fc4a343b989ee13f41dc43d98a3a145c28d83d90a321f9c0b78a170de2297a1eac3d5071626c21eac3d50a72146428b879d146e129c4e0479d8a320f5c25289bc8a73145c28d9017140d0f561ea8495094a129c27d85170a72276a1eac9b1012a14642b085170a3614741ea83d707a60d14255885f14be29ec04b879d028e19bc78f8367063a2ac21eac5190a2e275c1e289b1012a157c28c85610a3614741ea89cb0ee2051c0938f1f01b126c628c85170a36406450b84ad1361406628b851b094a129c4da50178a32146c2528a048307076c0ee8182961b14bc58648579c4e360c13f8e788fef215c3fb46518a360b74328501582da0a7c11e8ba88c4b002c3124ffd806201aa78dc24704d53b2e2688179187d386626884649853105418a839e849f093c00a4281831a0904140448b9852122c6294c29985206940cf8dee985337640d88e18808700f40214827904e1f92021c03f008630a275dc01300160b5c5014e418a36154c20485689c7f020c0958f1a8427158c2b3821280cf00a40334201840208e2433c37510cd164e1b7843b061a11541a585929c6b00e41cf46339df20db43194d9985ce090415f4b4b86e22d2a69fc417074934f673a84751c3523c64cd88f105ce224a69dc52f031a3ff266fc3eb0a8d335666a8e3f1d7211dc7654cd599aa38d42388e4099ab11d42398eba82033354082810119bd335666a81071b3134d669a8cbc9a6f330469b81031a7d34ce69981031a7534d669e81031a691f0e0b3816910bd1ec63d8881502ce1f0a3d8c16d02d21ec24f0c9e1094e29ea809c1a51a05404600e8048a01f06640ca828b02b502f604380bc9ac3358c1da8d60a01b0fd407b4225844a17da805c01900910b0612082c084ab004c0088255060135ae6b882771ad54026268846290533c7c1b0836886e70a8c14f882882b305640c940078bd6001c1b9817ca00f025c12d43e187c2151a136c249002a027c136500585a609c2668c553081a188a665c47708e63a2a606c139075e05f2195c2fd06552abe216812f0d4112066688c0d035a332a1d9c48107660a0a3a5c25b167a2aba247c16d091d0ece1d9854a888f111c3a54751882e1d42801ce1f20030ed47124fff955a11f27fec24105c20a027d3c74b03b63e9a03fc02100fd19ae030866a9f870b6c7e14fd5882e3f52475c4cf11d5186e03b861a94531344514461d85a61872526c40914993fee29b82b517193fe6095817c9fef18b42d48b969feb193c22e4ff385b215a27f8c039063d3f861f68f20992719dc649424f849a093a152c2890a290a86152889b054220d27eec5050a0e024a435c8e3134e0a744354fa988860c4c23142ab88d61194221831e854b0a9415588189ca324e426d893a9343266c21e89a0948f14442818292828704b40a1429186de0e42091c37706f603f2039c291082e394416e8073099214640918bd6945311140b9846482c305840f346e385ba132420c86e292573ea45148a468b6b24ac4d342919ca20b7403984c90a323f741488123828e048a148c0731ca20b747ee8fe11fe216d4264851907e61b9479b82908b6b3f745eb81470b693fc6264821508ca058422087368a1b11142864d9b802a03bc7e0453d867a18621bfc53d06fd14866cd85209b6f382c6db8ca29fdf051c7f6c3ed08693fae79b80dc9fbf15cc15641f5839a07d24a3c94707960f5c4984fcd86ca2f5a728c4c91bcb08d42754ac58aaa0b5c56246898bc61a242a14d1382d63daa685c31306f20e92286c4c90a1933ce6798e511a2607bc6f64cf399e607ac0f88d0a99e733cc0f68de48f7f0b9417187be9bbf0b8440c4123824615a2419c03b08c51a0e26484ea8c3b091413645d7801e1a0a091c5d70245143600580131e9105f604180bc80e701cc0558bd700e6105c30e811987da0e9a039cfe1099214640398bd702320b6c562850d02fa3faa08cc07317ae046478f81471fd600c41e280d882332f5c039861d1cf6132428c8fed08d210dc284844508822b140f281191fde377c1b385730af225444bd893f106623dc4cc8961060e08fc293836f1711377e1b38fcd101e21ac51089e514021fbc0b383071bbd3f366788d2916ca15fc3f289531f9a059c7ef4fef8a1e104c2014fed97ae01cc0198feb86ce019a3f7c7ef101d24ae49582e111c53fa61e283c10dc93e767d98f9d14153f8626485190aaa0b5c7f04fa18a76093428a4f539ea63e82437c2e310dd2c4624d89dc8fef059c0e147ef951e0734495461d80e61872127c53d1621028e05180148493091c1248014849b0934127461d806a18723f3c7e70fee0f4c3f7424f849e00527f3ce69191a06947174c2f985e0ed464e4fa191ee0b9c44c4a29884228a2039c2dd099214640398fe09e733e841d04f11976e09c41238014905f3ce44174a23871a3c241b68a22855b3c4415682a9134d3f966418e65034a389a7f1c0fd02493f862b48fdd88262f5a7e6c94112a60c1c4b14fc3815209ca7afc91107e521ce17182e510e5222647382e711113d4e17282e311012bbe57781c1037a06ac62b4e118826188a046c08d011e14525decbbd1c2206b46364f119f8621aa335c4190cd5382620683fe9253) (ReplayFast.packedGroup 6 0x36428d806d09c6045413a81e9029e04dc03d8110826f2d54589813716550446002811103722f7a088c005029e007c022851d0a2e040c07480d90a3601b42718115057209d40f4811116462d0409bc1b50a910446002814f003e011428e80e901b2146c03684e3022a00740f48111161e08842ed8597108d0446096801f008a147428b810301d2036428d806d09c6045407f82b904ea001408886a10b9606e42f58b98822304b4002851d0a2e040c15c8275003a10ac1e78859017d03a61b281030a3a145c06980c50572007c0ff8005026e2c2457f8af1079e052407f811115e603a415e8b05050e067c57e41b58b663d0c11041378206147428b80d3057209d400f81ff000a114c5d68b23029e020c09b8f350b663d0c0a481ff175a13fc0f48111059e2d0411082ef17b5040e081800503722f4a081c1b50009017609580be803f2f942668561000a058c10a806d0a3614740f4801f05f60ee405c8039069a01d402e8619201616542128af909c2040c39144e183722d1a212c075007a10941a881b917f910960268bd517da2d6409682290bed0ee607f8619069b06e457542fb8a2e146c0638a5f01fe051c30c8ae707721b9200fc005003e052e0dc8b0a803f2f942b080050abe145c28e81e9036a007c15c82750296049c17c8b6315d619e4593414b89f613dc2b084cd01a6120c62a8b93164e300c5fa83b10135007e56d8bd30c3203fc17c4005829615c40fe84cd0d6a2f940a58571000a13ec57584f709063c545c9400583d201d402e814b000a2b7c00f8aeb15da2b8c17d80490b2a18341968ae0800b15c40fe806d03d213942d18351174e2fb425782230032013401e80490b2a2b5c2f385ef0bee07442708be9000a10941a645a38a3614745fe861901fe367417c8b068ae3052c0f48acf00ea2f9402e8b9d16ee0d445be44e3806202e217cc5190a36147437884a50ee1052e17c820903fe2dac0f48b9d17ca2e1c111814a85f308240ff8b6b03d201c45f2879d02972ddc5c38b8509f613dc2728b7909060be4196847116ce183c30a81951e86168c0a5860109c62e0c15d857105de2dca3cec5190a361e725f3c03901712e4e28c85171726276c25289d296cf2e140d68b66973b146428d831d17ca13340f4834f06be1ad40fe805d159d2e665938549168d297e1b2814890b33bb42cc884797ca0122391c1b916c501b603684f70a2e146c27e83651e0d01b6391806d0a3a14647958b810372300a09bc137033e2f6c1438b98908b145c28e82b9102e2f3a391c4f709fa0f141dec3bd0a2e146c1b286e488a7026c1e7c5170a3614742298723078e0f3c423472388a6145c28e88591089114e28c851708a621141e5816d14bd114e28c85170a360f1c1e7872280db01b42294b93972611cc23a8bf697272e742388b9288a72f94560851d0a323cac55080090022145c28d83231562114c49b857f13ad2aae28b851d0572205c5554859879621625f2cc33186a13ec27b84ff0ac213342418bf117d62f9419c833d17ce2ac406a8f1f18aa0a525f8cc33186a146428d831d1e260d9c28b851b09fa3d7c5f88c468d6b14642b0851b042a1ad47c94c5596363c5410a4bf189ee145c28d84fd077e1b945f8833d1571311e5608bf50676300a621c5170a3613f47af4c358a2e147415c8817183a2f2c5e4833d1e262aaa619cc33066e0d0c5fa4c3389f613dc27f8561099a30cc5608c1d1e6e3c7c241821517ea2c6c1998c0301aa0a52619c5170a3a0cd461982b9102e2f2a619c33f066a13ec27b84ff0ac213345598bf101aa3cdc78f8483052a2c6c10a4c1d8a2e147415c881717a51ad6009800d0d69138611184e0982b30546fb8e27033e320a60acc15035a06846244c159b9e06e462c4c07980e37640e08c42980f06d40db8c64977b2ef46038c15034e3042603c1ad037e33da5decd152026306a577caef177a3f92355c6ab180e3102609c1a1035a31525fccbf91b5206b46194bf98372068461a487785c60b9443b490d97f2243461281a51aa5243662381a7183921be172886e920f22cc48382e112c5122e48688bb05c225ca09ac135091606cc0dc81a118ad04d62458c130269352641f8579103d34de2bc898a9a6b16144a04cd799ae25042c289d099af15e47b44c6985362ada5abc43d16ad23f615888fc96430db41e5838e90732c8469b43f9869620e41fc4c47835a06fc6a44c4589a63b8a60fc5070a22120a1acc05706b1304e0d681bf0372373253dccd71a6928de51b8a7b181e07ac60a4a7b83da07bc6234331995e114c65d4135983e310a075c33101d604d251bcc13188a07c463447df899e1f7a507c4cf08c5281e266862291d7105418a8eaf11d5281616a8a0503ae280a502c01501e63f02382c4d106361c124e5c06504292706222817311d5060e17a861d006e060a4d8ceb11d8a0cfc75f485f9e3e035a421c30d177d026e04d851717ad026e04d85170a361bb2391c16d142d026e391809b028e145c7a347238a3a145c5b2409b878a025404d80d88bbb13c412c43d58bba17ea1c5c5910cbd026e1ea809b07163c4c5f545ad820e1c8a04dc09b0b5a0f141dc45ad8a32146c28e8a0502da210a04dc85f1e6e2c5c0418ff90b6616b478f8acf0042041c04d485f9e6e2d32422c5190a361474507816d108920f601d81850026))) (q (ReplayFast.packedGroup 6 0x3f521f0c53507c11c562538531065210e40c6847c850314bc140461f8c3e3be2378c2dd140d1b2630f87188d6b0fb43a843bb87da0eea350c4d30eb919c621c8b0c87770dd41dd466f87ce0f02324c51b153d187e59b862c8c2b0c1473d460f893a063471d460d9e260362305c60b150a136c545460b89ae136454042a1854221aa300ca891522135454745ef856209b40568f0c8bcf10f426d847a8bbb258c04b876a8baf059c0b4885c8b730b5c66845b5882a0e7a036c0511ead015602a806d199916ce2eb8d9c8b473eac1304595899211921f2c3e50fa112c61a58bc70961162e07382c0898b13145e840c1898603022b8c5d103891526120867488af05bc3278f0f0bba115a27fc2b5163d0e067bc82b8833b0e040ce44fd9b9e37c413f8d7089eb10e429684f489f708fc38a44f789223372271c2db1c21015602a806d1ada07c46c044e1801e004c50887df0645137604b86ee89070b84173894088a70c34364408f811e2d421c5c28107162c3215fc4b316720afa219c76502f205da212c08b01ed0f3e0188064876f0f3c1db83ef07c6290a1dbc3cf082a0edc1f78a00876f0f3c1db83ef13c90ede21283cf0812103c22983c508660fbc52d8a89069610741b8860b076d114e21283cf07321024207843307de296c20e822314d20c2473d8a7e88670fbc5364425879e0fbc54743f9894a27621e7c541081e2f5a100c1790ac6159c100892504e10ef6439888a877324ac5364381982a06ac603419d982a301c0d4819d18a50d360b682f904c1076e26381db05aa0852198c4cb1db90cbe1978e4b1c1e067c653432f9826319c0dc8dda865b375c0d68c50864f130433842fd8aa20c9a17dc243056202b413742f996da116215ec243056222fc17a82ee851711942b2864a850f05b45d4428585b2244a05fc0bf1a2a33d40f58d0c84a728942108a44844f14646984223869619245a5420186260c6c1ce8f10825307cc0948258836b14747f9417789a211a2075c3cb1ba502de0bb80b704e102fe05f8e5303de37ba05fc1f103da379a04cc2452009024e6628093197a11c4663409381d6302c0498ac9158e06b40dc81c1196232bc65b8f1702a60a2c14280bf044232ec04c8cbc82b7056c0ca40eb998e33140758471197903ae6628cbd1e2632ec19a80eb19823cdc1988cc3075a0f044df8fcb137903ae79b8caf01aa0af465b40c1888211a205fccbd00f632b465480bf0762330406982f8817f32a403780c10c263bb405f8275036903066638cbd01820bf465f40c1867a0cb2049ccc3012632c400780eb018211b40ca40eb8126089c6584093995203ac13f8093197103ae65e8cc708ee0302049c0eb195a32f40498cab19520804040800904ea0bcc6598051044601ec0258c0a844704e41da8ad081d70a1c1118c0a8127331c65e8093196211dc654808104a6030413f8cb9198632fc30f80ea84a732f40498cb108ee09d4060ccbd1952020466180c1197d024e007819501c63f7460f84830a1e024a113c00f05f5088e0d68cc48403331c1298227001e088c10e8cb3196a065433884c10401094e113800f032632f465f80110012089c663822319663ca4129822919720b1c0498381070a32a413a8cab0102330c1fb83b50182137451342d197c2343c16842279962089c66342fb84ea064a17cc1c1196d0af60db8cc4850f033c6628cb7036e3cdc657422186022b32104c2d70cdd07567c4804a836b06b40dc8cb11e2e32ba0a7c8f112420b8446c414b91aa264c170891a826f04dc44882e711dd04de17282e310f1045647882e505c621ea088c1110f821f2c17387e482231efc3e482e10f9d040e7a985b481d3223c17388ec80db01b40f781eb199d01b666481ed1add008e0838618803f0dc41fc40058046001400f81031571007e0118005003e2a7455584331885008e00f85170a3a008c15c881716a601b4068884480db147428b8023102e0ae458e8233160201b404d40238466007c01180cf01aa2bdc5af8b1301360ec45ad406d87622f2a011c4fb09ee13fc14a848303a9007e002801f04ea2aac119801f04ea147428b8817057204f42af85611602008c0938be505f23072011c01f04ea0014011401f97ca007c00284fb09ee13f4241819500160f0c0258ac115862a645598abd08e20ed44df401f800a07a400f8aa300da032457e8b190cf23c7c569406d89ee13fc28b851d171e0a5440b401f83d2007c074806d0222035409b86790196045209bc4f709fe145c28e8295102e2c7208ac4f709fe145c28e80d5052a205c580411189ee13fc28b851d01aa0a5440b8ada80db03a400f81e9020613dc27f884500da032414a410389ee13f41de40e9803e001427b84ff03d22aac54c8ab315260a540958679152e033455c83b1017e16e43048be5065e2b0a036cae7164619e458440239e3e2aaa00fc209000a007c78f81a11581007e78f8aa0803b020c2c5400581d201ec081851d0a2e0ae400e828704ea007c002806d17ca40442ca8f2f033e146c28e8b190046152457e8b31022a138a074c1030a3a145c15c801d050e03a4002819f169d007607480050e46007400281b9164d00760028103022203340a5807b000a147428b8103057209d400e88590045044600f81ff000a04440dc8bb08223007c022851d0a2e040c07480050572) (q (ReplayFast.packedGroup 6 0x256480a8822926f25644b489371df6252a242c943090a24ba2ffc5730a822d9437585ff0fc92da641287d50bfe25a23efc23d0fbd2d9e0b68f8096c70964276854296b7092413545e7831a179c3b54ac7905a10f405ac18d065211f2052c0b5014a1d92507c18d1059276e2a98407158d206e0b681690f651f4e47381cd0fa51f7e120881a8ab315cc4a9443392b21f4c320882282ef0cdc64140b785b22edc21981770a2202da262c4190989037e06f89da889302243ef419188920642044c443141d00a679f80091e3a156c2ac85550aa600a40158fe2800f0224003438b8a5e0e2a270c00b09c1191e263864696b315cc58c4b559d3e323419b8e9896a30c0401c83248a2b3f2457243978a2a0c041cb8ff0941328244e183cb136d28261e883d714112c864b48b2112b12af60588b6889af133c55e414f89ae29d208ac115029d28be21e834b0cc5094e129841f145d2bde1b78af6920722b44a982e11205028e0518270969f0abc153889a9697039c7cd4b478afe2d062b9889a8cc709043314b3d8afe253259cc09707252cde0588098923b100c48e43a58672321a032c77300ca0e9406685b4966317b42fc8efc895b12b447f414b847a052a595c35b08352c9e2bb889c964715e44c7422785ba089a507c311141d2c2e1898b0a963b0c5450740e19e260382585c43f06362c2a58dc3f301b90a2e158828a963315fc7d18aa693a73b640508fe087f3274c41d83f896270d2c7634b1188d61194587c31b0ec92af67d48315157a118c22280a093a715cc2568b108dd715fc37543318aaa0cc2422c5731335126e252849b14e9037e25284ad13a5036e06d823301bd100e1bb8409108a022c20143f98ae60fe2585c51b1db23e82583c5411fbd0de62b284ea861f105418b83a1073e0c3c0504317882a0de476c80a1062e0e9a1fcc4ad07f12c1671a83a095ff158c275414b86da025c0a5838e95fb0b547d343df91fe3f6a1bac3df06e926ee0c2841f084626ea47fc5730afe2502437c0b11769134e20884d2890721bc442886f09062392437c8ff05c221bc4514af98482190e0e6864295db2bb449c4663839a198a4e9c49b13a5190e1a5837101ce190c1fe463b8c760ff257bc0e71db52bce05888fc8c4f0db4313488d96da216a198c51d0661134e26981b4898b1a84262888c95e30db429684391711245e49680eb1261189e21c852d0c4d194e6b08d2e8803194c2004387922e0e1a576c585139926e607389b893af3e5c2bf857d126926d67fd888489532ccc0b4822d0952195a27ec2410a4a18421bec9b5100e275a059c30d125d028e05980a2832306441be427b89fa09ec6b58d7295d7391c13f8d9495c7131c25d46c9861610e436441fb80ae07ea570c49519a52b7e24a8d3885fb101c17e4ad799be0fac2828f2095a72fe46d58c41033e36d2568c6ab020e2ef2328c4d10ca12b361da8d7c95333aac71884751d4101be54c8d88809301bc0244ac99bea11dc6fc4ac7899a06d213bc27904ee35fa305c60b1c5d2b0e0d88c6094e72a646c3433185a60cc24edcac314e6129c4ed4ac3893a12544eb4abd899e0c5420a8eb494db10e42538a6c88cf151c281846693c3105c1d349d581a23c4c1d3485389920fbc4ae484d847e3c3c7b5867502c610dc2ca47918f221e1c21187989097212c4268852895317640fa415782ae129425484ad13a9055e4f084a1095103f66ca8dc91a5619e46b140bb8176055c07e4ab9901a08b44d24aab85aa0b22405c5a508f9148e11682311015147e291851e954715ec4c74a9f881e0e9a54eced907490dfe17388f4849f0dfc1274a9995320ed41d78e9a95333a741d88ea4952f14ec149c24305620a4a1c2c9730aea25ba1c1c5530a2a0e141c1801491a72a5c46982af11212a5e15382a313212a4e2bc8a40951f268c2ba89a69517372c6e384771b6913d60b68f4b09e929b62d485ab0b7611641a3819f08f929a615a8537174127ce1948a7a938b30bc65249a9898e11340ec84ba90d726a44f3830b13e51d5644e88c7065222d210cc21910d61d5242dc43902da2712426c85b0846213252fc41f083a270a13dc27b1735296e75b8e57095e3aca522cdf30342387209cc12f027235a2305c27b1b150a960b48fd8849b093415246018c161802513c07b00ea3382512c3ad075e3612508c16d137e12547d544b186e2039c25849c5892a11624dfc2a91acd26f607382c093730b04492cb2f0f9124867bc866f17ad246e2bb88f88d131a247bb48ff90de23fa414cf131051244e2c187ac801b004400680b891db23b441a48f1932615d44c748ed8aea20c245fc3d71281086610c886b90d61dac173873a86eb0dd454d487b9bbe2072162c14d058921e67a98a9085830b84160486b85c60b843a4485d8aee254a42cc5790b0a2462423c23f050d08361068b1b0269097e2c2898a82972cf412f4137826e052a422c0f50805147e292851f11751f3e4958a5a8143028405780148f97052406b45e78a4e179a3e4c2a31a75112e260844a816f0b6405b47c180ea402a3dfc3ad17b9084e2a082128237046c1e74771881e046216bc2d71b351d462648f488a43104c7f7415d84ae0572109c51f0a4106164dc89c9084227120aac181030a055410940bd826202f230fc5051e45124621c84910796187a391c3ef1dd2) (ReplayFast.packedGroup 6 0xafe05481030fc626644cf8899134e0afc47b40e98c2a21dc074487f917a25d2171c2e305ca21fa475cef311b9239e2b185650742144c13848dd85e20b2219cce9506723a5a452cb55114a321419e8e94914b0d0c19a8c868c431884241489f8af22602364c5750b062502310c137022a18843b686c90779121675383351d350c6618c84849113159c2b2836090e7086424183bd13e60452330cc390cc236e2438ce551bf607bc68e486f8aee27ea42fceab1d420cf464747e788e611c471543038a0a140c18146159232262417088ce89170db43f343bd89160ef4173887311d1094e1298614904726642bc8a888eaf15cc7ba46b58d6a1d5c50b47df8dd63e523e9c0a91f291f3e76185790fc6015c4a8477f8b06264a3b6c90711120b8c17288708eaf0c1c18589f48d6b0c2418589e88d13160c2bc89e28cff27b445282e5128919de2ba88968cc30cdc6dd427f84fe2372310c115092604da15fc241039a136c15f414f89aa053a129c25314a2107451e461584a629921dcc92b07721f3c20e8a4289fb324c33b8c9109f917fe568890c8bcf06b40c98e42864300ec190450b8a16228a2e8c5d108e611d474645d19c3e11c4714458f8b1e338c62781a51bd9163e70b8ac31ba9068e56e858f034606a4639458f98c206ec70b457b9cc2397c19b8c6c895f0d6c18e4425895e296c19b84248a9707f4779450b8aea227a0c2c9bb030a297c4e844af993e31ac2578ca689fb19dc64b44539da2396c2578ec8884b3b1475c84af1cb10f4618a836887970d2c7df42c5858a39fa1ddc5a50c510dd67468e2908ea3a4a162cc7f066e3a1a0e4c5d10391061e2a98186854323ac18a8415099e0d840198a9d1382018a142c16303f102a60548b46840313bc1c840a99eaa2194684857f015233641008661157a149425685410ae61bb4694895306de2d3c4a083d7060e163a100c8650afe02a466c82c50cc20a1429284ad0a820eec10085730dda0a8441a8d2916323b0c4a9823d200e0dbc1a585f30bda16dc2a583570c2a2682100c0a919b20a1416286610a820dd45d985731a522c644a982a1069608021ddc5410ae60a842ff42c599b20b1405442858afe0a1218bc43d09b62c32142c54115ca02a466c83e70a8212b41428317077605e433085731f9214344cd81970dda254c69488ff031a0d2c1eb8e3c8777150457284ad0152336414283170ae614942a080730cc220dc3768835154e1774694823d200e0dbc2f685f50a96173c4d0861507210c5e2a0831715ca0b144ed85730a821bb44c98aa712a634a4421830d06de0d2c326865508a63bfc2e68b4315950e9e1eb8386862f15cc41a901513250b161f38147154902ce18480b2850b33641dd80a884fb0bb40014201857234620c3c4d10a322fea054c57f015104863bf878306521db205bc0ab05aa048405040a98152219205ac9c1062e30a2054c573169e15cc0548cd9030e251c29284ad0a8625cc340862b0a4a12b42a086ed1df20c1473d88ff06ce1a043158efb0d0a16ec162894d09e202d2054c201030e132466c80a90a4a0fb4437840f016202dc7908d0b074e0dac285837b060a0c5432482d31dca03847e4827d0faa25ac4b28945145e23a213ec28507a209f2142c75712722394212843d09fa188213ec29b0a4a12b42a186810d0a17f42dd83cb084a09f43ee8b3d050a25da13ec43d065219d46c6827d08f910963e88933125a0a161a58f4c8403150440b8187015214942568541050a12b466c85730a820ae44b983ed04023a3a142c9470a861a043428f0f0c5616ec212828512a910963768ef9060a39ec1e59007158e207a128c2511eb508061e888fe81c3103c1f683a70402275407043cb8bce1d8a142c4251049061e0c382498ae62d3a0c3c6eb030e15cc29284ad1eb60924340854304a30f2c4b942498c9e3d9447f4187830e336415386eb07da02c4292840f074e15cc18284ad177e16a43428a1d0a85061e2a08817030e02a4128882b0ec2256412480970bea173c5904251895a15045b2823d050d09264158761200e25620c3c541102e061a100c3ed01b9061e66c83ed0a4a12b42a088ff030e2da41e885430d023c3c1008095050a094437542018a8208020c3c57b081e0fb429282490cfe025479083a706d60c140c3467f8492103c28d85250cfe1ad43e989691056263c1e88fad0d1223ba3e9c43b08aa3e342a546b58a4a195c2d485e30d0a1ad233fc5250bda19fc35ac25b0a860f444124285847a2d920c3c6eb0876061a124c40f0a3608f43ef8fad1061080612d8b64816f08040bc80b7050a342c18d8248884b401c3ad42518876193c33a8bbf06d62e7a090c25103ae109477840a999b2051c209812105361ad405482db10be049a35ac837024112161888248886713440da41218242057c43242c58c560db433a843d12723bec4a6415f8a8201ca090ccd90a4a12b40908389128e150c340864f0c56057c1b38ae91eca2a8a0afc389126e2f0c48b412199b2104c0a38525095a208c21982db0242038c24286b512b2251c0af854311ce1f4c340824105891ad60a383ed0c1a2782219c4ad19b210cc29089468867149441184850a861a047878521086512160a38abf0d6a251c76f84848d6b051c20982dd024e017c55f86b507da2f144f04485890a2562411c0ab0152))))) (q (q (q (ReplayFast.packedGroup 6 0x2d9a01fc29d16cd001e01f800686b3403c14c4357847e0f54140432d82da1ee217ecb6d1ac90afe1868f5c8517312419b8df484270c3422e415f833204d20aec15d107d037e0058196815b041c6af409f81be1504572815f051615045728213015a027c43388bc842715045eb8573057e02b479284ad05fa084c2a186810c7a150419688770afe34a4553897307fa23e2196c40317690bf60568573065a0bf47c8432d899211a428783ed15350bf679280ad081e14647d684ad057e084c2a186810bfa0c1417e887716b20d5a17ec0ad06ee197215fc0ad10ce027a145c0a7160d02b62a08bd7014e12b42a0866f042614e47ef85430d0218ac2b980ac84e32fbc2c98c4c814b143c0528d3e84cb3c4c06b418785ba061a128c18d1435091e04b87f9200d07e6182835883cb0ef424183290229078e2b3821683bf37c470d819b1cb9075e0eb89ca82030ac432540a385b6144422184450145037e7e48864814f027c053828a815b150447f857f0dda254c77d8972814f1114221854911f901a6034809f0afe15cc05486eb16b22b945eb89530fca12b42608169157a258c1868b970cae17640fc81cb091901a605680df00d2029c0f187cf0af2040435a899080d302b408182ed01be01a42888ae509923f242348bb30f9e15e43ab8823120e347a073cd4d1842067c6a140df815a01a428987af1402203c02b80df14fe077c0738a21061a0406176810319d62ecc6fd40e78162269c7f08c0481bf02b403482470a221ebc500880f00ae238c1768103134e160c54884c91f9211a40cb8a891766063467d40ad8492027c05380ad0ae602a406f832702ad037e28f83df1412150c34086eb17761bb2056c5730a3e126c5a786eb0dda15fc12880e6814f01a428980b10159027e79280a880d301a4004806b013e0bb408182fd00d2002404f80a715ca00440078fc90ea210dc22081e5057e040c176806b063e15e4500880f14422794183887081830cb40dc81a118c5027e0548265014e01a4060809f01be09ba060c0690152029c77b80c0814f01a40538bb706f6159c79c406980d204047fe827105da040c28a82fd85fa078c3e78cea85fb1ebc500880f03be015c675427180d202a4132c32715c90406080827083c7077c2bc858b0fc5077e0f18a7e82032b9411a837881cf0e1c4a940ad9fc22f5a034c51d0a7e01a42a981df080602b45a880e705da1f4c05484a902060404376830d1bf615e40f1c169101d039e28e81df0a7e01a42018553015a2d4457280e70202078c151845083c7040c176851d17ae0bf4132837d1ce5039e12482ed1ffa078c0738b591a2d039e28e8265100d02b629f806903be100c28e82ed072e02a408180e70a1a02b41c143978a7e01a40ef85530a3a11041cb80c081bf0bb418e81e307be037c4528e9f1d3203541998ea683c704dc3b681e30ae60c3448141e3826e04541de84910ed9077e03482710ace1002073c23904821804735406980d2077c0f18ae5015a039c0e7844a83c702c40ef406983be14fc28e80b103c602a425889190a1a1cb40cb806883c715442cf41df97ae09bc0f181df0ab5039e05487d30dda3e7407386628ab70bb407d83df01be0c7431088a51b4e3a7c74c8f41019e2c9430a812083bf077c0f1827105da15947f0850f097602a47ca891902061cb40b485790fde37720f1c2710ab614fc28e85f103c6167c28680a9032e2464034872c83c73f84287859483bf2b940f1844b03c611340ef45f184e2156c2b2853f0a3a24ac258859f8986110443c43838eca0e0a254c7ed13f227f44a884a91201164e5f78d9118bd148e205811c8483148c4d185230481162e0b489908a93027c05680148a6314bc0c684951ffe2cca120c22f0fc5039e12088d711021d1c45588c1092a039c7038842848310ec298858b0b2609042a486111332180c3214593861a10ec48f890b122a063424a8adf0be2164c32683ad10151526120843d0a9218442fd863f0f9225ec57b87688b1724043be89f912a226e44f744b1815214c47ce86630f1e10f42c588b911021d1c46f88ab096223022c5c43d0f5609042cf86110932162a3c7c9171509167e0c6843d0b3e184426a858b8c06162a3a9c1971e4e3c6a245c30d091514c629888b90a5a235a298c52f0a6228ea080c99102022582331c0a911b6267c33187a882031d4c3f1406980d204023a9c899133225c447b82410a5e10e47858b328c1f0ca430746638f8e248a080c7930efa1e3c3a987a50e8e1ea47d9834b0a5a198a034c72d116201a43e682410f8e392449281008f9b228445588b91182236c18383c916951f1e52989b9150101a648f8881122a2404491818d0696015c0348cfe8e5b1f1c40187cd0e5a26e43f9490581a603542ff48b1941622c450c89b9120924ae7f0850f08c9198e21e8662924f160c53e4907865225c243cc90708d11eae47b8583124d162e3d5892710f2237c2c58a56900f0bf45eb46b5900e1bb21bec6b506f90406080891e8c87247c3d28a4f137a235a080c7a51476293c4fc86431005024e0808d33012507660ec89ca92331f8c3b4889912a225c447b897b15f2267a48bc583133112c626a84b0920f0c0477548bd8ae615fc50e48778a8215cc2bf8d2919e20d2c4a943fd86e20ff230ac30706161de21fec0e707f9128e2a084a307bd) (q (ReplayFast.packedGroup 6 0x2d6c16c8234814f056414d8375102e0d042b781bb075a06bc0de80a71e6e328a053c817053637f40708103014e234a070cfc31bfa038408143ad82b20a6c40b83410ade31cc7338f3702063f0c05380e111a506ee0dd81c11ce10dd614d84bd03310d061768f1705e90cae1e4845084cb06646ec403980720946665837482fb34f473c412584a222ca038cd5d1b86041c692401b803600e66bb8e1f1c4a01c46d780391a96034471184271e263872024c2c703cd006e6bb8e1f1c4200e46a58c5900360f74092832b0c261824776859b009205f2038c07104ca38747108e25025e014c1f18cf907820d0462c803d075a3cf21e0c07b09590d0678f842e80e30f746bb80391a963fe40388c5907820f9a038ceed0b3201c413283411c39099609e803904c912b678f8c58885f0f8c67c4427981a3bbc3df43e79e3e33e21f1cd7720060f021eed0031aed0f0609580391a96041c7fc85eb0b9610bc712431181063b9a08ec507171900e670f80391c46047470e83330621047608e8e1f0072388c188cd7707620f0208ece1f0072388c19d831081733b9405c40399c3e00e40658c591c4a0f9c08e8d7686233c4c62c40c392d612544b440398186032c01c831107d235dc70f8baf200217f21d6c59706832cd4713431193ae030c0658c5900722eaa08dc23d16621c32061c0391c3a388c1198c590682275c7128b2d0a82388c01c8e1d018636bc21683dd1c3d030e0618c591aee0d041d785fc807300e470f811b0622388c71283ad09590c460658c59023635dc70f8e25023b389c1da833d0bf9046e70f83e30752046c0658c5906220c7471083e906d201cc1e7811d19f10c461d48e1f18b20d7c67c8e21023b0474188411b8752387c711863318b2046c1af8cf9084e388208dce1f06763884213832b19f2184c08d867d0b0e36bc07f8aaf1c4918ce01c804a895b17f419d863287c712b470e8e1f1c4a18d40658baf07c617f41da8d768c6b389470f8e2306660eb41e0c3c10bf912b61cd84ac8c67012c62c44ad9c4e153c24385d1095a208a213c33b0623109c3e0412598b2387c08ec33d1c4d028e0518594813b3cb459940619a8e30940cf8d5280070c44224806108320b7428c809d024a03bc177800302390c46188866a8c17116c100c5cf0401162612288dc8953025c254406f80de29ca1eec3ad06661efc309858907b910be03b842e84ef215c13b860a8c5718ac3e1816d0f7518ae3e187fe8c431a241a985751281122621f85331e2e122230ac18d0c230a747cc822d0fed0bee17d804a8c071264117818d0fee3e62300c2e7050117fe29987288bfb270c2bc89308be30eb41da8d928bbb23842c1889a8bb305ec0b980148b9b100c40b43598a0614441ac8a468b3f1e143f8805713d506fe6448ea7037e399a010c6ab0bfe24345de80210c72186a0d3c59f0b9a32740d38c5e8b9b06fc770459f9cde31c40d68e148b2738dc1d78d7a8b173f9c2c581bf035a384a2c5cc6f034e316a2adc81b1056059c3ed4035807600d439b451f98fa32041fb8c308687147c19a8343187915662bb899a8a9315e444c4543911a26fa29fc495087211f229cc9f7114e0b944a54531876a3282037ca2500dd14960ac88dc8a3f370419e8c3a8a2b0304754450d9c5a322c0d68ea889ef3ba41d140f581ea0d221cbc0f703c10b1663c82c485170a2c6f9421f927e25844c3899912e20e5c4d341519fd609ba036c151043e01b2049c09310720ccc53d40a1873e0c4c0504449945200540bd84488233143c3828ed88157104c05583150231100e2018ffb06ca2b92201c40317ad07be0f78e4e814b2c3c052424f88c6119401d824e823b106408e44b189b229e2254cf0108b9128e0b681690f69040608082af8a6e3d9c12182ae89370aa44c444458e320ca429684448923216c59f8718891b15e451944518e321116536862c88070a6c54a44018aee25ca196c16906590f56327868c874f0f247e7439787a6149c1948387884218ca15fc2bf1f610af6227886b061a0e5a157cf1505290ab62808a1284c7004c5b042499a0611dc69340eb9d3e11dc71740e190ca15045eb8367089e15045eb83d50946150457280a909821544075806904921924131826901c109265a385250ae62d3c2bf85410dda22fc1c34011802203da075c3d50afe129441b857300d2058c35b818101522d1c124823d088e13dc4cd4069813e01a4375401f8846007a034c3a700d20abc2ac40698ae60e9c03480eb15e60ab2075c57f0ae60e9c14d806907f21504156864b057a1bb44b982d9061a03ac7fb87e4855b150415643fd861a0e421d3c3a707ab15fc2ac43a7874e01a42bf85730562040417d82d900d62d643f2816919d10e9e03483d507f215042b983fd0a362f342bf8ae517ae2a9c2078fad0fca2c641d38db31aca3eec04a8655039617347f08bb51e9a143c6948635069633c21fec06907f215cc2a08bcd0afe1bb42ee830d02da36b21eac57f00d20fe42b9883502da09262b988f9074e13ea034c2490afe15642bf8b41094a01a40b6837b0be616a422e83a7861223fa034c5410ae61dac5a08525106a2b945eb8941015213042528551061201a416c8649074e258a034c09f0a823e8c03487e501322cdc0b48ffd063a33b21cbc30913650e0e21c853086fb1254338437b853e) (ReplayFast.packedGroup 6 0x4a67bd85ae823b0a7411e804d00a208b40b38128821b166434b85790d3d014e0da85af0b32013c029804d1ba20acc384869f0e1e0aec37f868b0c8a17143a7810d0d76025416c82b7023a2aea15dc5af1ba20acc38785990d3e06d4384804f00a601341f0870106e218ec09e84508567374415985790da90ace1b285790cd21b720dac1b50b3606d415986bb13b619a438f42b3836a166c15d81b50d9a0b5412b85af0b320acc1aa8f58857706d42cc869f036a0aec2d7859905860b0438783eb12390b0616181b50b5e013c026870f0dfe0b0430385c30e9e042c35d813d01b70adc06d42c18b5e06d4370804f05823fec36142c3836a161437041b59ba20b0c26385af0a2e1664159804f009a15e434b86d5080e1d740da86c50d621aa430385c30e9e1b3c7d289c685870b0c2bc86da8587169c33484b90b960b0c6e885e08587013c02886cb05861b722f0c04f00a2178416186d513b61ac22f0c6af13b61bda2e5c4b90b4e1aa42bc86c48973169c33485cb0b5e014c02886050c0e171c2e1869109721b642f885e70bc21b2c3638f7b039917c676586d70e261a3c4ed870a8bcf1ae41b2871a8bc316bc299804f009a1d3c2f086d70df21a3c66f870a8bc316bc027805109a230fc0b1868705362e522e5c5af0b32013c02980510d2a1a6c34e85cb099a18142e3869109721a6436c8c3f0a663b2c1ee81630d0e1a4a2e5c599009e014434a82c30d2d169e2bc82d50b5e166415986690dba281c20385a68b3316642d7c6df0af21c822ccc6670b31169e6e886d485cf0b9417386c48b3337442cc459b9ba21c3a2ccc6d50b2f15e4387456986ca160c35c44758af21ab2159cf1d0b4d0406169847510460acc08044758afe15644c088451ff6208a166c2450a49076623a8e86802b13442ec81d9002900465018011059914c630b821683cf158c0f389ca865b0cb43fe450b96022c0c2b443c1878214c428585f11d9914c62988c2a8a1706b456685e687833af471b81ad19310efe64a8e33034a39b21d2c3a90f22108428541b9874a06e460781ad19cd06e60dc83c0865f066419742fd85fa1902112c4951e610106020822484bb05b4186825d0be617d42d4860a841f160452e41559f0a0dac1df402d842e00b40aa4029841e00a40254595831a0a5e14f82968b1328f446c8a1b13ba0db41e4829f1ef9161e3d380971435152e2c38796854315dc46241bd902a025c3a240af8af225aa055c0b5015610541508315099e02bc0de450b883a1e52276c1e900d9060e57a81830a9513a616c817904d50e0e0c684b6813b063404e41218f0204843c1873f07061c9214bc23d052d139e21c837b02da12545ba409d892a08b40b4809c896f1d4c00d434d812e08060b68261069a08042fa44b382da3fd21a1c413044d05161a18144817302e45ad411b853a046a23cc29f0c0511262748236887b100c5a743a7880626b21b9c0cd1209036e1f880da862f142c4518365164d0b7e7c789d883ff15d41a9402580b62cec012417d85be223a012c3170e3605f415c8f79004a07fc296852f116907fe37b81ff1452065c1b982ed087a0e9c24e80ea887b13bc42685fb05010e9e24e838a86e71bdc0ff8f790eaa12741768e9e85bf15e446741ff9ef222742fe89cd0a5e0a042fd8f0f109a3dac1b6816310a622da012c4d1004a2f8c6aa817b08860b7c07481fd05aa280a012c71b02fa009415c416b887a3f3a012c30505be3de40be8a29032e134407484790b2a1784429895d086e144445b83c501aa03340698aab089212241b983a7113a22d424e813502d6194c4e281ff00490e9e11e82e513a20e9c5194489918e2994172898088931374224862d0c6216ec2f18489118e3d844c0448986e63d8412c88c9119e227445a84ed093a3e0a23cc0e905aa0c1416f84d102c605ec0fe8aab140608ec2838313116e10bc26e84490e2e18c2224c0e91e123be443f85b90f0d0dce44781f5926a183c4b3417d9452065c268801b19b207d421485070a061654178817d01d20d4655581fd83fa13aa0bec17d062f227c53241f5919a063441141cd89123f22099c52d093a11e2082c49516662ab418b405b88060dcc44782a91025009e0b7843b047e07347b5868715b217cc2f68027023e171c7a884e703ea12cc25b862f00f204141a882290266016a044c0890891161e04b88b6839305b411684570391152618484a702da36941bd4541856e2e821eac16d07a912f614f818d003509261248d2c876b2fd419b8bea828b371c6e283371881020e20886a080f70ddc4874025804a01ec03a8ce4804b0094706819f032a391a012c139097a0ed40418d271b8e381408381450cca172c2d78024897b35d40cf81951afd12b6419846488a3103c7f643c1834230421d2ccf51a06067c60d41bf84960a62019c06f037e00cc2fe40998aaa0f02019c033068a0cec74f4033874a3232018c03100660262217c3c50a8e3fa21f3c19f15910946128801a87c7156c2bc82a5854a20040b3886087bb0a6c21485cc8783147460443ad880615244714375880615dc44d43619fae3ed418e41c18af221a20dec06306c106ee0cc8aee835735146a8819f1845029e11980a7035631840e08e44835706ac0d48ca28207238c15189a681c30b4c5ff8588814f0a6c1ba8817014e3c5c0c9800b0026))) (q (ReplayFast.packedGroup 6 0xbc47bd8fad06ca134405b83f3076e0e647e3815303fa013c1dc81850afe0fe42128fb71305013e2b9804e816f0d940a485191f5a110c268815306c6036405b841a81ef3cdc3e540af815e28f203ac36515da058c03a81f3105a25ac13b889302961d8a03ac3650e3615e4020c5870b1100f60a2803b0b6213240a981d303320d9407f803d090616e42b78ebb02fe07a418b8f79031a0614680861918c500f624e85b10992054c0e9819901fe006611a8c75049203dc0f4813b007a006403a80590b3a031c02082291c950516264815303a6066423584630b62142428885030852151c12180d30ace3de402182c909060ef408a81450652127411a812d193a289c2128e3b09da3962075c7e701d5074e0cc83651ef2074c206850d04a6061424e80eb10bd074e0e982270469090e26482271bc907d66918cfb035a305a0f9c1b711f507c6754842d1b7d06de1b288b683670154781406b857201aa0d7c8c7048e1e5a0b5c60f127605ac4974183941e204209ec7410eb61c9c399813d0f1505de296823d1f0217cc2f685bb0bf20eca0a9cf371e2611aa08cc3ef0a8d04062b982a4809b15cc2bf857d13120d944324041809a0102013c04d004d0076026801c800f013400340dd809a1a92063c04d0bed02e6026858c811f2ae411782310fc9004e7bf80131fb6004c47f405182f211aa009c2b10172004c2018051058a040406380b1006e0abc7af83f30c3e054c04740c78026100c02882c50c3a037433082ef051e2a5c06340dd80a231ea05cc3651ff6004c2018051017220ec0ab80dc81730144009840301720372080c0510026100c121826b05b20a2c06e8235036615ea06ece8302ee3a2a009c01305de3c4c08081190a760ac414780dd018e060c06b40c7818e3c5447e40dd856203740c1c0b104d213840ca410185620a3c08c853b04863c5413540b987f212744114013823214ec15880130172065414740b9823214ec158810108060a341284013802602e208cc2b10486147414a81190aaa0b4c17a830102a617ba08cc2ef052502e6007800b05a60ac425a84bf0c3a02e419140a7861a05b402a825d09e213cc22d8b3f07f901ae03588228143046405083a080ab029c15382a304f6100c14d81b703e201543a98533171a07d202ac1b70806064c0f882d9080606dc0ac829b068215bc0f980a70016054c0c18279022201540f882d905b6018a0c1c1b702a607c416c800b05b60a6c201834103e606bc0c180630d4d060e0f882d90306029c1518826835f07cc20181b702b239340d78ddc84f7060c547427792b60f4c4c0420586fe26920fac1830de507c605381f103060a8c47641b7836e029c201829b05e209da0dbc1f50306029c15181f1040a0a6c0db80a708063cdc17a82ed04f5081641884ab103d07d614d8aef03e7060c11b40e181c20bb20d4c71507761c620c1cfcd06ca029c151840305362e5458f8199030615dc0fa8980830725044cd860f12e505462bc88e0814f029c201831682070bd40c1856e814f029c08185730759040e63481a8814f06a4201829b03e610f40818b91171a0fc40fb88bb0a0e22cc1e480a702a107ce20181f1103106a620181f1050a2064142820503e6100c14d88e1172a236424e829f0e522c7c0cc85031176355419481a8853f100c1028285119e07dc45983d305362e5446c88d5163e0c2c22288ba850b08140f9840305360a140fb8577119622dc5ca88c7093a149c14f88c5163e0c2c45a875506550a7e14d8b9508061ca458f81990a061d546aa81a99c7606a47898c9c850b07c4374805a840b0eb42b9843d075907de1f785410162141428383a10ace2aea0f9c4030b023ef20f8c3a703e20a7c154837483e3095c14d8ab700b506d61b88aa8831f15dc46a4161883e108c45a410b821615dc087402d9e3e00b209ec49d0c2904a6264816082172724690813d0a66063c1f78a0d02523d9c0e687291496042c4be412994b2063c1f88128831f0bdc09e413f831a12741ea816d0ae104f65288f7b1ef20664461860f145504a62c08a48823b0adc2a7410d85b20adc25b410b90aa34a44e4830b0216230c7b384ff14a21244515410b894e05b41bd8faf0be629542d4832710b6294207cc1ed03e2378203fcf1f1a36012c79b8f13005637dc7418d571d223a2c07c85a102163a3c0688dbd00fe186c73281e90469042e2138d8281f317ac1888d8281ef319464e8477194d036e1028d9680d722e425e884e802303e407b80090021014e24a8de280a33cdc17d4031806201aa027cc7510450136026857f009a15cc370404d809e036c35881290d7a014c351804d00a23e640b3818e809f036c09486bd00a61a8c2d7804f009a014415b86e1021617042df811f1ea23d8c362828505e9042e08680db009e01346e886d51f4a036c09486bd0b5e0adc5c685330db2063428386e100a6166402684f904de0bb41738f271e8a33ea06dc05308ea0134028822d01b6042c0fb40db821a04fc2cb85af023a059c09e80db0ad104761168129021a013c026805103e617942e1868f021604f40da874f023a1b0422886be821704342f285c3009e013408541b5836a15e435d41b5821a08b4026805103e617942e1868f025216bc15b82b3036a177c7a880511dae15e43668b9505a60e0c36c42b385360a8c0dacab70d81) (q (ReplayFast.packedGroup 6 0xf842fe821106d60e7c1f58cd680673dec1ef401f803e15e449684cb03fd007e12b802f07be128c02a857506a6130466b85791276007c56c823d1369007e260893b08760f7c18280b307c20fac2fe82f7149a394400f8932805f15941ef85570ac6281c0178689128100be2b283df0aae158c50381fe804b0f5c45b402381aa01fa010c3c91da900661b38068802b0d945eb800d8d06003411a401180de02bc0758a98801b003400880150a12140c220843f044e10a409482b50042117c175814515fd005600885030a8e10a4069836303d20d9401280110882142428185470852008c00c841b086600342688623124203540948a29087e065400a8207041611ac56981b9019a3bdc03b8f7b01f60bac03080430cf603042298e4700da396a00ac0110a06151c214800d01aa28a421f8195026a3cec7bd82eb0029008e008850302310086268846b14520b740018651006a0aaa00cc0110a12110428c818700422dec291800d003228a4268846b006a079a00cc4d1030e008400885090a321104720800d0a06151c21480d5053628a421f81950a1e00940b1817908be00641a480e305de0d641c0807518ea161401183bd0906183c210889a8047229458a881e80430044287856707fd005621485471ef60dcc10c858a802313442328011040e13aa008c4d1201200340178011002a154c28c852300f63bdc07a4015802200bc8048365165613447bd800d04fa188a008c4d100220ab408c401189a240241cc82f7005e2c7423284ad001a3c4c1ce83e1145206542a38537002a1dcc09482ed1c820d940a4801110e613442328179001a0bb41b28b290a1a212c1d28022802b13447d4838906ca07a400a865901022bd41018149004100be0069009005e3dec7bc808516f6013c51484d105ee0654176900908ca0094789803d0c8e2bd401983bd0eda0f1c1e0404f9ef6000c0429009005e13442328179095a28a428c81cd1e260c7c0ca82550a8a00f43238af515dd00f68048f1305da1344232812915fe00f408a81d2805f0e547ea402586ca1344006802508ca05e40174025801a13442208129004a0b640bc80a300a21dcc5d140258a0610a41b2800d056a0092006c04f0a06110421482b70019013e268846502f22e2c006402384ae0d940118585005f3dec012402386ca1d3200cc00d06ca1bdc48d836510b10036514851909a20064125800d0aaa093c28789108033003400c8e190a1e140c1e1401989a207f400682d511ba144c28383c2801b00bc0278487005e013c804830509a2119416a855506ca07a400680a900b2016c7d4805f1f6a07f47898aff059216c411d85070852151c1ee842f019a034c011806b007a01747178d531b6a0064681405d831a062c18b80fd027201cc02e81f51ab636fc03b801c80e735a46c78d2f09020ca4083874080bb03f402e8c25183619e4620405d8272011c06e801d0bd63504329805c80d716c41b2807501e2074c1298aeb01f9008e2d883650152017c011807501fe03c40e98253180201ac0398d010a7a318a039c1ad183230b45f98c2280d738e40d68c9a804716c40b1849d0bfa0c5c0c6816b00d636c46a78c5f004633f2035c47108de05dc2bc8fcf1091017e2e682b907e61b94411801b03b23a3a02dc2d509a212b423281fd14050166178800d805e402426884650aaa0d9428c824b00b2016c7d482ff06023e7c144807307e600347f5405b8496134425684650aaa0d9428c85d900b60b3c07780910116093407b405b89a207f4232405984961344017835108c9013e51481951452064c26884651e6e40242aa8a2906ca1464125853b135e2c2c110808d01220b4443e8b95163500be288804f155610fc22185030a1e0b542aa84d10a3200bc0ad806b00b63ed40fe846b06b6144421f804f00be00bc28184430aaa14642878aab02b601ac02d8f7b0852151c06a804309a207f423580d3019a0fbc16a8fb503d20aac57f8773002e2b4c0dc80610a2a06ac083805880c3022403085fd084234d2030cad300c20cba044c0af08420106020886280c306e424e80eb00c20066083801880d706fc054405b86ca134402d817b08d60c1418d8585043d016e41185cd140a0a641dc82b900d637a47cb402f887e017c288804f15560b54281850f0aaa0d94268851902b600bc14c80a900b63ed42a381fd07de11ac1ad82aa80b7208c4e78a310c1e2332017c36509a200240bd808908d6027c017831b00b6151c41189cf0dca12746db405b86ca13440bd846b063622dc0048be7005e0c1402d871b07e63dec05280af06da06ba052c3c506ca1c6c0528097167208f418b849d00c102963b787870c1e1d0a02fc511009e2aac0e58be101c60b5421f84430a0610dc287855514520d94268851903d203fc371887505ae03bc00b817b00be0294235815b00e60c141b08ff1005e3dec2a38113078a010c05b80590e36122445b8a2310fe18a41b78eff1f0a0fec0b088ce80b3036456981b9025a050402c859d065e08a406340d995a6050c0dc40b786ca0f14268846b060a07a405b85850a2a039c56981b9025e3c1205bc8b7144618b42dd85c7016e043c7e98b490e2102de4c0893512ce03ac099404f8a323eb417882d50886143c2688f7b00e6013c205834901e60b1c2ec82150cfa11aa027c5030aaa146421f850f02b6) (ReplayFast.packedGroup 6 0x37666a8c7506520d2c2118ad504fe164a061c67f015e33541a585e9003a28d205bc01f016e037406180ae81bb007c06e84230f0a1e7c3d384a70041037663a87a10f360af411140d99ef63c4c006804b0056075406c805501b9036627b80d881bb121c176802301aa031c2e8811481b307542438f7905da03042438010819b0ce419f8484818f007c01180d51cea0cd473940c38e821ccc09f87888183007c1de81e50eda3ab409b408d84be023205cc585006102de3ba87790e7a1ddc0d4877a8167378467781ed1bd5013602688228153013412040a5809a0f6a01ec493003d00d601a803c81470ddc019409f89fa007a04ecbb50fe1026e4c580918af229d2046ca5d001a298a045c307003d01a61e4801e808f30dc019401d803e129c0b68309003a380c7898c52803b05b400f84a7069e0c2422e85a90d0a195c2f185d500aa113c045833b16c6023400e81c30312380c18e83ef1c1e121c034401d811a05b400f84a7061201540238045069e113c1158df71c0604d418e86250736351c707821d01a636ac6ba812b032609d400e408d803e022c19d816d094e382a045c01f02da129c70240898f7a206441a809d10c501ae00f806b060e27fc00689f681073a0473e83f71b3d01f62b181e2806301540448031111601f44b98013104a022c395407d811a00c47b3888a8063023403e8825006217fc057403180fa20944b98001010625bc044896901361f54200809112ce17ec198803081370634236807d104a09d4086808c80fb020c04489690da20dec2f985ed0b52174c2dd85f912e6026c0578b3300f9026e0468f8b0e5501f6295816d092a06341be81b3038a070c10e82e900fa02e2018c60111d100063a68945011a020c4b7808912d2026c41280130bfe25cc44580af031a027c3ea8091020a3ccc2fd865b12da0004300837d0982138c474856b0eb6091416985250062015c680409f811a026c4128013111617fc057818d0219026e044808b1f160232044c089011902463278169166602bc048864f16ba25b419383848123024441284a50bfe25c2048c01900aa3c3c0b68f6b11d2193c5ae845712da111c3ea408b8116023602689708117030c057896902da01540458033011a015404a89c703e6025c3ad81471ff630dc44583bd06ae23a2045c0af12d2022c0f983eb01220254790836b15c229a4445409192d2030c0b68055011b168c057408b815e0dbc5708ffb111502260068384810715d44b94005800a2142040c0050b7901ee00286a080f300146224077800a2b1203ac0051f5901ce002843080df00143ae406d881600ca035c2bf003d01867e68ae480b7125c00f4051800a1312027c309003d00ee0028e008067042c1b28978805f063408d4025800a020a00cc4a7003d005e22681dd0b91001601980051e260142002c02f00660324027801f00760f14002804b1e3e005c067801916de2b3c02d8b1715f62d3403c842b00c2041c71f40198ac200bc01980c9000a157478f855f019e049c02782170076146428b851d0c56006401240518a32145c0ab801f00762fac1998bf4805f00bc00f803b00662f2c1998f13179100ee0198f37006600142af85190ac2157428e8f1f0096085c015806b01aa033c01d8b8115ce01445af406b8a2e14742e6855d000a158410b80330abe146428e8bcf16e2142c56d80d116a6014609385ac807700cc06a803a809f3cdc019403b81922c22019c03b003e013c28c851b007614743ce883d000a14642b085170aba14740198aa0807701440358005177206c401d8b7880d7007c19e8005178206c401d8b8480d311dc411405b9702016c57d405180a2007a02dc5170a36016a030c3c90135017e19d801e80bb0cf400f404f809e2b0202dc09b07521b9202cc1bd115d00ce10b8032804b007c28d802507b100ee01d80050a32158428d855d0a3a06041318673064a0d7c2984051808a0ed4027c04f1d822aca027c335067a2ac2021c30b003d00164af8005046900d601a84db09aa29f201eca6f029e29c201ac4b114ed00ce080862a805f145c28e85cc803f00bc019801f007900ce00f89dd005f0f7c2998cd7127a0f7a00fc3df003e0034310401f88da007c16f84390086004c66b8055092a00cc20880990906013c2bc8885005e0e2c3008e510bf600d43278b330fa1013e021801305be0154236804f07bd00ce16f804300aa004c23683df0066013e4a088a3013a063408687e880670b7c021849500aa335c009846d0af224b4442818d009e2ad4112864d0cae01142fc85a50baa18041be81c311ca00bc2b5822b05a600cc207831d01660efa027c05500260f7c0b4810d0fa1010e16f83df19ae3524021857909ce26d2021cd4919ae0b7c1ef84e71ff6228a01ac55109a63da2017c01f0132239200fc6c906a61334017801f006a0f9200fc01f00260c5a017c02f13ba00f62bc8938806b01541ef86c906a6003416f84c1013a24ec00f86c906a60f7c009802f001a0b7c4a08885020a24e2019c013059900be1ef85ff003f352401789410ac615941ef8557003e0b7c7da81fe805f158c2b283df0aae007c16f8fb50d11007e00f8941005e100c14e88a2805f007c4a08689005e007c3f48033114619042f985a9047a095c0ae89410aca158c2ab83df1f8a13044d589df19b610ec56c89b7060a)))) (q (q (ReplayFast.packedGroup 6 0x27c420a83ef14d20bdc1cf88cf14ca0dac570410380c200ec4908a3301ba1c6c379800d14c20fbc53482f7119e299425989090072063432d853e8077018406e871b09361bcc0068a61116e010c081816d069a1e6401d89f10426195432b85cf0bc63e0412c88cf09e614dc15a84050719040e03086f3001a298445b804301ba1c6c37b8061001a29844c48543017629941938a66820303c438d40ff9d8a3b3c02f8ca681fb15e45d240f180c2103c1f5843501e23f840628ab681e33ba403040e780c20fbc0088771018a10d2070c0c300dd037603082b70001036e404825a811b015402182008107149c29480ae80ff08fc11e888280bb010c1c9401f80322e5a00bc07f00c1004e07080828003004c02a801f002e39d400b801f000231dc02e8e78806f2c7c0304017802e0bb2015ca3f150629e43138a8c803f004c0308b9500c20004015801f001a005c02a8115006e08e40bc808d021900de0308037002e03a40fb876d00020354015819900c2015400d81a3034a0fa40f28e6081332e54030402b803e00ac39a84e906320262015c061003e003400b8055047204440158c6c8133018400f800d006e0da200fc061002e007c5ca8114803f018458f8061002e04dc01b81f7077a14b407480d908da079421c80190eda010c1b6838d0c5a16a42d585bb08b2007c0cf853e806f018401b8013002e01545c883bd03ee0fc45c6876d0a6601a40f28e86806f018400083f10026005c176805518ee39dc02f8e74805708bc11680e48003018401b80011e6e012c015827304de15942b38507171a20a201bc2b700c1005e03082b7013210a41818061048a0b4c15b826b0c3a00dc06d801304da05c400b88ea8133036c1ae835b0131036e03082b7156e018412282d3056e09ac30e80370aaa004c1b4800d11ba037406d8aff0c45038628f80e701e1037612282d304d6004c0708102802301842a3850501ba105c207801081f7125409b40dd80c2151c29b81f701ba00340c08533033203e411a81348023052400840f98002018207ac71b0aee15e44c084e7111d0046008839d0c1900461cf85670ac62a6c2da83a317b20f3c07a80f7002208dc2988267042d00460308011013d03de2a7806081eb018400683688193025c06440f38116035478440f19d1236841fb8e8481d7030c03a404599e628dc02f804481bb103c379401d83020072064c36d072102c6034804315e1016e2bc87a6809b016c02680a98a66046202dcfcd00b60c6c0ab405b97ae016c18980a913a60fb4058800f02ea239c58840a9809a016c1898bd70b9a02a415c819113a502a602d8fcd046e3c4c1898bd707da274c51480a91cc60374636405b80321f7a026c05b01c60132063c5770af225fa02dc05b01d601fe071801900fd016e02d80eb07a2038c00c8a7080b71394075805b01920da418a820e8147028c06383a081df038c00c88d081d70d9407180cd150e15e44cb401f868e007a073c337003d038e24e801e81bf0ccc00f40dd868a007a06cc3cd003d03561e9801e819b12ac00f40c9893e007a019c40d0065031e20480328187101c01940c18aa600ca05fc055050d02ee02a8846816f14bc0d940ab87da02aa059c055050102b602a81c2813b01540e3409b80aa344a049c0550435023602a83e680e70154247406b80aa077a024c3ed061d011605980451a0e07ac688404581f207ba000c055000100e6194801e80433a9c1d88d8a80033dec04680450072153c0648f130a8e14141d185031ef20044006801f00963cdc78f811d019e002c0048197093a2a2c124802105e201cc06080930002112c43a80ba8043065c00f849d04922a2c08e85470a0a0e8c0068367009203041048001803e127400080210242167c08382e50f62351a010c0210cfe04f418380ac8093151c28283a3001a047400f850709ca01cc176823509d60de457f84c1024e07840248397017e00042bc82a5013a01ac3de880109521cba000c1b700420002049c4cb1bc900e606a804b01be00e2046c2f701aa2e52022cf7900223dec789800d015e01141b38067003e012c79b83f1001600ac08e8a9f011a024c039809b131623441728a748137007c25382bd1f0d024e2a38507001a0bb411a84eb06f213040f08049017e33cc25383c9142902363e287b70ff615243f54073819a3a9c74f83331d310116057801f00223dec789800d008a012c79b800b032e01cc06a82b700fe129c04683cd0aee0a94705408d8e361fd40e4898080ff0034272808c80e701fc00d8a4503420cd46fa40119ef23c4c7bd801101aa2e54266819901b20b542aa8073019613e404982f10852141443a83ef00aa094404d80c6812701541288253003e008c74483351d0100461b1801080e3152c38d40118a9e032478985470a0a0e8c14d8f7b099a0bdc0cc80d905aa15540068045056e033c79b8f1f03b6085403882f10022024c0198e09016e19fc01885850e36007451640b7803e0bdc0cc809b18ea0ca456a89b10b260ebc2398ebc81371224020c5770081024e00f83f50186024c06e848904a6038c1e68b12812714e4073886f091101c600f8f591c2200cc05b809305e60044061837100e214e404d80e798ea0ca424984230b260084092409b90d622a44f38247108101c600f80dd01c60d2c03882bd0135038e2f4801d14dd) (q (ReplayFast.packedGroup 6 0x7e2078041025608cc06e80ed009e2a6c026812902320034224806f0016060408380ff002f007c1524011809e00440828233028d004600b800d020a002c008807b06d1005e06e800d002a01b403a8105002e0f8c0c0810680db0414008404f8a0a041408d4041801a155400a800b044e0282010c581111d006e00d88f0801b0184036804f004210ac1768921020a012c02080a3001a02e2036c06d0aee0082036c021085601b409f813680db03740a1807f089e013c06e814312420ef401b81150a5a041402080fb014605b40da404f820a046c08580110a0a0e7c01082ed1242013402783bd03ca036475e404f83e23a9a010c02101d2114401080e9008204aa010c2ed004201b4027838901da01040518f21024602ec02580a481773a8c75283f71b45029605286371e5e02ec02f8e9d1b0a30346ac40bb9916309c6068c2080db1144027c92100421234018402185da0414008811b0a0a0e7c0268020801b00346458ea500be3a72010c0211d3d007e05d80dd003e043c09c832700da0f14082804f0af200c40f9804306da3be42e780c70bd200645bf40c78a9a10ec2bb8982809f031c00fc0071a6e007c06e80bb000e15e407a882d020608f41bd816d003217cc05f85a9132a11744d48043009e07cc187894c803f001c05d80dd0af220b43ee837b0be616a407a801f009e0d9c4a640c78272031a062c139054102ee00380bb027215e47b640bb8af2224a059c1390e360c9c2bc886d112a006405d40078af2001a04dc0391d79001e00384d90162026c0718007124200540f98527006200e40348ebd03e601a403081031122223c02183868163018444b409b924200c401c80e3020a3af406c8011000e046c28281190742223c0208450800f03742bc800709b220c426d85e9002a20ac01e827508da060c04d87b3135203140cb82ed01fa38ba04dc03d002a09d423681e902d20604132400f85f20262003c18d0af2001c11e8275001e07cc058803104ae01b2007c007007a10e411e8527124200c401c847d0cb6197c33a8591008a0eac0828ebc800f095c00381e90af2003c13a846d0302156c0c680e304c9003e2bc84d909b600544ce84c3000e19640e58f990bda3d446cc88f5001e11040f482571fa23c92003c4db09b2137c2bc8007002a26743f086591716072c10288f50c5e2cbc05b400784ea063411e852708da26343ed89a9032e0314477813701660a5c2fd8f0f029a026404d80cb1b323dcc0b281cb03a204c457185db086e001c33a40cb8fb6263413a80c505da04dc6bc40c585e22bf202ac05505f9022602a8088817b01543a5402780aa009a055c0551689027e02a834c80cb0154123400180ca000204cc0551f01024e02a8b3880e30154803406d87020002035c05509f5018e02a84dc80bb0154377405984ce0002025c0cf0001012602a8260808b01541414041818a000201bc00101a6043a019c0150df500be017857903e61d643b080330aee1d8c09c875e806708f4295849500a610e4245864d0062044408e8154805f037439840238206027a005c0f100461bd400540238b02002e00585210de5002e3738023005e002c00c84d7131d00be00080dd02021f5c05e8023112e3e642f985b7130a1d9c4a781f901cd002e000805501ba04043eb80bd0046225c4c289a502ce041411c80490016018c02580ab03022c8c17e8305008a0502011c001017a05443eb822d01ba04040b381051f3215e42f987ad14d6047c0fd89ff0046135c08640239f3217cc2e9822d02ce15e47698139150d006e2bc892680030184000401382061bca004c0330259000604c814f0012006c02a802306d200540498001005e0604131812d0066005419080130226045c06b402f803606640ce40238046002420c801b012604b40cc8001002a060400d819c8047002400d8199012601e411c8aee803700240a780f70196034407c8f131e3e0da44448f18801303dc08280f70036005404c8009019608dc0dd40098132053c00d819901ee047400a823702920da406b84cf1e3e20a47898f370096159c036846900120bc4806851100d60b2c439401b80aa053c04c80370036008c45b80f7078a054c11e802f0e96017406d402f815e00bc071808d147100be018802f015d008e07b83c5000207cc077871b011a055a00dc099029e066400d803701ee000402081f300b203bc02180231d0620f40ce4041831a0104038415782ae036e46280db1459055e0c7874b0171054e000871a829f040c07b414b8bae0cb20a3c011074105165088882828703f443d8834801f003c00581cf03ba12ea0a0c2710b1e017c06f8c4a808b056478b8044801b1074211800c827f0054379413d8086022c2bc89f680c33dec030413b8e46018209ccf8b00c104ce49e8060825f119c030412d8de20182095cad700c104a666f8060824b199c030412192ba018208ec3e900c1046e2a38060823314dc03041118a6a0182085c53300c103b61f58060817b0ad403040b5894229d2043c131017a021c07640a180c20fbc00884d1016a028400581730215033606680e3150d02a60548060821f0bdc030410d80c2038c00c82f714e9042e16a81d6820f382c629805f1c0904161f7806082070fc4030403b8b0a003603086f3001a298400c80610de6003453080dd0e3600ec0818305009e) (ReplayFast.packedGroup 6 0x343ec816f00ba018c77a8095004e1d7c02386f6801f21740038015000207cc006800f002f025c053400f800207cc021800f064e005c0048738802f00040f980f30c5a16dc7dc8706802b001c00e800c801f000c2ac40079326000c4c581390e05000e0308017000e007c0078003112206342368005033200a404089568007005c003801f08da0054001801b00c2066401888968037018400b800700360214113401b803e005c003801b0826008200dc015000611b413a818d033200b2003c0130002003c00f800d003607cc3b0809700e217cc2dd85f50b9e00040f98993000e063429780e30045006e00f800f0036007c00a8061016215d444d401f8056007c0128579002a244a015c01700c2009400a846d000606640158031831a00b6014834306d100ae2c1802500c215e400a88e0804b15e4012801f001e04943cf4025801e255a00fc01f0009008e23d847f09de0e3c06f8390803f00040f9800d012e005c00780150af2018446a823d0a5e063403882970bda17d417081370bf2173c022801f14c2009407589f701160a4200fc00103e601c42fa85c3012e02f4084808701aa02aa00bc061000a005c007800d002a20044c988d5031a038c30840178af2005c00f801500c219da00fc00f002e006e0308890802f001c2368275031a15e400981810ab606646ed4013802a0012007c00b00c2003400b8097001e004c3a485790e75004e007800d0026226c00d80510289006e00780131136006c006844f115a284444185850aaa05f4040801c8027000424a844f000e007c009830d063a3ada009c01f001e004a00fc01b08da0d9c07a401b801e010400785750bb9005e0068053001a05b432b85e30091003e0068043007a10e40b6800e802715e4443400d801a1bf400980150381004e7a786fb00c2000400f801b099a005c42480430026218c00c844f001a20640c680230c9a195c2fc85d50f92027440e822b05aa01d40cc802d095e3172011c001002e004c43184391092010c00c8454803f0004009801710c610e44248043003211540008013002e218c03088190a5e063400d84391092010c00c800d0c9a19542fc85a50b9e1f2423e881d00be01d478480c30e35006e00b801300c2022200bc5790019004e08781030e35003601988351056004c37d8327105a001c00d882b064e20b424a8439003e005c31685bb0019007e00081f30236044401c8030803700040f9830d0e3a2082009c001105617a400c81f300862efc32a85cf002e043c416882f0025005e00081f3078a3be408e8030801303040044013800220ac00c81f300862efc32685a508760036586806110210016002857501ba1bec00081f30dce001401a800d003600142bc89850cde04cc018810b06da2b844cb400d8de60034020801301ba0604002806102723c9c00b85630aca1184011804b0466019c0938579129e1d9c3f0899700ae001c68240178002018400980dd030204e479381330a06010411c800508c60c1400f801703e60db42bc800103e620c40328766802f018403b8f1305da005c2c5400d81ba004c0c0823900c2133c00686f300ee04e417680171e4e3cdc2c5400d8de6000400980dd0b6607cc11c80610cde04e47938f37001a243404b802a808300d4002401b800a006c01ac5790161006e020802b003600d44c780610026058c04c85ed0bf200d44cb80b7002e0014003894f0be6171c2688b8b133a2d5c07086f2803700ac000801b03e6001403086f30af2248409c8025112e1d9c0418997002e025c2ca401b8006006a009c013000a00d42ba80e3132e010609c86f2806b15e4002401381ba004c37d402b81ba1bea009c02b000a01840098575002d004e37981330216018400980250332049401a8237026900d6081804b0cda08dc03e84348027004c015c02b0de604cc281810b008201346ff816d006a38bc0cd82371cd100d6030815915c600d4755404d80c20bc2020c06105e2001406e8dff0aea052a015c6f30266140c085810300c2386409782391e26057a009c0050fae15b40b38e0e800b037437d86f30026010406e866f0266042c0028239011e06041528def009e016403484790169001600081f30266042c3378013008201a43bf8041002619bc099810b00d20134002823d02da128480a802a80d329045438a7d06da2b82026c0010266042c3378013008208f40f9804d00e2025c2f985a900d201b45208a8709ea29f2036c10b047a1dfc2c18073133501a6277836d14721acc520404d8f3e1eb403987a6802700040208013009a1344379866f026604e409085010a06058c1a1900903e60c1404c85f30bea174c2e7806900da01bc0c680ad046200c4064876a80df02bc06487a680d317d42e780690b0601b652080c90f5901a64d28499133501660008a1f0932286a026c04d0de5013e40684991009013609c80cd0de604e4020804d0b061f5c23c899a809b269454386151019010603085dc807301a404d401f8cde007c0184017802e039200fc66f1525005e171892880230064046400d8f1a1e8c01c81a6801707cc000c0a90022103c02080dd025603b40278a9b001a00040c08059004a1892000c011003e04ac11980ed009e2a6c026810701fe0044207804f01da2c1409d8001008204ac11980dd025204640068017041a002a00bc075002d))) (q (ReplayFast.packedGroup 3 0xc46880c511a9003e0038003001a08f40078092802f01843a2879f000200ba007c3c5021e0242002c005000e0d9c0074015821e040c003800f8af200ea004c0430032027c7b74007800200340f980070012001400780430032027c7b8400f800200240038051001e0034002832702da07cc021801900d623e4479901500c202ca007c00f0012000c4cb8003133615dc1b38980801f139400240098012001c0928139000207cc0218003001a1d8c00c809e80130da4000800703e6010c001800d001e26044a4810f064e0f144c18015002e1d7c00483cb1e11005e000801703e5005600089830006260401b86d303e6) (q (ReplayFast.packedGroup 2 0xc002857900010016002800d000e000c030800914ea2364021823d007e05b400c80bf0be6015454185a9100a1544109807913f500262bc8006800b0034003800500160024007800300b500060008a1a80130014003810b001a04cc004400f812e0042002c00103e600140038061002e006c09e800e8037) (ReplayFast.packedGroup 0 0x3740098015000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21541 : (runProg 6 (evenMask 217) (s21541,get4 s21541 0) p21541).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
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
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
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
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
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
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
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
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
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
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h64 h75 h76 h84 h96 h100 h103 h104 h116 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u103 (R u71 Z322 71) 103)
  have u69 := (R u103 (R u71 Z326 71) 103)
  have u67 := (R u103 (R u71 Z329 71) 103)
  have u79 := (R u103 (R u71 Z331 71) 103)
  have u87 := (R u103 (R u71 Z332 71) 103)
  have u12 := (R u76 Z546 76)
  have u39 := (R u103 Z1977 103)
  have u101 := (R u104 (R u103 (R u71 Z2007 71) 103) 104)
  have u99 := (R u104 (R u103 (R u71 Z2010 71) 103) 104)
  have u111 := (R u104 (R u103 (R u71 Z2012 71) 103) 104)
  have u119 := (R u104 (R u103 (R u71 Z2013 71) 103) 104)
  have u40 := (R u104 Z2030 104)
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
  have good : Claims4 f s21541 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z5302 u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1106,(R Z5752 u127 127),Z1106,Z1106⟩,⟨(R (R Z2345 u101 101) u111 111),(R (R Z6672 u101 101) u119 119),(R (R Z2345 u101 101) u111 111),(R (R Z2345 u101 101) u111 111)⟩,⟨Z3591,(R Z7540 u101 101),Z3591,Z3591⟩⟩,⟨⟨Z387,Z5429,Z387,Z387⟩,⟨Z1363,Z5864,Z1363,Z1363⟩,⟨Z2639,(R Z6845 u111 111),Z2639,Z2639⟩,⟨Z3859,(R Z7745 u111 111),Z3859,Z3859⟩⟩,⟨⟨Z653,Z5540,Z653,Z653⟩,⟨(R u65 Z1695 65),Z6130,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2954 121),(R Z6968 u111 111),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4619 u127 127)⟩,⟨⟨(R Z912 u84 84),(R Z5633 u96 96),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R u121 Z2125 121),Z6386,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u64 (R u62 Z3278 62) 64),(R Z7227 u75 75),(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩,Z5015⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5341 u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1143 7),(R Z5788 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2407,Z6739,Z2407,Z2407⟩,⟨Z3674,(R Z7591 u101 101),Z3674,Z3674⟩⟩,⟨⟨(R u76 Z470 76),(R Z5452 u100 100),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1398,Z5974,Z1398,Z1398⟩,⟨(R u20 Z2679 20),(R Z6878 u111 111),(R u20 Z2679 20),(R u20 Z2679 20)⟩,⟨Z4191,(R (R Z7781 u99 99) u119 119),Z4191,Z4191⟩⟩,⟨⟨Z701,(R Z5580 u127 127),Z701,Z701⟩,⟨(R Z1761 u100 100),(R (R Z6212 u75 75) u101 101),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u57 Z3020 57),(R Z7003 u101 101),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4731 u127 127)⟩,⟨⟨(R u20 Z974 20),(R (R Z5649 u96 96) u127 127),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z2185,Z6452,Z2185,Z2185⟩,⟨Z3375,(R Z7355 u99 99),Z3375,Z3375⟩,Z5047⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5368,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u57 Z1248 57),(R Z5815 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2538 121),(R Z6791 u116 116),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3738,(R (R Z7622 u101 101) u119 119),Z3738,Z3738⟩⟩,⟨⟨Z519,Z5486,Z519,Z519⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z6022 u116 116),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 Z2800 126),Z6897,(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z4343,(R (R (R Z7830 u99 99) u111 111) u116 116),Z4343,Z4343⟩⟩,⟨⟨Z778,(R (R (R Z5597 u96 96) u100 100) u127 127),Z778,Z778⟩,⟨Z1833,Z6278,Z1833,Z1833⟩,⟨Z3071,(R Z7080 u116 116),Z3071,Z3071⟩,Z4957⟩,⟨⟨(R u20 Z990 20),(R Z5678 u100 100),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R (R (R Z2240 u75 75) u99 99) u111 111),(R Z6526 u116 116),(R (R (R Z2240 u75 75) u99 99) u111 111),(R (R (R Z2240 u75 75) u99 99) u111 111)⟩,⟨Z3455,(R Z7461 u99 99),Z3455,Z3455⟩,(R Z5209 u96 96)⟩⟩,⟨⟨⟨Z293,(R Z5407 u127 127),Z293,Z293⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5842 u127 127),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2605,Z6814,Z2605,Z2605⟩,⟨Z3801,(R Z7690 u99 99),Z3801,Z3801⟩⟩,⟨⟨(R u76 Z598 76),(R Z5507 u127 127),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1554,(R Z6074 u99 99),Z1554,Z1554⟩,⟨(R Z2849 u39 39),(R Z6939 u99 99),(R Z2849 u39 39),(R Z2849 u39 39)⟩,(R (R Z4467 u96 96) u127 127)⟩,⟨⟨(R u65 Z856 65),(R Z5615 u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1975 u101 101),(R Z6340 u111 111),(R Z1975 u101 101),(R Z1975 u101 101)⟩,⟨(R u126 Z3206 126),(R (R Z7156 u99 99) u116 116),(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R Z4985 u96 96)⟩,⟨⟨(R (R Z1072 u69 69) u87 87),(R Z5705 u100 100),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨Z2271,(R Z6596 u116 116),Z2271,Z2271⟩,⟨Z3530,(R Z7505 u99 99),Z3530,Z3530⟩,(R Z5244 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5309 u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1114,(R Z5760 u127 127),Z1114,Z1114⟩,⟨(R u126 Z2380 126),(R (R Z6712 u116 116) u119 119),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3613,(R (R Z7555 u101 101) u116 116),Z3613,Z3613⟩⟩,⟨⟨(R u1 Z402 1),(R Z5433 u96 96),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1374,(R Z5868 u127 127),Z1374,Z1374⟩,⟨(R (R Z2663 u99 99) u116 116),Z6852,(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,⟨Z3864,(R (R Z7751 u99 99) u111 111),Z3864,Z3864⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5551,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1724,Z6154,Z1724,Z1724⟩,⟨(R u121 Z2958 121),(R Z6976 u101 101),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4647 u127 127)⟩,⟨⟨Z917,(R (R Z5637 u96 96) u127 127),Z917,Z917⟩,⟨Z2136,(R Z6400 u119 119),Z2136,Z2136⟩,⟨Z3321,(R (R Z7262 u75 75) u111 111),Z3321,Z3321⟩,Z5023⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5345 u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1149 7),Z5794,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2427 u39 39),(R (R Z6757 u75 75) u99 99),(R Z2427 u39 39),(R Z2427 u39 39)⟩,⟨Z3707,(R Z7596 u119 119),Z3707,Z3707⟩⟩,⟨⟨(R u76 Z478 76),Z5459,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u20 Z1405 20),Z5988,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R u20 Z2684 20),(R Z6884 u75 75),(R u20 Z2684 20),(R u20 Z2684 20)⟩,⟨Z4239,(R (R Z7794 u111 111) u116 116),Z4239,Z4239⟩⟩,⟨⟨(R u7 Z707 7),(R Z5585 u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1773,(R (R Z6232 u75 75) u119 119),Z1773,Z1773⟩,⟨(R u57 Z3030 57),(R (R Z7024 u101 101) u111 111),(R u57 Z3030 57),(R u57 Z3030 57)⟩,Z4931⟩,⟨⟨(R u20 Z978 20),(R Z5658 u100 100),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z2189,(R Z6468 u99 99),Z2189,Z2189⟩,⟨Z3386,Z7398,Z3386,Z3386⟩,Z5052⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z5381 u127 127),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u121 Z1271 121),(R Z5822 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2548 121),Z6796,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3756,(R (R Z7631 u111 111) u119 119),Z3756,Z3756⟩⟩,⟨⟨(R u76 Z586 76),Z5490,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1495,Z6032,Z1495,Z1495⟩,⟨(R u126 Z2809 126),(R Z6903 u75 75),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z4405,(R (R (R Z7840 u101 101) u111 111) u116 116),Z4405,Z4405⟩⟩,⟨⟨(R (R (R Z808 u72 72) u79 79) u96 96),(R Z5601 u96 96),(R (R (R Z808 u72 72) u79 79) u96 96),(R (R (R Z808 u72 72) u79 79) u96 96)⟩,⟨Z1876,(R Z6288 u116 116),Z1876,Z1876⟩,⟨(R (R Z3119 u116 116) u128 128),Z7096,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩,(R Z4965 u127 127)⟩,⟨⟨(R u20 Z996 20),(R (R Z5686 u100 100) u127 127),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z2244,Z6538,Z2244,Z2244⟩,⟨Z3470,(R (R Z7486 u111 111) u116 116),Z3470,Z3470⟩,(R Z5221 u127 127)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),(R Z5416 u127 127),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1331,Z5850,Z1331,Z1331⟩,⟨Z2611,Z6818,Z2611,Z2611⟩,⟨Z3809,(R Z7703 u116 116),Z3809,Z3809⟩⟩,⟨⟨Z620,(R Z5512 u96 96),Z620,Z620⟩,⟨Z1572,(R Z6092 u111 111),Z1572,Z1572⟩,⟨(R u104 Z2920 104),Z6949,(R u104 Z2920 104),(R u104 Z2920 104)⟩,Z4515⟩,⟨⟨(R u20 Z877 20),(R Z5619 u96 96),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u104 (R (R Z2082 u72 72) u100 100) 104),Z6352,(R u104 (R (R Z2082 u72 72) u100 100) 104),(R u104 (R (R Z2082 u72 72) u100 100) 104)⟩,⟨(R (R u126 Z3210 126) u128 128),(R (R Z7200 u75 75) u116 116),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩,(R Z4989 u96 96)⟩,⟨⟨Z1076,Z5715,Z1076,Z1076⟩,⟨(R u76 Z2278 76),(R Z6618 u111 111),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3545,Z7513,Z3545,Z3545⟩,(R (R Z5257 u100 100) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5314 u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1125,Z5772,Z1125,Z1125⟩,⟨(R u126 Z2388 126),Z6718,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3645,Z7578,Z3645,Z3645⟩⟩,⟨⟨(R u65 Z431 65),(R Z5437 u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1389,(R Z5872 u127 127),Z1389,Z1389⟩,⟨Z2668,(R Z6856 u99 99),Z2668,Z2668⟩,⟨Z3881,(R (R Z7766 u111 111) u116 116),Z3881,Z3881⟩⟩,⟨⟨Z680,Z5561,Z680,Z680⟩,⟨Z1744,(R Z6172 u75 75),Z1744,Z1744⟩,⟨(R u121 Z2962 121),(R Z6985 u99 99),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4679⟩,⟨⟨Z958,(R Z5641 u96 96),Z958,Z958⟩,⟨(R (R Z2161 u46 46) u58 58),Z6416,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3339,(R (R (R Z7277 u75 75) u99 99) u119 119),Z3339,Z3339⟩,Z5029⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5349 u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z1200 20),Z5800,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R u104 Z2491 104),Z6769,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3715,(R Z7604 u119 119),Z3715,Z3715⟩⟩,⟨⟨(R u76 Z482 76),Z5471,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u76 Z1423 76),Z5998,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6888,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨(R Z4263 u96 96),(R (R Z7802 u99 99) u119 119),(R Z4263 u96 96),(R Z4263 u96 96)⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5589 u96 96) u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1791 u39 39),Z6242,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u57 Z3034 57),Z7059,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4939 u96 96)⟩,⟨⟨(R u20 Z982 20),(R Z5666 u100 100),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z2198,(R Z6486 u116 116),Z2198,Z2198⟩,⟨Z3422,(R Z7416 u99 99),Z3422,Z3422⟩,Z5193⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5389 u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1279 121),(R Z5831 u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2563,(R Z6803 u111 111),Z2563,Z2563⟩,⟨Z3778,Z7639,Z3778,Z3778⟩⟩,⟨⟨(R u76 Z590 76),Z5494,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1499,Z6048,Z1499,Z1499⟩,⟨(R u126 Z2816 126),(R (R Z6915 u75 75) u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R Z4433 u96 96),(R (R (R Z7852 u111 111) u116 116) u119 119),(R Z4433 u96 96),(R Z4433 u96 96)⟩⟩,⟨⟨(R u1 Z823 1),(R Z5606 u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1931,Z6308,Z1931,Z1931⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7104 u111 111),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩,Z4975⟩,⟨⟨Z1046,(R (R Z5692 u100 100) u127 127),Z1046,Z1046⟩,⟨Z2250,(R Z6560 u111 111),Z2250,Z2250⟩,⟨Z3509,Z7492,Z3509,Z3509⟩,(R (R Z5235 u96 96) u100 100)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z5421,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1339,Z5854,Z1339,Z1339⟩,⟨Z2619,(R Z6832 u99 99),Z2619,Z2619⟩,⟨Z3830,(R Z7728 u116 116),Z3830,Z3830⟩⟩,⟨⟨Z635,(R Z5516 u96 96),Z635,Z635⟩,⟨(R (R (R (R Z1604 u79 79) u87 87) u96 96) u127 127),(R Z6102 u75 75),(R (R (R (R Z1604 u79 79) u87 87) u96 96) u127 127),(R (R (R (R Z1604 u79 79) u87 87) u96 96) u127 127)⟩,⟨(R u57 Z2946 57),(R Z6953 u101 101),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4539⟩,⟨⟨Z895,(R Z5623 u96 96),Z895,Z895⟩,⟨(R u57 Z2095 57),Z6362,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3231,(R Z7205 u75 75),Z3231,Z3231⟩,(R Z4996 u100 100)⟩,⟨⟨Z1088,(R Z5737 u127 127),Z1088,Z1088⟩,⟨(R u76 Z2287 76),(R Z6638 u99 99),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3566,Z7522,Z3566,Z3566⟩,(R Z5276 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5326 u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1132 7),Z5781,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u126 Z2394 126),(R Z6728 u111 111),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3656,(R Z7586 u116 116),Z3656,Z3656⟩⟩,⟨⟨(R Z461 u12 12),(R Z5441 u96 96),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R Z1393 u75 75),(R Z5962 u75 75),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R u20 Z2673 20),(R Z6865 u99 99),(R u20 Z2673 20),(R u20 Z2673 20)⟩,⟨Z4099,(R Z7774 u116 116),Z4099,Z4099⟩⟩,⟨⟨Z686,(R Z5571 u127 127),Z686,Z686⟩,⟨Z1757,(R Z6182 u75 75),Z1757,Z1757⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6995 u101 101),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4711⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R Z5645 u96 96),(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨Z2173,Z6434,Z2173,Z2173⟩,⟨Z3355,Z7299,Z3355,Z3355⟩,(R Z5041 u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5356 u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R Z1234 u72 72) u84 84) u96 96),(R Z5806 u127 127),(R (R (R Z1234 u72 72) u84 84) u96 96),(R (R (R Z1234 u72 72) u84 84) u96 96)⟩,⟨(R u57 Z2509 57),Z6783,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3729,(R (R Z7615 u99 99) u111 111),Z3729,Z3729⟩⟩,⟨⟨Z491,Z5479,Z491,Z491⟩,⟨(R (R Z1442 u84 84) u96 96),Z6014,(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R Z2745 u61 61),Z6892,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z4303,(R (R (R Z7821 u99 99) u101 101) u116 116),Z4303,Z4303⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5593 u96 96) u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1826,Z6256,Z1826,Z1826⟩,⟨(R u121 Z3058 121),Z7073,(R u121 Z3058 121),(R u121 Z3058 121)⟩,Z4952⟩,⟨⟨(R u20 Z986 20),(R Z5672 u100 100),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R (R Z2236 u99 99) u111 111),(R Z6506 u99 99),(R (R Z2236 u99 99) u111 111),(R (R Z2236 u99 99) u111 111)⟩,⟨Z3430,Z7445,Z3430,Z3430⟩,Z5205⟩⟩,⟨⟨⟨Z268,Z5401,Z268,Z268⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5836 u127 127),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R Z2584 u58 58),Z6808,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3784,(R (R Z7671 u99 99) u116 116),Z3784,Z3784⟩⟩,⟨⟨(R u76 (R Z594 u75 75) 76),(R Z5502 u127 127),(R u76 (R Z594 u75 75) 76),(R u76 (R Z594 u75 75) 76)⟩,⟨(R u126 Z1544 126),Z6060,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2830,(R Z6926 u101 101),Z2830,Z2830⟩,(R Z4451 u96 96)⟩,⟨⟨(R u65 Z849 65),(R Z5611 u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z6318,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u126 Z3198 126),(R Z7138 u99 99),(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R Z4980 u96 96)⟩,⟨⟨Z1056,(R (R Z5697 u100 100) u127 127),Z1056,Z1056⟩,⟨Z2259,(R Z6580 u101 101),Z2259,Z2259⟩,⟨Z3519,(R Z7499 u116 116),Z3519,Z3519⟩,(R Z5240 u96 96)⟩⟩,⟨⟨⟨(R u7 Z337 7),Z5425,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1347,(R Z5859 u127 127),Z1347,Z1347⟩,⟨Z2634,Z6840,Z2634,Z2634⟩,⟨Z3840,(R Z7739 u116 116),Z3840,Z3840⟩⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R (R Z5520 u96 96) u127 127),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R u1 Z1663 1),Z6112,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2950 121),Z6961,(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4567⟩,⟨⟨Z908,(R Z5629 u96 96),Z908,Z908⟩,⟨(R u121 Z2117 121),(R Z6374 u99 99),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u64 (R u62 Z3268 62) 64),(R Z7218 u75 75),(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩,Z5006⟩,⟨⟨(R (R Z1101 u30 30) u54 54),Z5745,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z6652 u99 99) u119 119),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3572,(R Z7530 u119 119),Z3572,Z3572⟩,(R Z5297 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z5305,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1108,Z5754,Z1108,Z1108⟩,⟨(R Z2346 u101 101),(R Z6694 u116 116),(R Z2346 u101 101),(R Z2346 u101 101)⟩,⟨Z3593,(R Z7544 u116 116),Z3593,Z3593⟩⟩,⟨⟨(R u1 Z389 1),(R Z5430 u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1365,(R Z5865 u127 127),Z1365,Z1365⟩,⟨(R (R (R Z2660 u99 99) u116 116) u119 119),(R Z6846 u116 116),(R (R (R Z2660 u99 99) u116 116) u119 119),(R (R (R Z2660 u99 99) u116 116) u119 119)⟩,⟨Z3861,(R Z7746 u116 116),Z3861,Z3861⟩⟩,⟨⟨Z654,(R Z5541 u127 127),Z654,Z654⟩,⟨(R (R Z1706 u99 99) u101 101),Z6132,(R (R Z1706 u99 99) u101 101),(R (R Z1706 u99 99) u101 101)⟩,⟨(R u121 Z2955 121),(R Z6969 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4633⟩,⟨⟨(R Z913 u84 84),(R Z5634 u96 96),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u121 Z2126 121),(R Z6390 u111 111),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u64 (R u62 Z3279 62) 64),(R (R Z7255 u75 75) u116 116),(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩,Z5016⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5342 u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1145 7),Z5789,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2413,(R Z6745 u111 111),Z2413,Z2413⟩,⟨Z3675,Z7593,Z3675,Z3675⟩⟩,⟨⟨Z472,(R (R Z5453 u100 100) u127 127),Z472,Z472⟩,⟨(R u20 Z1399 20),Z5978,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2680,(R Z6879 u116 116),Z2680,Z2680⟩,⟨(R Z4203 u96 96),(R Z7783 u101 101),(R Z4203 u96 96),(R Z4203 u96 96)⟩⟩,⟨⟨Z702,Z5582,Z702,Z702⟩,⟨(R Z1762 u100 100),(R Z6218 u75 75),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u57 Z3021 57),(R Z7007 u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4921⟩,⟨⟨(R u20 Z975 20),(R Z5650 u96 96),(R u20 Z975 20),(R u20 Z975 20)⟩,⟨Z2186,Z6456,Z2186,Z2186⟩,⟨Z3382,Z7366,Z3382,Z3382⟩,Z5048⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5373,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u121 Z1265 121),(R Z5816 u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2541 121),Z6793,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3739,(R Z7627 u111 111),Z3739,Z3739⟩⟩,⟨⟨(R u76 Z583 76),(R Z5487 u127 127),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z6026 u119 119),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u126 Z2803 126),(R Z6898 u111 111),(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨(R Z4367 u127 127),(R (R (R Z7831 u99 99) u111 111) u119 119),(R Z4367 u127 127),(R Z4367 u127 127)⟩⟩,⟨⟨(R Z779 u12 12),(R Z5598 u96 96),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1834,Z6280,Z1834,Z1834⟩,⟨(R Z3095 u58 58),Z7086,(R Z3095 u58 58),(R Z3095 u58 58)⟩,Z4959⟩,⟨⟨(R u20 Z992 20),(R (R Z5679 u100 100) u127 127),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R (R (R Z2241 u75 75) u99 99) u111 111),(R Z6528 u116 116),(R (R (R Z2241 u75 75) u99 99) u111 111),(R (R (R Z2241 u75 75) u99 99) u111 111)⟩,⟨Z3456,(R Z7462 u101 101),Z3456,Z3456⟩,Z5216⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z5411 u127 127),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1325,Z5844,Z1325,Z1325⟩,⟨(R Z2607 u116 116),(R Z6815 u111 111),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3805,Z7693,Z3805,Z3805⟩⟩,⟨⟨Z599,(R Z5508 u127 127),Z599,Z599⟩,⟨Z1557,(R Z6078 u101 101),Z1557,Z1557⟩,⟨(R Z2850 u39 39),Z6942,(R Z2850 u39 39),(R Z2850 u39 39)⟩,(R Z4471 u100 100)⟩,⟨⟨Z864,(R (R Z5616 u96 96) u127 127),Z864,Z864⟩,⟨(R u104 (R u103 Z2059 103) 104),(R Z6342 u116 116),(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,⟨(R u126 Z3207 126),(R (R Z7170 u111 111) u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R Z4986 u96 96)⟩,⟨⟨(R (R Z1073 u69 69) u87 87),(R (R Z5706 u100 100) u127 127),(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨(R u76 Z2272 76),(R Z6600 u119 119),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3531,(R Z7506 u101 101),Z3531,Z3531⟩,(R Z5245 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5310,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1116,Z5766,Z1116,Z1116⟩,⟨(R u126 Z2382 126),Z6713,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3620,(R Z7562 u116 116),Z3620,Z3620⟩⟩,⟨⟨(R u65 Z418 65),(R Z5434 u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1376,Z5869,Z1376,Z1376⟩,⟨(R (R (R Z2664 u99 99) u116 116) u119 119),(R Z6853 u111 111),(R (R (R Z2664 u99 99) u116 116) u119 119),(R (R (R Z2664 u99 99) u116 116) u119 119)⟩,⟨Z3866,(R (R Z7752 u99 99) u116 116),Z3866,Z3866⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5557,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1726,(R Z6162 u116 116),Z1726,Z1726⟩,⟨(R u121 Z2959 121),Z6978,(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4651⟩,⟨⟨(R u20 Z924 20),(R Z5638 u96 96),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z2151,Z6404,Z2151,Z2151⟩,⟨Z3324,(R (R Z7263 u75 75) u116 116),Z3324,Z3324⟩,Z5024⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5346 u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1182,(R Z5795 u127 127),Z1182,Z1182⟩,⟨Z2454,(R Z6760 u75 75),Z2454,Z2454⟩,⟨Z3708,(R Z7598 u99 99),Z3708,Z3708⟩⟩,⟨⟨(R u76 Z479 76),Z5462,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1407,Z5990,Z1407,Z1407⟩,⟨(R u20 Z2685 20),Z6885,(R u20 Z2685 20),(R u20 Z2685 20)⟩,⟨Z4243,(R (R Z7796 u116 116) u119 119),Z4243,Z4243⟩⟩,⟨⟨(R u7 Z710 7),(R Z5586 u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1787 u39 39),Z6234,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u57 Z3031 57),(R (R Z7034 u111 111) u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4933⟩,⟨⟨(R u20 Z979 20),(R (R Z5662 u100 100) u127 127),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z2193,(R Z6472 u101 101),Z2193,Z2193⟩,⟨Z3388,(R Z7409 u116 116),Z3388,Z3388⟩,Z5054⟩⟩,⟨⟨⟨(R (R (R (R Z190 u67 67) u72 72) u84 84) u100 100),Z5382,(R (R (R (R Z190 u67 67) u72 72) u84 84) u100 100),(R (R (R (R Z190 u67 67) u72 72) u84 84) u100 100)⟩,⟨(R u121 Z1274 121),(R Z5827 u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2550 121),Z6798,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3763,(R (R Z7632 u116 116) u119 119),Z3763,Z3763⟩⟩,⟨⟨(R u76 Z587 76),Z5491,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1496,Z6040,Z1496,Z1496⟩,⟨(R u126 Z2812 126),(R Z6904 u75 75),(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z4411,(R (R (R Z7842 u101 101) u116 116) u119 119),Z4411,Z4411⟩⟩,⟨⟨Z811,(R Z5602 u96 96),Z811,Z811⟩,⟨Z1879,(R Z6292 u119 119),Z1879,Z1879⟩,⟨(R Z3120 u128 128),Z7097,(R Z3120 u128 128),(R Z3120 u128 128)⟩,(R Z4966 u96 96)⟩,⟨⟨Z1023,(R Z5687 u100 100),Z1023,Z1023⟩,⟨Z2245,(R Z6542 u99 99),Z2245,Z2245⟩,⟨Z3471,(R (R Z7488 u116 116) u119 119),Z3471,Z3471⟩,(R Z5222 u96 96)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z5417 u127 127),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1336,(R Z5851 u127 127),Z1336,Z1336⟩,⟨(R Z2612 u116 116),(R Z6827 u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3818,(R Z7704 u119 119),Z3818,Z3818⟩⟩,⟨⟨Z623,(R Z5513 u96 96),Z623,Z623⟩,⟨(R (R (R Z1600 u79 79) u87 87) u96 96),(R Z6094 u116 116),(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R (R Z1600 u79 79) u87 87) u96 96)⟩,⟨(R (R (R Z2926 u116 116) u119 119) u128 128),Z6950,(R (R (R Z2926 u116 116) u119 119) u128 128),(R (R (R Z2926 u116 116) u119 119) u128 128)⟩,Z4523⟩,⟨⟨(R u20 Z878 20),(R Z5620 u96 96),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨Z2083,Z6354,Z2083,Z2083⟩,⟨(R u64 Z3219 64),(R Z7202 u75 75),(R u64 Z3219 64),(R u64 Z3219 64)⟩,(R (R Z4990 u96 96) u127 127)⟩,⟨⟨Z1077,(R Z5716 u127 127),Z1077,Z1077⟩,⟨Z2280,(R Z6622 u116 116),Z2280,Z2280⟩,⟨Z3550,(R Z7515 u99 99),Z3550,Z3550⟩,Z5263⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5320,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1126,(R Z5773 u127 127),Z1126,Z1126⟩,⟨(R u126 Z2390 126),Z6719,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3647,Z7579,Z3647,Z3647⟩⟩,⟨⟨(R Z436 u75 75),(R Z5438 u96 96),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨(R Z1390 u75 75),Z5954,(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨Z2669,Z6859,Z2669,Z2669⟩,⟨Z4059,(R (R Z7768 u116 116) u119 119),Z4059,Z4059⟩⟩,⟨⟨Z682,Z5562,Z682,Z682⟩,⟨Z1746,(R Z6174 u75 75),Z1746,Z1746⟩,⟨(R u121 Z2963 121),Z6988,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4683⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R (R Z5642 u96 96) u127 127),(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6422 u99 99),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3341,(R (R Z7288 u75 75) u116 116),Z3341,Z3341⟩,Z5034⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5350 u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1206,(R Z5801 u127 127),Z1206,Z1206⟩,⟨(R u104 Z2498 104),Z6779,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3716,(R Z7609 u111 111),Z3716,Z3716⟩⟩,⟨⟨Z483,(R Z5472 u127 127),Z483,Z483⟩,⟨Z1424,(R Z6002 u99 99),Z1424,Z1424⟩,⟨(R (R Z2741 u54 54) u61 61),Z6889,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z4271,(R (R Z7806 u101 101) u116 116),Z4271,Z4271⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5590 u96 96) u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1820,Z6244,Z1820,Z1820⟩,⟨(R u121 Z3046 121),Z7060,(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4943⟩,⟨⟨(R u20 Z983 20),(R Z5667 u100 100),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z2204,(R Z6488 u116 116),Z2204,Z2204⟩,⟨Z3424,(R Z7420 u111 111),Z3424,Z3424⟩,(R Z5195 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5390,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1280 121),Z5833,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2576,(R Z6804 u116 116),Z2576,Z2576⟩,⟨Z3780,(R Z7641 u116 116),Z3780,Z3780⟩⟩,⟨⟨(R u76 Z591 76),Z5497,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u126 Z1533 126),Z6050,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u126 Z2818 126),Z6923,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4441 u96 96)⟩,⟨⟨(R u65 Z840 65),(R (R Z5607 u96 96) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z6310,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7105 u116 116),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,Z4977⟩,⟨⟨Z1047,(R Z5693 u100 100),Z1047,Z1047⟩,⟨Z2253,(R Z6562 u116 116),Z2253,Z2253⟩,⟨Z3512,(R Z7494 u99 99),Z3512,Z3512⟩,(R Z5237 u96 96)⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u39 39),Z5422,(R (R u7 Z317 7) u39 39),(R (R u7 Z317 7) u39 39)⟩,⟨Z1340,Z5855,Z1340,Z1340⟩,⟨Z2620,Z6835,Z2620,Z2620⟩,⟨Z3833,Z7733,Z3833,Z3833⟩⟩,⟨⟨Z644,(R Z5517 u96 96),Z644,Z644⟩,⟨(R (R (R Z1605 u79 79) u87 87) u127 127),Z6106,(R (R (R Z1605 u79 79) u87 87) u127 127),(R (R (R Z1605 u79 79) u87 87) u127 127)⟩,⟨(R u57 Z2947 57),Z6955,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4543⟩,⟨⟨Z897,(R (R Z5624 u96 96) u127 127),Z897,Z897⟩,⟨(R u57 Z2097 57),Z6366,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u64 (R u62 Z3265 62) 64),(R Z7206 u75 75),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩,(R Z5000 u100 100)⟩,⟨⟨(R Z1097 u30 30),Z5738,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z2289 u100 100),(R (R Z6644 u99 99) u111 111),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3568,Z7523,Z3568,Z3568⟩,Z5290⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z5327 u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1137 7),(R Z5782 u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2396,(R Z6729 u116 116),Z2396,Z2396⟩,⟨Z3661,Z7588,Z3661,Z3661⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z5442 u96 96) u127 127),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1394,Z5968,Z1394,Z1394⟩,⟨(R u20 Z2675 20),(R (R Z6866 u99 99) u111 111),(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z4107,(R Z7778 u99 99),Z4107,Z4107⟩⟩,⟨⟨Z689,(R Z5576 u127 127),Z689,Z689⟩,⟨Z1758,(R Z6188 u75 75),Z1758,Z1758⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6999 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4715⟩,⟨⟨(R u20 Z971 20),(R (R Z5646 u96 96) u127 127),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z2177,(R Z6440 u111 111),Z2177,Z2177⟩,⟨Z3359,(R Z7300 u99 99),Z3359,Z3359⟩,Z5042⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5357 u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1235,Z5809,Z1235,Z1235⟩,⟨(R u57 Z2512 57),Z6785,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3733,(R (R Z7616 u99 99) u116 116),Z3733,Z3733⟩⟩,⟨⟨(R Z514 u12 12),(R Z5480 u127 127),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1447,Z6016,Z1447,Z1447⟩,⟨(R (R Z2766 u101 101) u119 119),Z6893,(R (R Z2766 u101 101) u119 119),(R (R Z2766 u101 101) u119 119)⟩,⟨(R Z4311 u127 127),(R (R (R Z7822 u99 99) u101 101) u119 119),(R Z4311 u127 127),(R Z4311 u127 127)⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5594 u96 96) u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1827,Z6260,Z1827,Z1827⟩,⟨(R u121 Z3059 121),Z7074,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4953 u96 96)⟩,⟨⟨(R u20 Z987 20),(R Z5673 u100 100),(R u20 Z987 20),(R u20 Z987 20)⟩,⟨(R (R (R Z2237 u75 75) u99 99) u111 111),(R Z6508 u99 99),(R (R (R Z2237 u75 75) u99 99) u111 111),(R (R (R Z2237 u75 75) u99 99) u111 111)⟩,⟨Z3443,(R Z7446 u99 99),Z3443,Z3443⟩,Z5206⟩⟩,⟨⟨⟨Z269,(R Z5402 u127 127),Z269,Z269⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5837 u127 127),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6809,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3786,(R (R Z7685 u111 111) u116 116),Z3786,Z3786⟩⟩,⟨⟨(R u76 (R Z595 u75 75) 76),Z5504,(R u76 (R Z595 u75 75) 76),(R u76 (R Z595 u75 75) 76)⟩,⟨(R u126 Z1545 126),Z6062,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2836,Z6928,Z2836,Z2836⟩,(R Z4455 u96 96)⟩,⟨⟨(R u65 Z851 65),(R Z5612 u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u104 Z1961 104),(R Z6322 u99 99),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u126 Z3199 126),(R Z7143 u116 116),(R u126 Z3199 126),(R u126 Z3199 126)⟩,(R Z4982 u96 96)⟩,⟨⟨Z1058,(R Z5700 u100 100),Z1058,Z1058⟩,⟨(R Z2265 u12 12),Z6586,(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z3521,(R Z7500 u119 119),Z3521,Z3521⟩,(R Z5241 u96 96)⟩⟩,⟨⟨⟨(R u7 Z339 7),Z5426,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1349,Z5860,Z1349,Z1349⟩,⟨Z2635,(R Z6841 u99 99),Z2635,Z2635⟩,⟨Z3841,(R Z7741 u99 99),Z3841,Z3841⟩⟩,⟨⟨(R Z650 u69 69),(R Z5524 u100 100),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u1 Z1666 1),Z6114,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2951 121),Z6962,(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4575⟩,⟨⟨Z909,(R Z5630 u96 96),Z909,Z909⟩,⟨(R u121 Z2119 121),(R Z6376 u99 99),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u64 (R u62 Z3275 62) 64),(R (R Z7220 u75 75) u99 99),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩,Z5007⟩,⟨⟨(R (R Z1102 u30 30) u54 54),(R Z5746 u127 127),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z6664 u101 101) u111 111),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3574,Z7531,Z3574,Z3574⟩,Z5298⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z5306 u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1109,Z5755,Z1109,Z1109⟩,⟨(R (R Z2347 u101 101) u111 111),(R (R Z6704 u111 111) u116 116),(R (R Z2347 u101 101) u111 111),(R (R Z2347 u101 101) u111 111)⟩,⟨Z3594,(R (R Z7550 u99 99) u116 116),Z3594,Z3594⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z5431 u96 96) u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1369,Z5866,Z1369,Z1369⟩,⟨(R (R Z2661 u116 116) u119 119),Z6848,(R (R Z2661 u116 116) u119 119),(R (R Z2661 u116 116) u119 119)⟩,⟨Z3862,(R (R Z7748 u99 99) u101 101),Z3862,Z3862⟩⟩,⟨⟨Z657,Z5549,Z657,Z657⟩,⟨Z1712,Z6134,Z1712,Z1712⟩,⟨(R u121 Z2956 121),(R Z6970 u119 119),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4635⟩,⟨⟨(R Z914 u84 84),(R Z5635 u96 96),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u121 Z2128 121),(R Z6394 u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u64 (R u62 Z3280 62) 64),(R (R Z7258 u75 75) u99 99),(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩,(R Z5020 u127 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5343 u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1146 7),Z5791,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2417,(R Z6746 u116 116),Z2417,Z2417⟩,⟨Z3677,(R Z7594 u111 111),Z3677,Z3677⟩⟩,⟨⟨Z473,Z5455,Z473,Z473⟩,⟨Z1401,Z5980,Z1401,Z1401⟩,⟨(R u20 Z2681 20),(R (R Z6881 u111 111) u116 116),(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z4211,(R Z7791 u111 111),Z4211,Z4211⟩⟩,⟨⟨Z703,(R Z5583 u127 127),Z703,Z703⟩,⟨Z1763,(R (R Z6224 u75 75) u111 111),Z1763,Z1763⟩,⟨(R u57 Z3022 57),(R Z7010 u101 101),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4927⟩,⟨⟨(R u20 Z976 20),(R (R Z5651 u96 96) u127 127),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z2187,Z6460,Z2187,Z2187⟩,⟨Z3384,(R Z7367 u111 111),Z3384,Z3384⟩,Z5049⟩⟩,⟨⟨⟨Z141,Z5375,Z141,Z141⟩,⟨(R u121 Z1268 121),Z5818,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2542 121),Z6794,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3741,(R Z7628 u116 116),Z3741,Z3741⟩⟩,⟨⟨(R u76 Z584 76),Z5488,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z6028 u119 119),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u126 Z2806 126),(R Z6899 u116 116),(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨(R Z4371 u96 96),(R (R (R Z7832 u99 99) u116 116) u119 119),(R Z4371 u96 96),(R Z4371 u96 96)⟩⟩,⟨⟨(R Z780 u12 12),(R Z5599 u96 96),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1838,(R Z6284 u111 111),Z1838,Z1838⟩,⟨Z3107,(R Z7092 u111 111),Z3107,Z3107⟩,Z4960⟩,⟨⟨(R u20 Z994 20),(R Z5680 u100 100),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z2242,(R Z6532 u119 119),Z2242,Z2242⟩,⟨Z3458,(R Z7466 u116 116),Z3458,Z3458⟩,Z5217⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z5413,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1326,(R Z5846 u127 127),Z1326,Z1326⟩,⟨(R Z2608 u116 116),(R Z6816 u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3806,(R Z7695 u116 116),Z3806,Z3806⟩⟩,⟨⟨Z606,(R (R Z5509 u96 96) u100 100),Z606,Z606⟩,⟨Z1560,(R Z6080 u101 101),Z1560,Z1560⟩,⟨Z2878,(R Z6944 u116 116),Z2878,Z2878⟩,(R Z4499 u100 100)⟩,⟨⟨(R u20 Z866 20),(R Z5617 u96 96),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨(R u104 (R u103 Z2064 103) 104),(R Z6348 u119 119),(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,⟨(R u126 Z3208 126),(R Z7179 u75 75),(R u126 Z3208 126),(R u126 Z3208 126)⟩,(R Z4987 u96 96)⟩,⟨⟨(R Z1074 u69 69),(R (R Z5707 u100 100) u127 127),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z2274,(R Z6602 u99 99),Z2274,Z2274⟩,⟨Z3533,Z7508,Z3533,Z3533⟩,(R (R Z5246 u96 96) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5311 u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1123,(R Z5767 u127 127),Z1123,Z1123⟩,⟨(R u126 Z2384 126),(R Z6714 u75 75),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3642,(R (R Z7564 u111 111) u116 116),Z3642,Z3642⟩⟩,⟨⟨(R u65 Z421 65),(R Z5435 u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1385,(R Z5870 u127 127),Z1385,Z1385⟩,⟨(R (R Z2665 u99 99) u119 119),(R Z6854 u116 116),(R (R Z2665 u99 99) u119 119),(R (R Z2665 u99 99) u119 119)⟩,⟨Z3868,(R (R Z7753 u99 99) u119 119),Z3868,Z3868⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5558 u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1729,(R Z6168 u119 119),Z1729,Z1729⟩,⟨(R u121 Z2960 121),(R Z6980 u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4659⟩,⟨⟨(R u20 Z926 20),(R Z5639 u96 96),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6408,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3326,(R (R Z7274 u75 75) u99 99),Z3326,Z3326⟩,Z5026⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5347 u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u20 Z1193 20),Z5796,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2461,(R (R Z6761 u75 75) u111 111),Z2461,Z2461⟩,⟨Z3712,(R Z7602 u111 111),Z3712,Z3712⟩⟩,⟨⟨(R u76 Z480 76),(R Z5463 u127 127),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u20 Z1409 20),Z5992,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u20 Z2686 20),Z6886,(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨(R Z4251 u127 127),(R Z7799 u99 99),(R Z4251 u127 127),(R Z4251 u127 127)⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5587 u96 96) u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1788 u39 39),Z6236,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u57 Z3032 57),(R (R Z7036 u116 116) u119 119),(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4935⟩,⟨⟨(R u20 Z980 20),(R Z5663 u100 100),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2194,Z6478,Z2194,Z2194⟩,⟨Z3413,Z7412,Z3413,Z3413⟩,(R Z5055 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5383,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 Z1276 121),Z5828,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2551 121),(R Z6799 u99 99),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3775,Z7634,Z3775,Z3775⟩⟩,⟨⟨(R u76 Z588 76),Z5492,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1497,Z6044,Z1497,Z1497⟩,⟨(R u126 Z2813 126),(R Z6905 u75 75),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨(R Z4419 u127 127),(R (R Z7849 u111 111) u116 116),(R Z4419 u127 127),(R Z4419 u127 127)⟩⟩,⟨⟨(R u1 Z814 1),(R Z5603 u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1897 u39 39),Z6294,(R Z1897 u39 39),(R Z1897 u39 39)⟩,⟨(R Z3121 u116 116),Z7098,(R Z3121 u116 116),(R Z3121 u116 116)⟩,Z4968⟩,⟨⟨Z1032,(R Z5688 u100 100),Z1032,Z1032⟩,⟨Z2247,(R Z6548 u101 101),Z2247,Z2247⟩,⟨Z3472,Z7490,Z3472,Z3472⟩,Z5233⟩⟩,⟨⟨⟨(R u7 Z303 7),(R Z5418 u96 96),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1337,(R Z5852 u127 127),Z1337,Z1337⟩,⟨Z2613,Z6829,Z2613,Z2613⟩,⟨Z3823,(R Z7709 u111 111),Z3823,Z3823⟩⟩,⟨⟨Z625,(R Z5514 u96 96),Z625,Z625⟩,⟨(R (R (R Z1602 u79 79) u96 96) u127 127),(R Z6098 u119 119),(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R (R Z1602 u79 79) u96 96) u127 127)⟩,⟨(R u57 Z2941 57),Z6951,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4527⟩,⟨⟨(R u20 Z879 20),(R Z5621 u96 96),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R u57 Z2086 57),Z6356,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u64 Z3220 64),(R Z7203 u75 75),(R u64 Z3220 64),(R u64 Z3220 64)⟩,(R Z4992 u100 100)⟩,⟨⟨Z1079,(R Z5724 u127 127),Z1079,Z1079⟩,⟨(R u76 Z2281 76),(R Z6626 u119 119),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3563,Z7518,Z3563,Z3563⟩,Z5266⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5321,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1127,Z5774,Z1127,Z1127⟩,⟨(R u126 Z2391 126),Z6720,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3649,(R Z7581 u99 99),Z3649,Z3649⟩⟩,⟨⟨Z440,(R Z5439 u96 96),Z440,Z440⟩,⟨(R Z1391 u75 75),Z5956,(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R u20 Z2670 20),(R Z6860 u111 111),(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z4067,(R Z7769 u99 99),Z4067,Z4067⟩⟩,⟨⟨Z683,Z5564,Z683,Z683⟩,⟨Z1755,(R Z6176 u75 75),Z1755,Z1755⟩,⟨(R u121 Z2964 121),(R Z6990 u116 116),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4691 u127 127)⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R Z5643 u96 96),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨Z2164,(R Z6424 u99 99),Z2164,Z2164⟩,⟨Z3351,(R (R (R Z7290 u75 75) u111 111) u116 116),Z3351,Z3351⟩,(R Z5035 u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5351 u96 96) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R (R Z1229 u72 72) u84 84) u87 87) u96 96),Z5803,(R (R (R (R Z1229 u72 72) u84 84) u87 87) u96 96),(R (R (R (R Z1229 u72 72) u84 84) u87 87) u96 96)⟩,⟨(R (R Z2503 u111 111) u128 128),Z6780,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,⟨Z3719,(R (R Z7612 u99 99) u101 101),Z3719,Z3719⟩⟩,⟨⟨Z484,Z5474,Z484,Z484⟩,⟨(R u76 Z1430 76),(R Z6004 u99 99),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6890,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z4291,(R Z7813 u116 116),Z4291,Z4291⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5591 u96 96) u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1821,Z6248,Z1821,Z1821⟩,⟨(R u121 Z3047 121),(R Z7061 u99 99),(R u121 Z3047 121),(R u121 Z3047 121)⟩,Z4946⟩,⟨⟨(R u20 Z984 20),(R Z5670 u100 100),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z2207,(R Z6492 u119 119),Z2207,Z2207⟩,⟨Z3425,(R Z7421 u116 116),Z3425,Z3425⟩,(R Z5196 u100 100)⟩⟩,⟨⟨⟨Z247,(R Z5396 u127 127),Z247,Z247⟩,⟨Z1282,(R Z5834 u127 127),Z1282,Z1282⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6805 u119 119),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3782,Z7652,Z3782,Z3782⟩⟩,⟨⟨(R u76 Z592 76),(R Z5498 u127 127),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u126 Z1535 126),Z6052,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2826,Z6924,Z2826,Z2826⟩,(R Z4443 u96 96)⟩,⟨⟨(R u65 Z843 65),(R Z5608 u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z6314,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7126 u116 116),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,(R Z4978 u127 127)⟩,⟨⟨Z1049,(R Z5695 u100 100),Z1049,Z1049⟩,⟨Z2254,Z6570,Z2254,Z2254⟩,⟨Z3515,Z7497,Z3515,Z3515⟩,(R Z5238 u96 96)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z5423,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1341,(R Z5856 u127 127),Z1341,Z1341⟩,⟨Z2623,(R Z6837 u116 116),Z2623,Z2623⟩,⟨Z3835,(R Z7734 u99 99),Z3835,Z3835⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R Z5518 u96 96),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z1611,Z6108,Z1611,Z1611⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6957 u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4547⟩,⟨⟨Z899,(R Z5625 u96 96),Z899,Z899⟩,⟨(R u121 Z2112 121),Z6368,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u64 (R u62 Z3266 62) 64),(R (R Z7213 u75 75) u116 116),(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩,Z5002⟩,⟨⟨(R (R Z1098 u30 30) u54 54),Z5741,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2295,(R (R Z6646 u99 99) u116 116),Z2295,Z2295⟩,⟨Z3569,(R Z7524 u99 99),Z3569,Z3569⟩,Z5293⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z5339 u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1139 7),Z5784,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2402,Z6735,Z2402,Z2402⟩,⟨Z3663,Z7589,Z3663,Z3663⟩⟩,⟨⟨(R u76 Z467 76),(R Z5447 u100 100),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1395,Z5970,Z1395,Z1395⟩,⟨(R u20 Z2676 20),(R (R Z6867 u99 99) u116 116),(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z4111,(R (R Z7779 u99 99) u111 111),Z4111,Z4111⟩⟩,⟨⟨Z699,Z5577,Z699,Z699⟩,⟨(R Z1759 u100 100),(R Z6194 u75 75),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7001,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R Z4719 u127 127)⟩,⟨⟨(R u20 Z972 20),(R Z5647 u96 96),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z2180,(R Z6446 u119 119),Z2180,Z2180⟩,⟨Z3372,Z7303,Z3372,Z3372⟩,Z5045⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5361 u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u57 Z1239 57),(R Z5810 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2518 57),(R Z6786 u99 99),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3735,(R Z7619 u101 101),Z3735,Z3735⟩⟩,⟨⟨(R Z515 u12 12),Z5481,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1461,(R Z6018 u111 111),Z1461,Z1461⟩,⟨(R (R Z2769 u101 101) u119 119),(R Z6894 u99 99),(R (R Z2769 u101 101) u119 119),(R (R Z2769 u101 101) u119 119)⟩,⟨(R Z4319 u96 96),(R (R Z7828 u99 99) u116 116),(R Z4319 u96 96),(R Z4319 u96 96)⟩⟩,⟨⟨Z758,(R (R Z5595 u96 96) u100 100),Z758,Z758⟩,⟨Z1828,(R Z6268 u99 99),Z1828,Z1828⟩,⟨(R u121 Z3060 121),(R Z7075 u99 99),(R u121 Z3060 121),(R u121 Z3060 121)⟩,Z4955⟩,⟨⟨(R u20 Z988 20),(R Z5674 u100 100),(R u20 Z988 20),(R u20 Z988 20)⟩,⟨(R (R Z2238 u75 75) u111 111),(R Z6512 u101 101),(R (R Z2238 u75 75) u111 111),(R (R Z2238 u75 75) u111 111)⟩,⟨Z3445,(R Z7451 u116 116),Z3445,Z3445⟩,(R Z5207 u127 127)⟩⟩,⟨⟨⟨Z270,Z5405,Z270,Z270⟩,⟨(R Z1312 u58 58),Z5838,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6810,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3789,Z7688,Z3789,Z3789⟩⟩,⟨⟨(R u76 (R Z596 u75 75) 76),(R Z5505 u127 127),(R u76 (R Z596 u75 75) 76),(R u76 (R Z596 u75 75) 76)⟩,⟨(R u126 Z1546 126),Z6068,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2838,Z6937,Z2838,Z2838⟩,(R Z4459 u96 96)⟩,⟨⟨(R u65 Z853 65),(R Z5613 u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u104 Z1962 104),(R Z6328 u101 101),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u126 Z3204 126),(R Z7146 u101 101),(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R Z4983 u96 96)⟩,⟨⟨Z1067,(R (R Z5701 u100 100) u127 127),Z1067,Z1067⟩,⟨(R Z2267 u12 12),(R Z6592 u111 111),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3522,Z7503,Z3522,Z3522⟩,(R Z5242 u96 96)⟩⟩,⟨⟨⟨(R u7 Z340 7),Z5427,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1355,(R Z5861 u127 127),Z1355,Z1355⟩,⟨Z2637,(R Z6842 u101 101),Z2637,Z2637⟩,⟨Z3854,(R Z7742 u101 101),Z3854,Z3854⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R Z5528 u100 100),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨(R u1 Z1672 1),Z6118,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2952 121),(R Z6964 u99 99),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4579⟩,⟨⟨Z910,(R (R Z5631 u96 96) u127 127),Z910,Z910⟩,⟨(R u121 Z2121 121),(R Z6378 u101 101),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u64 (R u62 Z3276 62) 64),(R Z7223 u75 75),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩,Z5010⟩,⟨⟨Z1103,Z5748,Z1103,Z1103⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z6666 u101 101) u116 116),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3579,Z7535,Z3579,Z3579⟩,Z5300⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z5308,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1113,Z5759,Z1113,Z1113⟩,⟨(R u126 Z2377 126),(R (R Z6708 u111 111) u119 119),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3595,(R (R Z7554 u101 101) u111 111),Z3595,Z3595⟩⟩,⟨⟨(R u1 Z398 1),(R Z5432 u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1372,(R Z5867 u127 127),Z1372,Z1372⟩,⟨(R (R (R Z2662 u99 99) u116 116) u119 119),(R Z6849 u99 99),(R (R (R Z2662 u99 99) u116 116) u119 119),(R (R (R Z2662 u99 99) u116 116) u119 119)⟩,⟨Z3863,(R Z7750 u99 99),Z3863,Z3863⟩⟩,⟨⟨Z663,(R Z5550 u127 127),Z663,Z663⟩,⟨Z1723,(R Z6146 u101 101),Z1723,Z1723⟩,⟨(R u121 Z2957 121),(R Z6975 u99 99),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4639⟩,⟨⟨(R Z916 u84 84),(R Z5636 u96 96),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z2131,(R Z6398 u119 119),Z2131,Z2131⟩,⟨Z3319,(R Z7261 u75 75),Z3319,Z3319⟩,Z5022⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5344 u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1148 7),Z5792,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2425 u39 39),(R Z6755 u75 75),(R Z2425 u39 39),(R Z2425 u39 39)⟩,⟨Z3679,(R Z7595 u116 116),Z3679,Z3679⟩⟩,⟨⟨Z476,Z5458,Z476,Z476⟩,⟨(R u20 Z1403 20),Z5984,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u20 Z2682 20),(R (R Z6883 u116 116) u119 119),(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨Z4231,(R Z7792 u116 116),Z4231,Z4231⟩⟩,⟨⟨Z704,Z5584,Z704,Z704⟩,⟨(R Z1764 u100 100),(R (R Z6226 u75 75) u116 116),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u57 Z3029 57),(R (R Z7020 u99 99) u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4928⟩,⟨⟨(R u20 Z977 20),(R (R Z5652 u96 96) u127 127),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z2188,Z6462,Z2188,Z2188⟩,⟨Z3385,(R Z7368 u116 116),Z3385,Z3385⟩,(R Z5050 u127 127)⟩⟩,⟨⟨⟨(R u20 Z160 20),Z5380,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u121 Z1270 121),Z5821,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2544 121),Z6795,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3754,(R (R Z7630 u111 111) u116 116),Z3754,Z3754⟩⟩,⟨⟨(R u76 Z585 76),Z5489,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1487,Z6030,Z1487,Z1487⟩,⟨(R u126 Z2807 126),(R Z6900 u119 119),(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z4399,(R (R Z7837 u101 101) u111 111),Z4399,Z4399⟩⟩,⟨⟨(R u76 Z797 76),(R Z5600 u96 96),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1842,(R Z6286 u116 116),Z1842,Z1842⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z7093 u116 116),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩,Z4964⟩,⟨⟨(R u20 Z995 20),(R Z5682 u100 100),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z2243,Z6536,Z2243,Z2243⟩,⟨Z3469,(R (R Z7472 u99 99) u116 116),Z3469,Z3469⟩,Z5220⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R Z5414 u127 127),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1328,(R Z5849 u127 127),Z1328,Z1328⟩,⟨(R Z2610 u116 116),(R Z6817 u119 119),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3808,Z7701,Z3808,Z3808⟩⟩,⟨⟨Z609,(R Z5511 u96 96),Z609,Z609⟩,⟨Z1566,Z6086,Z1566,Z1566⟩,⟨(R u64 Z2887 64),Z6946,(R u64 Z2887 64),(R u64 Z2887 64)⟩,(R Z4503 u100 100)⟩,⟨⟨(R u20 Z875 20),(R Z5618 u96 96),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R u104 Z2070 104),Z6350,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u126 Z3209 126),(R (R Z7185 u75 75) u111 111),(R u126 Z3209 126),(R u126 Z3209 126)⟩,(R Z4988 u96 96)⟩,⟨⟨(R (R Z1075 u69 69) u87 87),Z5712,(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨(R u76 Z2275 76),Z6614,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3534,(R Z7510 u116 116),Z3534,Z3534⟩,(R Z5256 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5312 u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1124,Z5768,Z1124,Z1124⟩,⟨(R u126 Z2386 126),Z6717,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3644,(R (R Z7566 u116 116) u119 119),Z3644,Z3644⟩⟩,⟨⟨(R u65 Z422 65),(R Z5436 u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1388 u75 75),(R Z5871 u127 127),(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨Z2667,(R Z6855 u119 119),Z2667,Z2667⟩,⟨Z3875,(R Z7764 u116 116),Z3875,Z3875⟩⟩,⟨⟨Z679,Z5559,Z679,Z679⟩,⟨Z1743,(R Z6170 u75 75),Z1743,Z1743⟩,⟨(R u121 Z2961 121),Z6983,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4671 u127 127)⟩,⟨⟨Z943,(R Z5640 u96 96),Z943,Z943⟩,⟨(R (R Z2159 u46 46) u58 58),Z6410,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3337,(R (R (R Z7276 u75 75) u99 99) u116 116),Z3337,Z3337⟩,Z5027⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5348 u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z1195 20),Z5797,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R u64 Z2464 64),(R (R Z6762 u75 75) u116 116),(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3713,(R Z7603 u116 116),Z3713,Z3713⟩⟩,⟨⟨(R u76 Z481 76),Z5467,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u20 Z1412 20),Z5996,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨Z2735,Z6887,Z2735,Z2735⟩,⟨Z4259,(R (R Z7801 u99 99) u116 116),Z4259,Z4259⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5588 u96 96) u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1790 u39 39),Z6240,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u57 Z3033 57),(R (R Z7051 u75 75) u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4936 u127 127)⟩,⟨⟨(R u20 Z981 20),(R Z5665 u100 100),(R u20 Z981 20),(R u20 Z981 20)⟩,⟨Z2196,(R Z6484 u111 111),Z2196,Z2196⟩,⟨Z3415,Z7413,Z3415,Z3415⟩,(R Z5056 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5388,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1277 121),Z5830,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2560,Z6802,Z2560,Z2560⟩,⟨Z3776,(R Z7636 u99 99),Z3776,Z3776⟩⟩,⟨⟨(R u76 Z589 76),(R Z5493 u127 127),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1498,Z6046,Z1498,Z1498⟩,⟨(R u126 Z2815 126),(R Z6906 u75 75),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨(R Z4431 u96 96),(R (R Z7851 u116 116) u119 119),(R Z4431 u96 96),(R Z4431 u96 96)⟩⟩,⟨⟨(R u1 Z817 1),(R Z5605 u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1924,Z6298,Z1924,Z1924⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z7100 u99 99),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩,Z4971⟩,⟨⟨Z1044,(R Z5691 u100 100),Z1044,Z1044⟩,⟨Z2248,Z6554,Z2248,Z2248⟩,⟨Z3501,Z7491,Z3501,Z3501⟩,(R Z5234 u127 127)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z5419 u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1338,Z5853,Z1338,Z1338⟩,⟨Z2616,Z6830,Z2616,Z2616⟩,⟨Z3824,(R (R Z7716 u99 99) u116 116),Z3824,Z3824⟩⟩,⟨⟨Z631,(R Z5515 u96 96),Z631,Z631⟩,⟨(R (R (R (R Z1603 u79 79) u87 87) u96 96) u127 127),(R Z6100 u119 119),(R (R (R (R Z1603 u79 79) u87 87) u96 96) u127 127),(R (R (R (R Z1603 u79 79) u87 87) u96 96) u127 127)⟩,⟨(R u57 Z2945 57),(R Z6952 u99 99),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4531⟩,⟨⟨Z882,(R Z5622 u96 96),Z882,Z882⟩,⟨(R u57 Z2089 57),Z6358,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u64 Z3221 64),(R Z7204 u75 75),(R u64 Z3221 64),(R u64 Z3221 64)⟩,(R Z4995 u100 100)⟩,⟨⟨Z1082,Z5730,Z1082,Z1082⟩,⟨(R u76 Z2284 76),(R (R Z6632 u99 99) u101 101),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3564,(R Z7520 u116 116),Z3564,Z3564⟩,Z5275⟩⟩⟩,⟨⟨⟨⟨Z35,Z5325,Z35,Z35⟩,⟨Z1128,Z5777,Z1128,Z1128⟩,⟨(R u126 Z2393 126),Z6722,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3651,Z7584,Z3651,Z3651⟩⟩,⟨⟨Z459,(R Z5440 u96 96),Z459,Z459⟩,⟨(R Z1392 u75 75),Z5958,(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨Z2672,(R Z6861 u116 116),Z2672,Z2672⟩,⟨(R Z4071 u96 96),Z7772,(R Z4071 u96 96),(R Z4071 u96 96)⟩⟩,⟨⟨Z685,(R Z5565 u127 127),Z685,Z685⟩,⟨Z1756,(R Z6178 u75 75),Z1756,Z1756⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6992,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4707 u127 127)⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5644 u96 96),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z2171,(R Z6428 u101 101),Z2171,Z2171⟩,⟨Z3353,Z7298,Z3353,Z3353⟩,Z5037⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5353 u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R (R Z1233 u72 72) u84 84) u87 87) u96 96),Z5805,(R (R (R (R Z1233 u72 72) u84 84) u87 87) u96 96),(R (R (R (R Z1233 u72 72) u84 84) u87 87) u96 96)⟩,⟨Z2507,Z6782,Z2507,Z2507⟩,⟨Z3725,(R Z7614 u99 99),Z3725,Z3725⟩⟩,⟨⟨Z486,Z5477,Z486,Z486⟩,⟨(R u76 Z1436 76),(R Z6008 u101 101),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6891,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z4299,(R (R Z7817 u116 116) u119 119),Z4299,Z4299⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5592 u96 96) u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1822,Z6252,Z1822,Z1822⟩,⟨(R u121 Z3048 121),Z7064,(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4948⟩,⟨⟨(R u20 Z985 20),(R (R Z5671 u100 100) u127 127),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z2210,Z6500,Z2210,Z2210⟩,⟨Z3427,(R Z7442 u116 116),Z3427,Z3427⟩,Z5203⟩⟩,⟨⟨⟨Z267,Z5399,Z267,Z267⟩,⟨Z1288,Z5835,Z1288,Z1288⟩,⟨(R (R Z2582 u54 54) u58 58),Z6807,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3783,(R Z7665 u116 116),Z3783,Z3783⟩⟩,⟨⟨(R u76 (R Z593 u75 75) 76),Z5501,(R u76 (R Z593 u75 75) 76),(R u76 (R Z593 u75 75) 76)⟩,⟨(R u126 Z1536 126),Z6056,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2827,(R Z6925 u99 99),Z2827,Z2827⟩,(R Z4447 u96 96)⟩,⟨⟨(R u65 Z845 65),(R Z5610 u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6316,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 Z3197 126),(R Z7135 u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R (R Z4979 u96 96) u100 100)⟩,⟨⟨Z1054,(R Z5696 u100 100),Z1054,Z1054⟩,⟨Z2256,(R Z6576 u99 99),Z2256,Z2256⟩,⟨Z3517,(R Z7498 u111 111),Z3517,Z3517⟩,(R Z5239 u96 96)⟩⟩,⟨⟨⟨(R u7 Z336 7),Z5424,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1346,Z5857,Z1346,Z1346⟩,⟨Z2632,Z6839,Z2632,Z2632⟩,⟨Z3837,Z7737,Z3837,Z3837⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R Z5519 u96 96),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨Z1614,Z6110,Z1614,Z1614⟩,⟨(R u121 Z2949 121),Z6960,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4551 u127 127)⟩,⟨⟨Z907,(R Z5627 u96 96),Z907,Z907⟩,⟨(R u121 Z2115 121),Z6370,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u64 (R u62 Z3267 62) 64),(R Z7217 u75 75),(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩,Z5003⟩,⟨⟨(R (R Z1100 u30 30) u54 54),(R Z5742 u127 127),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2310,(R (R Z6650 u99 99) u119 119),Z2310,Z2310⟩,⟨Z3570,(R Z7529 u116 116),Z3570,Z3570⟩,Z5296⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z5340 u96 96) u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1141 7),(R Z5787 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2404,Z6737,Z2404,Z2404⟩,⟨Z3672,(R Z7590 u99 99),Z3672,Z3672⟩⟩,⟨⟨(R u76 Z469 76),(R Z5451 u100 100),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u20 Z1396 20),Z5972,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2678,(R (R Z6872 u101 101) u116 116),Z2678,Z2678⟩,⟨(R Z4119 u127 127),(R (R Z7780 u99 99) u116 116),(R Z4119 u127 127),(R Z4119 u127 127)⟩⟩,⟨⟨Z700,Z5579,Z700,Z700⟩,⟨(R Z1760 u100 100),(R Z6200 u75 75),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u57 Z3019 57),(R Z7002 u99 99),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4727 u127 127)⟩,⟨⟨(R u20 Z973 20),(R Z5648 u96 96),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2183,(R Z6448 u119 119),Z2183,Z2183⟩,⟨Z3373,Z7354,Z3373,Z3373⟩,(R Z5046 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5362 u100 100) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u57 Z1242 57),(R Z5813 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2535 121),(R Z6790 u111 111),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3737,(R (R Z7621 u101 101) u116 116),Z3737,Z3737⟩⟩,⟨⟨(R Z518 u12 12),Z5484,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z6020 u111 111),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2770 u101 101),(R Z6895 u101 101),(R Z2770 u101 101),(R Z2770 u101 101)⟩,⟨Z4331,(R (R Z7829 u99 99) u119 119),Z4331,Z4331⟩⟩,⟨⟨Z774,(R (R Z5596 u96 96) u100 100),Z774,Z774⟩,⟨Z1832,(R Z6272 u101 101),Z1832,Z1832⟩,⟨(R Z3069 u127 127),Z7078,(R Z3069 u127 127),(R Z3069 u127 127)⟩,Z4956⟩,⟨⟨(R u20 Z989 20),(R Z5675 u100 100),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R (R Z2239 u75 75) u99 99),(R Z6524 u111 111),(R (R Z2239 u75 75) u99 99),(R (R Z2239 u75 75) u99 99)⟩,⟨Z3451,(R Z7459 u116 116),Z3451,Z3451⟩,Z5208⟩⟩,⟨⟨⟨Z290,Z5406,Z290,Z290⟩,⟨(R (R Z1313 u30 30) u58 58),Z5841,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2596,(R Z6811 u99 99),Z2596,Z2596⟩,⟨Z3792,Z7689,Z3792,Z3792⟩⟩,⟨⟨(R u76 (R Z597 u75 75) 76),Z5506,(R u76 (R Z597 u75 75) 76),(R u76 (R Z597 u75 75) 76)⟩,⟨Z1553,Z6070,Z1553,Z1553⟩,⟨Z2843,Z6938,Z2843,Z2843⟩,(R Z4463 u96 96)⟩,⟨⟨(R u65 Z854 65),(R Z5614 u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u104 Z1963 104),Z6334,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u126 Z3205 126),(R Z7150 u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R Z4984 u96 96)⟩,⟨⟨(R (R Z1070 u69 69) u87 87),(R (R Z5704 u100 100) u127 127),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨Z2269,(R Z6594 u116 116),Z2269,Z2269⟩,⟨Z3527,Z7504,Z3527,Z3527⟩,(R Z5243 u96 96)⟩⟩,⟨⟨⟨(R u7 Z342 7),Z5428,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1358,(R Z5862 u127 127),Z1358,Z1358⟩,⟨Z2638,Z6844,Z2638,Z2638⟩,⟨Z3858,Z7744,Z3858,Z3858⟩⟩,⟨⟨Z652,(R (R Z5531 u100 100) u127 127),Z652,Z652⟩,⟨(R u65 Z1694 65),Z6122,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2953 121),(R Z6965 u101 101),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4587 u127 127)⟩,⟨⟨(R Z911 u84 84),(R Z5632 u96 96),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u121 Z2123 121),(R Z6380 u101 101),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u64 (R u62 Z3277 62) 64),(R (R Z7225 u75 75) u116 116),(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩,Z5012⟩,⟨⟨Z1105,(R Z5751 u127 127),Z1105,Z1105⟩,⟨(R (R Z2342 u101 101) u111 111),(R (R Z6668 u101 101) u116 116),(R (R Z2342 u101 101) u111 111),(R (R Z2342 u101 101) u111 111)⟩,⟨Z3589,(R Z7537 u116 116),Z3589,Z3589⟩,Z5301⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21541 ok21541)
