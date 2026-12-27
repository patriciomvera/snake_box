import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib
namespace Q7.Orbit033355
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
def fstPort (b : Bool) : Nat := if b then 0 else 62
def sndPort (b : Bool) : Nat := if b then 48 else 14
def common (b : Bool) : List Nat := if b then [16,32] else [30,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [54,58,60,63]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [6,10,12,15]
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
    (degree : ∀ p ∈ [0,62,14,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit033355
namespace Q7.Orbit033355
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

end Q7.Orbit033355
namespace Cert033355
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
end Cert033355
namespace Cert033355
open Q7.Orbit033355
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,62,14,48]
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
  if b then [7,11,13,19,21,22,25,26,28,31,35,37,38,41,42,44,47,55,59,61]
  else [3,5,9,17,18,20,23,24,27,29,33,34,36,39,40,43,45,51,53,57]
def which (s t x : Nat) := if x = 16 ∨ x = 30 then s else t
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
end Cert033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 62 14 48 = [0,3,3,3,5,5] := by decide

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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,62,14,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit033355
open Q7.Orbit033355 Cert033355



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
private def s16391 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 981897974504915022) (lf 90117) (lf 90117)) (lf 1941677) (lf 7852630117) (lf 3473729)) (node (node (lf 9887652990688889487364) (lf 15570108511) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 680003) (lf 139104396091621) (lf 3539321)) (node (node (lf 1499287) (lf 14093533204) (lf 1499287) (lf 1499287)) (lf 1513262256791076880) (lf 66528440393833) (lf 123155772080156)) (node (node (lf 2214830097) (lf 15570108496) (lf 2214830097) (lf 2214830097)) (lf 120410684874907) (lf 1958079) (lf 138550143057966))) (node (node (node (lf 4630618117) (lf 9150593984532266614870) (lf 4630618117) (lf 4630618117)) (lf 31339772698647) (lf 15638257831) (lf 3260747)) (node (node (lf 5301739535) (lf 972888576562495562) (lf 5301739535) (lf 5301739535)) (lf 1035945575865442498) (lf 16175194287) (lf 12885450816)) (node (node (lf 6107389979) (lf 11140530214) (lf 6107389979) (lf 6107389979)) (lf 51132995624981) (lf 136905708339416) (lf 7084333443002902364200)) (node (node (lf 352291) (lf 1062977062656868408) (lf 352291) (lf 352291)) (lf 68725718556701) (lf 17249050817) (lf 105565599039546))) (node (node (node (lf 13355835527) (lf 122604942393356) (lf 13355835527) (lf 13355835527)) (lf 1581243) (lf 136905372803301) (lf 3359067)) (node (node (lf 44531361882121) (lf 76974940848136) (lf 44531361882121) (lf 44531361882121)) (lf 15906463941) (lf 1153054011731837160) (lf 783705505637187600)) (node (node (lf 85837127537679366701088780) (lf 458802) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 103367511432038939215151126) (lf 68727732084845) (lf 136350717116456)) (node (lf 1035927981128999046) (lf 1843423) (lf 3326217) (lf 1080969471202066496))) (node (node (node (lf 1138699) (lf 14966636582) (lf 1138699) (lf 1138699)) (lf 516155) (lf 15906726059) (lf 3211625)) (node (node (lf 3422724115) (lf 9395699724) (lf 3422724115) (lf 3422724115)) (lf 44535523139655) (lf 13724936101522781798484) (lf 963849490866536464)) (node (node (lf 188431) (lf 15838576696) (lf 188431) (lf 188431)) (lf 12691900407449987498068) (lf 1007727) (lf 136350985551916)) (node (lf 102816082649227) (lf 876647) (lf 3162407) (lf 16912449620)))) (node (node (node (node (lf 1106053) (lf 8265105228598277226574) (lf 1106053) (lf 1106053)) (lf 131403384971407) (lf 15638241477) (lf 3178821)) (node (node (lf 10537246859) (lf 950367) (lf 10537246859) (lf 10537246859)) (lf 1728707) (lf 16175177901) (lf 3391869)) (node (node (lf 14429905047) (lf 15838576660) (lf 14429905047) (lf 14429905047)) (lf 102158438020456222141603906) (lf 66528305946681) (lf 927827290783072284)) (node (node (lf 6509830161) (lf 120960775323736) (lf 6509830161) (lf 6509830161)) (lf 9224371956933029609626) (lf 8658067569) (lf 864791189650931766))) (node (node (node (lf 13221568645) (lf 9150666047623862812768) (lf 13221568645) (lf 13221568645)) (lf 135252682399910) (lf 16577781927) (lf 3178833)) (node (node (lf 11745239183) (lf 122610042732624) (lf 11745239183) (lf 11745239183)) (lf 8486466157489704943750) (lf 16040911023) (lf 16912449603)) (node (node (lf 14698127515) (lf 118758396592166) (lf 14698127515) (lf 14698127515)) (lf 51133264076869) (lf 8389615675) (lf 100066832859176)) (node (node (lf 1876137) (lf 945863681672626244) (lf 1876137) (lf 1876137)) (lf 123709890977949) (lf 17248952545) (lf 138550948364346))) (node (node (node (lf 1122313) (lf 1564692) (lf 1122313) (lf 1122313)) (lf 1532077) (lf 1080992019110461608) (lf 3277149)) (node (node (lf 10035389081661512728588) (lf 9126969352) (lf 10035389081661512728588) (lf 10035389081661512728588)) (lf 15906463885) (lf 140753663525096) (lf 105562780467216)) (node (node (lf 10478164982626875768844) (lf 14764703794) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 135804116164807) (lf 14020088513050675347548) (lf 1134999473396285480)) (node (lf 57728185999399) (lf 1843297) (lf 3457297) (lf 13825114190))) (node (node (node (lf 9597722763) (lf 1564728) (lf 9597722763) (lf 9597722763)) (lf 1564859) (lf 15772246187) (lf 3285391)) (node (node (lf 115459056910483) (lf 120955675049996) (lf 115459056910483) (lf 115459056910483)) (lf 131405532717255) (lf 8121147479) (lf 92369446043676)) (node (node (lf 1319055) (lf 13153992772) (lf 1319055) (lf 1319055)) (lf 16711885015) (lf 2105595) (lf 1008900880974118956)) (node (lf 1053944578930204810) (lf 1925349) (lf 3359023) (lf 136353804124246)))) (node (node (node (node (lf 1138823) (lf 1080983764853276756) (lf 1138823) (lf 1138823)) (lf 1071961176664227982) (lf 1876165) (lf 3293509)) (node (node (lf 11611021453) (lf 972885278027612228) (lf 11611021453) (lf 11611021453)) (lf 11953940565910645915652) (lf 9298240007368016167084) (lf 3539325)) (node (node (lf 14496825494) (lf 7785086996) (lf 14496825494) (lf 14496825494)) (lf 1089990970954113218) (lf 113643491687329514818043960) (lf 1008892084881096732)) (node (node (lf 15100813469) (lf 14764900444) (lf 15100813469) (lf 15100813469)) (lf 68725987057755) (lf 8658034785) (lf 123157516910646))) (node (node (node (lf 2617319431) (lf 74773166194696) (lf 2617319431) (lf 2617319431)) (lf 35737953558569) (lf 66528037642343) (lf 3195219)) (node (node (lf 11745222791) (lf 1062964968028889170) (lf 11745222791) (lf 11745222791)) (lf 12175328513094792527882) (lf 62129722695761) (lf 85771570872336)) (node (node (lf 14698111115) (lf 11141021734) (lf 14698111115) (lf 14698111115)) (lf 64327403610133) (lf 16980599019) (lf 8264979106917989695528)) (node (lf 30239724216359) (lf 15101304989) (lf 3187075) (lf 117660629778496))) (node (node (node (lf 1188972292462395396) (lf 111057050353684) (lf 1188972292462395396) (lf 1188972292462395396)) (lf 1581213) (lf 1925227) (lf 3440993)) (node (node (lf 88520417976457) (lf 107761266884616) (lf 88520417976457) (lf 88520417976457)) (lf 15906611341) (lf 7852679219) (lf 9664364560)) (node (node (lf 14832378013) (lf 13153894456) (lf 14832378013) (lf 14832378013)) (lf 9076798002144061571222) (lf 17249050861) (lf 105564659515436)) (node (lf 15637749927) (lf 106390194929471084095471648) (lf 3277077) (lf 131955220676686))) (node (node (node (lf 11476787339) (lf 13288333382) (lf 11476787339) (lf 11476787339)) (lf 1441187619047669792) (lf 62129722662957) (lf 3506545)) (node (node (lf 1243039678521843730) (lf 11140382740) (lf 1243039678521843730) (lf 1243039678521843730)) (lf 1071978770998050958) (lf 16712130775) (lf 105563585773596)) (node (node (lf 1269903) (lf 127556503011396) (lf 1269903) (lf 1269903)) (lf 67626072694859) (lf 2105535) (lf 9298140892434703007788)) (node (lf 164933992292364) (lf 1990887) (lf 3309875) (lf 136354072559706)))) (node (node (node (node (lf 872488965) (lf 1135030259721961556) (lf 872488965) (lf 872488965)) (lf 11289920813158002606098) (lf 6912794663) (lf 3227975)) (node (node (lf 1171471) (lf 909835982755938374) (lf 1171471) (lf 1171471)) (lf 12027736550504854511682) (lf 7449731119) (lf 3539327)) (node (node (lf 1946378251) (lf 990907372917112852) (lf 1946378251) (lf 1946378251)) (lf 8929206034056095482002) (lf 141303956185305) (lf 9298140883638609985564)) (node (node (lf 12953329809) (lf 945863679390810168) (lf 12953329809) (lf 12953329809)) (lf 68725718605853) (lf 8657838145) (lf 927841584434233398))) (node (node (node (lf 9597689991) (lf 990866691188293640) (lf 9597689991) (lf 9597689991)) (lf 1531963) (lf 13282196222757368004648) (lf 3178841)) (node (node (lf 1187857) (lf 1062968266563772504) (lf 1187857) (lf 1187857)) (lf 13893197963) (lf 13577380161132323209296) (lf 8264898028930557345808)) (node (node (lf 15944730714125) (lf 111062083518506) (lf 15944730714125) (lf 15944730714125)) (lf 64327135043605) (lf 16846250203) (lf 11274977320)) (node (lf 127005875314855) (lf 794719) (lf 3318163) (lf 136352327729216))) (node (node (node (lf 9731907717) (lf 127550328922132) (lf 9731907717) (lf 9731907717)) (lf 2072749) (lf 7181262891) (lf 3539297)) (node (node (lf 87970662170760) (lf 9127755784) (lf 87970662170760) (lf 87970662170760)) (lf 129757137682572) (lf 137455464243410) (lf 131951059927056)) (node (node (lf 270351) (lf 14093533240) (lf 270351) (lf 270351)) (lf 53332287348821) (lf 1056891) (lf 117659287601196)) (node (lf 1400875) (lf 9445746397716005191840) (lf 3490077) (lf 14630469716))) (node (node (node (lf 13624500363) (lf 14093639762) (lf 13624500363) (lf 13624500363)) (lf 140750441922720) (lf 139104396091627) (lf 3309941)) (node (node (lf 1237015) (lf 13153894420) (lf 1237015) (lf 1237015)) (lf 53331750412305) (lf 16577781975) (lf 113260167282716)) (node (node (lf 1564815) (lf 13288505414) (lf 1564815) (lf 1564815)) (lf 121510733439179) (lf 2023663) (lf 864786791604420654)) (node (lf 11611234445) (lf 1876069) (lf 3350935) (lf 138553498501216))))) (node (node (node (node (node (lf 155653) (lf 1008919572671791182) (lf 155653) (lf 155653)) (lf 15906218125) (lf 7315693637) (lf 3506497)) (node (node (lf 9887652997285959254020) (lf 15571083368) (lf 9887652997285959254020) (lf 9887652997285959254020)) (lf 1614019) (lf 16175177957) (lf 3187075)) (node (node (lf 1761431) (lf 14496235540) (lf 1761431) (lf 1761431)) (lf 1513271053890756624) (lf 70926621122617) (lf 131951865233436)) (node (node (lf 4362346525) (lf 15838576720) (lf 4362346525) (lf 4362346525)) (lf 9224371956933029675210) (lf 9445859000902036996286) (lf 1008901980485746734))) (node (node (node (lf 4630683653) (lf 9298167937122211463254) (lf 4630683653) (lf 4630683653)) (lf 93696104730989123407757334) (lf 16040911047) (lf 3293515)) (node (node (lf 5301985295) (lf 990902975072010314) (lf 5301985295) (lf 5301985295)) (lf 963883583311200390) (lf 16040943823) (lf 688163)) (node (node (lf 10537361555) (lf 107763280150566) (lf 10537361555) (lf 10537361555)) (lf 64327135158341) (lf 1153058410315186392) (lf 95668786282536)) (node (node (lf 417827) (lf 1062957271447371844) (lf 417827) (lf 417827)) (lf 12839492374438441861204) (lf 17249018097) (lf 123157785346106))) (node (node (node (lf 11208417415) (lf 972854491702034444) (lf 11208417415) (lf 11208417415)) (lf 12953542829) (lf 136904835899561) (lf 3391835)) (node (node (lf 44532435656717) (lf 630578717978099720) (lf 44532435656717) (lf 44532435656717)) (lf 13624713357) (lf 132507124990184) (lf 100065222246416)) (node (node (lf 10478164982626875818004) (lf 13153894450) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 119311441748167) (lf 68727329366109) (lf 138549740404776)) (node (lf 1035927981531652230) (lf 1827035) (lf 3326221) (lf 1116998268757901376))) (node (node (node (lf 2885787659) (lf 990885382885965866) (lf 2885787659) (lf 2885787659)) (lf 516151) (lf 16040943819) (lf 3309929)) (node (node (lf 5570207763) (lf 107761535320076) (lf 5570207763) (lf 5570207763)) (lf 61028331806795) (lf 13724936103172250566740) (lf 981863889644453904)) (node (node (lf 86441664369572614215221262) (lf 950328) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (lf 1549304248956297300) (lf 974959) (lf 138550008840236)) (node (lf 837765199746654346) (lf 942183) (lf 3162411) (lf 119861129461846)))) (node (node (node (node (lf 1138821) (lf 981902372551442516) (lf 1138821) (lf 1138821)) (lf 855780147877691534) (lf 1908965) (lf 3195205)) (node (node (lf 95117487743109) (lf 1826932) (lf 95117487743109) (lf 95117487743109)) (lf 1459221260487139394) (lf 16980484325) (lf 3416479)) (node (node (lf 14563860617) (lf 950292) (lf 14563860617) (lf 14563860617)) (lf 133605361377491) (lf 66527500640313) (lf 8043708243428550230044)) (node (node (lf 6510092321) (lf 127557845188696) (lf 6510092321) (lf 6510092321)) (lf 9224371956382669815962) (lf 8658067553) (lf 113261912113206))) (node (node (node (lf 1155205) (lf 9298240000213807661152) (lf 1155205) (lf 1155205)) (lf 135252682399894) (lf 15503777959) (lf 3211601)) (node (node (lf 13892722831) (lf 14966227024) (lf 13892722831) (lf 13892722831)) (lf 1663051) (lf 16040714415) (lf 117653516222499)) (node (node (lf 12550627475) (lf 120957419880486) (lf 12550627475) (lf 12550627475)) (lf 64327672078421) (lf 8255332411) (lf 819747496795750440)) (node (node (lf 1417349) (lf 990899677946413124) (lf 1417349) (lf 1417349)) (lf 16980353243) (lf 17248952513) (lf 1008908577555513402))) (node (node (node (lf 9740061023700435124228) (lf 1826836) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1532061) (lf 1117020816129425576) (lf 3318163)) (node (node (lf 10035389081661512728584) (lf 91268592222216) (lf 10035389081661512728584) (lf 10035389081661512728584)) (lf 15906611397) (lf 1990771) (lf 864770298930003984)) (node (node (lf 10537361549) (lf 15570108466) (lf 10537361549) (lf 10537361549)) (lf 118211661586583) (lf 14020102025498824900700) (lf 8265123222106065813544)) (node (lf 57727112241161) (lf 106390194929471084095537232) (lf 3490065) (lf 117661569302606))) (node (node (node (lf 10403029131) (lf 13154902084) (lf 10403029131) (lf 10403029131)) (lf 1564855) (lf 9224444023324234301610) (lf 3375473)) (node (node (lf 46731190509587) (lf 127552744914956) (lf 46731190509587) (lf 46731190509587)) (lf 113813078204559) (lf 8121147447) (lf 756690504942682140)) (node (node (lf 1564833) (lf 115461874925636) (lf 1564833) (lf 1564833)) (lf 16711950553) (lf 2105591) (lf 1080958476085788716)) (node (lf 1417261) (lf 1990885) (lf 3408175) (lf 138552827412566)))) (node (node (node (node (lf 1204359) (lf 1117012562409111636) (lf 1204359) (lf 1204359)) (lf 8781505959233624260750) (lf 1892455) (lf 3342661)) (node (node (lf 10537246853) (lf 990899676537126980) (lf 10537246853) (lf 10537246853)) (lf 11953940565910645915652) (lf 1957999) (lf 3359103)) (node (node (lf 14496743560) (lf 945863679390810132) (lf 14496743560) (lf 14496743560)) (lf 981902380672499858) (lf 113643749955258445145505848) (lf 1080949679992766492)) (node (node (lf 1319057) (lf 129757942218856) (lf 1319057) (lf 1319057)) (lf 53332555816989) (lf 8658034753) (lf 131953610063926))) (node (node (node (lf 4764803079) (lf 9127583752) (lf 4764803079) (lf 4764803079)) (lf 66524816023607) (lf 66528037642341) (lf 3227987)) (node (node (lf 13892706439) (lf 122609640308818) (lf 13892706439) (lf 13892706439)) (lf 12175328519691862294538) (lf 111225898279995991999184976) (lf 702640712344371216)) (node (node (lf 14698373275) (lf 11408916522) (lf 14698373275) (lf 14698373275)) (lf 64327672045637) (lf 16980599003) (lf 105564391079976)) (node (lf 56628540203047) (lf 139103322218653) (lf 3219847) (lf 119859653066816))) (node (node (node (lf 1188972292932182020) (lf 115455096930324) (lf 1188972292932182020) (lf 1188972292932182020)) (lf 2072769) (lf 8255283307) (lf 3473761)) (node (node (lf 720655664502898824) (lf 9127460872) (lf 720655664502898824) (lf 720655664502898824)) (lf 129757137682628) (lf 8255332435) (lf 117657408552976)) (node (node (lf 14832345229) (lf 13288128568) (lf 14832345229) (lf 14832345229)) (lf 9076798002144061472918) (lf 17249050845) (lf 864785692092792876)) (node (lf 128104447402121) (lf 106390194929471083827036192) (lf 3293461) (lf 136353267253326))) (node (node (node (lf 13624270987) (lf 14966898758) (lf 13624270987) (lf 13624270987)) (lf 1441222253865320504) (lf 68727060930605) (lf 3539313)) (node (node (lf 1243039678052057092) (lf 11408850964) (lf 1243039678052057092) (lf 1243039678052057092)) (lf 1071978770998018190) (lf 16712130743) (lf 864776895999770652)) (node (node (lf 1237135) (lf 129755526299716) (lf 1237135) (lf 1237135)) (lf 104576584825608357357961242) (lf 2056439) (lf 9298167914032467279916)) (node (lf 1417387) (lf 1990891) (lf 3424567) (lf 138553095848026)))) (node (node (node (node (lf 1409359877) (lf 1117024657037197396) (lf 1409359877) (lf 1409359877)) (lf 11289920815357025861650) (lf 16040927463) (lf 3162443)) (node (node (lf 1140973579) (lf 122608834707526) (lf 1140973579) (lf 1140973579)) (lf 12027736546106338197510) (lf 16175194347) (lf 12214255651)) (node (node (lf 3959660571) (lf 115456506216468) (lf 3959660571) (lf 3959660571)) (lf 64327403610195) (lf 1153058410315186392) (lf 8855446047466539712540)) (node (node (lf 15100813457) (lf 1062957271447273528) (lf 15100813457) (lf 15100813457)) (lf 68725987057749) (lf 17249050873) (lf 1008906378532257846))) (node (node (node (lf 11208302727) (lf 76972189450252) (lf 11208302727) (lf 11208302727)) (lf 11585104751532957909018) (lf 136905372803303) (lf 3211609)) (node (node (lf 9346855575561) (lf 1044956066809110620) (lf 9346855575561) (lf 9346855575561)) (lf 129207314800843) (lf 132507192107241) (lf 7084324422609508073488)) (node (node (lf 18143888187405) (lf 127554758180906) (lf 18143888187405) (lf 18143888187405)) (lf 48934106587207) (lf 16846250171) (lf 117659019165736)) (node (lf 819750800968704134) (lf 778331) (lf 3178761) (lf 138551351017536))) (node (node (node (lf 11342520453) (lf 129749620613140) (lf 11342520453) (lf 11342520453)) (lf 2072733) (lf 16040960235) (lf 3162467)) (node (node (lf 87970662154376) (lf 9395404812) (lf 87970662154376) (lf 87970662154376)) (lf 1062970471896088716) (lf 68727597867093) (lf 136349106503696)) (node (node (lf 778273) (lf 14496235576) (lf 778273) (lf 778273)) (lf 66526426882133) (lf 1056887) (lf 119858310889516)) (node (lf 32438747504683) (lf 1153045214564941984) (lf 3522845) (lf 15033172052))) (node (node (node (lf 1155085) (lf 14496292952) (lf 1155085) (lf 1155085)) (lf 565315) (lf 16175177963) (lf 3252619)) (node (node (lf 5838921751) (lf 13288128532) (lf 5838921751) (lf 5838921751)) (lf 62127843434513) (lf 16577781943) (lf 10469670940)) (node (node (lf 1826959) (lf 13556940874) (lf 1826959) (lf 1826959)) (lf 121510733439131) (lf 2023647) (lf 11677630510)) (node (lf 15906218155) (lf 7315726437) (lf 3375425) (lf 136355548954736))))) (node (node (node (node (node (lf 155655) (lf 1080977167783460942) (lf 155655) (lf 155655)) (lf 11142328850567594852366) (lf 7852564549) (lf 3522881)) (node (node (lf 95117487743115) (lf 15838576735) (lf 95117487743115) (lf 95117487743115)) (lf 1630403) (lf 16980517101) (lf 3219847)) (node (node (lf 12282159251) (lf 14764703764) (lf 12282159251) (lf 12282159251)) (lf 1728595) (lf 66528306077785) (lf 136349911810076)) (node (node (lf 6509830173) (lf 950352) (lf 6509830173) (lf 6509830173)) (lf 8191345281055680184474) (lf 2105473) (lf 102266795671606))) (node (node (node (lf 9463472261) (lf 8855446081551400173658) (lf 9463472261) (lf 9463472261)) (lf 93696104730988573316399126) (lf 16040911015) (lf 3359055)) (node (node (lf 9731956875) (lf 1062960569982378058) (lf 9731956875) (lf 9731956875)) (lf 1035941177349128326) (lf 16040943791) (lf 1597524)) (node (node (lf 10537361547) (lf 108862791794726) (lf 10537361547) (lf 10537361547)) (lf 46734814781461) (lf 140754200363224) (lf 7895990182247599030312)) (node (node (lf 1417385) (lf 107759924805700) (lf 1417385) (lf 1417385)) (lf 12839366271999406669852) (lf 17249018081) (lf 131953878499386))) (node (node (node (lf 13355901063) (lf 990868890211549196) (lf 13355901063) (lf 13355901063)) (lf 12953542813) (lf 136905372803241) (lf 3490139)) (node (node (lf 10035172900632860393480) (lf 7231754255613330292744) (lf 10035172900632860393480) (lf 10035172900632860393480)) (lf 15906611403) (lf 140753663541484) (lf 819734302656217104)) (node (node (lf 10478164982626875817996) (lf 655410) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 135804250415303) (lf 14020102025499227619420) (lf 1008898681950863400)) (node (lf 1384489) (lf 1827031) (lf 3375377) (lf 8265123235300205346880))) (node (node (node (lf 5033271307) (lf 1564722) (lf 5033271307) (lf 5033271307)) (lf 516143) (lf 16040943787) (lf 3178861)) (node (node (lf 14161207443) (lf 108861046964236) (lf 14161207443) (lf 14161207443)) (lf 100949364644900102929465358) (lf 2023543) (lf 1008885487811330064)) (node (node (lf 1319067) (lf 108864805060676) (lf 1319067) (lf 1319067)) (lf 136904298930391) (lf 909407) (lf 927836086876094508)) (node (lf 1053944579064430763) (lf 106994141370981130044981282) (lf 3391789) (lf 123159664394326)))) (node (node (node (node (lf 1204357) (lf 1008923970718318676) (lf 1204357) (lf 1204357)) (lf 1071961176664260774) (lf 15906676933) (lf 3227973)) (node (node (lf 9731940485) (lf 945863680263340100) (lf 9731940485) (lf 9731940485)) (lf 1459212463387459588) (lf 15906676909) (lf 3441021)) (node (node (lf 14563942537) (lf 107756703383572) (lf 14563942537) (lf 14563942537)) (lf 120410953375891) (lf 113643749955258445950943320) (lf 8265069172313467502620)) (node (node (lf 1319069) (lf 14496464984) (lf 1319069) (lf 1319069)) (lf 1810525) (lf 8658067521) (lf 12214501430))) (node (node (node (lf 1613957) (lf 9298276037806919712880) (lf 1613957) (lf 1613957)) (lf 1107989974220062870) (lf 9076870068535266164902) (lf 3244369)) (node (node (lf 11745222795) (lf 972892974609006674) (lf 11745222795) (lf 11745222795)) (lf 12175328519692063694914) (lf 1974385) (lf 131948912214051)) (node (node (lf 14698111123) (lf 127554489745446) (lf 14698111123) (lf 14698111123)) (lf 64327403610181) (lf 8255135803) (lf 102265856147496)) (node (node (lf 125355869667460) (lf 129750157590608) (lf 125355869667460) (lf 125355869667460)) (lf 14832853149) (lf 17248821441) (lf 113262583201856))) (node (node (node (lf 1188959098322862084) (lf 107758515421204) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 2072763) (lf 1117024664621465768) (lf 3375457)) (node (node (lf 10035389081661512712200) (lf 9127215112) (lf 10035389081661512712200) (lf 10035389081661512712200)) (lf 14832672909) (lf 8255348851) (lf 8265006115321614434320)) (node (node (lf 14832345243) (lf 15838576690) (lf 14832345243) (lf 14832345243)) (lf 9076798002144061571270) (lf 16980599021) (lf 95669054717996)) (node (lf 57728185999369) (lf 106389051217826615441096736) (lf 3522833) (lf 119860592590926))) (node (node (node (lf 11476770955) (lf 13154115652) (lf 11476770955) (lf 11476770955)) (lf 1564847) (lf 1941613) (lf 3457393)) (node (node (lf 46731190509573) (lf 9396191244) (lf 46731190509573) (lf 46731190509573)) (lf 1071978770998051014) (lf 16712130803) (lf 94568469331996)) (node (node (lf 1826977) (lf 118760409858116) (lf 1826977) (lf 1826977)) (lf 136354476007638) (lf 2105583) (lf 1135001672419541036)) (node (lf 59926403964941) (lf 1876163) (lf 3522863) (lf 123159932829786)))) (node (node (node (node (lf 1204363) (lf 1135026961187029076) (lf 1204363) (lf 1204363)) (lf 32439284424723) (lf 7047274567) (lf 3162439)) (node (node (lf 11611119757) (lf 1062957271447494724) (lf 11611119757) (lf 11611119757)) (lf 125357547602052) (lf 7584211023) (lf 3383707)) (node (node (lf 118757994446984) (lf 990899676335603732) (lf 118757994446984) (lf 118757994446984)) (lf 1089988771729391762) (lf 113643749955257345633878072) (lf 1134992876326518812)) (node (node (lf 1581217) (lf 15570206824) (lf 1581217) (lf 1581217)) (lf 68725718605909) (lf 8657969249) (lf 136351656640566))) (node (node (node (lf 2617434119) (lf 909801897895477256) (lf 2617434119) (lf 2617434119)) (lf 66524279136297) (lf 66528037642281) (lf 3277139)) (node (node (lf 13892968591) (lf 990910671653404760) (lf 13892968591) (lf 13892968591)) (lf 99740291233317385788735498) (lf 13577380161132323242088) (lf 7084306408210998558736)) (node (node (lf 8043618171440365453450) (lf 11408965674) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 51132995510293) (lf 16846315739) (lf 864783493069537320)) (node (lf 88859811120682653817520134) (lf 1135030266232520860) (lf 3227907) (lf 123158187999296))) (node (node (node (lf 9731907719) (lf 122609640030228) (lf 9731907719) (lf 9731907719)) (lf 16980123805) (lf 7315742795) (lf 3490145)) (node (node (lf 79724123619464) (lf 127552476479496) (lf 79724123619464) (lf 79724123619464)) (lf 120959836651660) (lf 16577880275) (lf 119856431841296)) (node (node (lf 990879889489084556) (lf 13556596792) (lf 990879889489084556) (lf 990879889489084556)) (lf 9076798001593970114710) (lf 16980484317) (lf 113261241024556)) (node (lf 15637749897) (lf 1153045214564942040) (lf 3326229) (lf 138552290541646))) (node (node (node (lf 11476885643) (lf 13556768842) (lf 11476885643) (lf 11476885643)) (lf 11806492703664705568800) (lf 13429734148749317144620) (lf 3178869)) (node (node (lf 10182981046450943836164) (lf 409620) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 8781650092016033906830) (lf 16577880279) (lf 8043645193033766928412)) (node (node (lf 1564823) (lf 13154287684) (lf 1564823) (lf 1564823)) (lf 104576584825608357357895706) (lf 2056431) (lf 100067235512366)) (node (lf 11611234445) (lf 1925315) (lf 3359035) (lf 131956428636256)))) (node (node (node (node (lf 4630585349) (lf 9150566962934502342742) (lf 4630585349) (lf 4630585349)) (lf 31339772796967) (lf 16577798375) (lf 3195211)) (node (node (lf 1140973575) (lf 1062958370959122502) (lf 1140973575) (lf 1140973575)) (lf 12027736550504384708614) (lf 16175194343) (lf 12214362166)) (node (node (lf 6107144219) (lf 120954064437268) (lf 6107144219) (lf 6107144219)) (lf 51132995625029) (lf 140754200477928) (lf 9298167905236374257692)) (node (node (lf 15101075617) (lf 107759924707384) (lf 15101075617) (lf 15101075617)) (lf 53332555767837) (lf 17249050865) (lf 1116992771199762486))) (node (node (node (lf 13355786375) (lf 9396019212) (lf 13355786375) (lf 13355786375)) (lf 11585104751532957843482) (lf 132506789404841) (lf 3227993)) (node (node (lf 44531361898509) (lf 1062970465587028060) (lf 44531361898509) (lf 44531361898509)) (lf 8634058124478159274122) (lf 141303419347177) (lf 94567664025616)) (node (node (lf 51129237020685) (lf 11409457194) (lf 51129237020685) (lf 51129237020685)) (lf 65426781003847) (lf 16846119099) (lf 123156577386536)) (node (lf 1035927981531660455) (lf 778327) (lf 3211529) (lf 981890277923520576))) (node (node (node (lf 11342585993) (lf 14966226964) (lf 11342585993) (lf 11342585993)) (lf 1135012671697289372) (lf 16846266603) (lf 3309923)) (node (node (lf 1204243) (lf 91268860657676) (lf 1204243) (lf 1204243)) (lf 129757137633420) (lf 13724936103172250681428) (lf 138548129792016)) (node (node (lf 221207) (lf 14764703800) (lf 221207) (lf 221207)) (lf 66526963769431) (lf 1056863) (lf 123156845821996)) (node (lf 90068884478223274941366282) (lf 1153045214564909216) (lf 3359007) (lf 16107044948))) (node (node (node (lf 15944059559941) (lf 14967079004) (lf 15944059559941) (lf 15944059559941)) (lf 581699) (lf 16980484331) (lf 3424633)) (node (node (lf 1237139) (lf 13556596756) (lf 1237139) (lf 1237139)) (lf 62128917192721) (lf 16577650871) (lf 117658213859356)) (node (node (lf 8191210140627507527822) (lf 14093533264) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 138003542139083) (lf 2023615) (lf 123156980039726)) (node (lf 130303739125901) (lf 7852597349) (lf 3408193) (lf 138554572243056))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1117005965339295822) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 11142328850567594819598) (lf 15906709733) (lf 3547567)) (node (node (lf 9731940491) (lf 1564788) (lf 9731940491) (lf 9731940491)) (lf 1663171) (lf 139104396091565) (lf 3375485)) (node (node (lf 12282159239) (lf 15570108436) (lf 12282159239) (lf 12282159239)) (lf 50033618231379) (lf 66528306077753) (lf 138548935098396)) (node (node (lf 4362346513) (lf 14093811794) (lf 4362346513) (lf 4362346513)) (lf 9224371956933029675162) (lf 8658067577) (lf 105565330604086))) (node (node (node (lf 1122437) (lf 9298167939321234718810) (lf 1122437) (lf 1122437)) (lf 104465886920854) (lf 16577781959) (lf 3457359)) (node (node (lf 9731956871) (lf 122609640030288) (lf 9731956871) (lf 9731956871)) (lf 1035945575395639430) (lf 16040911055) (lf 16912449571)) (node (node (lf 12550643867) (lf 11140726822) (lf 12550643867) (lf 12550643867)) (lf 64327135158293) (lf 8389615707) (lf 8264925063722461151272)) (node (node (lf 1384581) (lf 8117513256112264724548) (lf 1384581) (lf 1384581)) (lf 15101305051) (lf 17249018049) (lf 136351925076026))) (node (node (node (lf 13356032135) (lf 1062926485121916940) (lf 13356032135) (lf 13356032135)) (lf 16980123835) (lf 1117024664621465828) (lf 3539291)) (node (node (lf 10035389073414974177288) (lf 630578722407284744) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 14832722061) (lf 140753663541480) (lf 102264245534736)) (node (node (lf 10478164980977407000588) (lf 14496235570) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 119311441649815) (lf 14020102025499227553884) (lf 1116985074618368040)) (node (lf 31338833174537) (lf 1827023) (lf 3440913) (lf 8855446067257749012544))) (node (node (node (lf 5033517067) (lf 1826866) (lf 5033517067) (lf 5033517067)) (lf 1581247) (lf 16846250187) (lf 3244397)) (node (node (lf 14161240211) (lf 111060070252556) (lf 14161240211) (lf 14161240211)) (lf 100949364644900102929432590) (lf 8121147495) (lf 1116971880478834704)) (node (node (lf 1319063) (lf 111063828348996) (lf 1319063) (lf 1319063)) (lf 15101272279) (lf 115457138689183988937637950) (lf 981879282807242796)) (node (lf 1053937981860438154) (lf 1892581) (lf 3457325) (lf 131955757547606)))) (node (node (node (node (lf 1597573) (lf 1008926169741606996) (lf 1597573) (lf 1597573)) (lf 1071961176664260750) (lf 1941733) (lf 3260741)) (node (node (lf 10537279629) (lf 1004418178778546244) (lf 10537279629) (lf 10537279629)) (lf 1459221259480481796) (lf 16980484269) (lf 3506557)) (node (node (lf 10738647176) (lf 115454224302100) (lf 10738647176) (lf 10738647176)) (lf 133605361344659) (lf 113643749955258445950812216) (lf 981870486714220572)) (node (node (lf 12953329821) (lf 127558113624156) (lf 12953329821) (lf 12953329821)) (lf 53332555817045) (lf 8658034801) (lf 119858981978166))) (node (node (node (lf 1543577607) (lf 122609103093823) (lf 1543577607) (lf 1543577607)) (lf 1107989974220062870) (lf 1908841) (lf 3162451)) (node (node (lf 13892706443) (lf 1044950569250971730) (lf 13892706443) (lf 13892706443)) (lf 12175256455500754599946) (lf 62129856946281) (lf 1008923977362178134)) (node (node (lf 12550627467) (lf 129753513033766) (lf 12550627467) (lf 12550627467)) (lf 48933972254741) (lf 16980599027) (lf 837761895305265192)) (node (node (lf 1368103) (lf 990907374527807570) (lf 1368103) (lf 1368103)) (lf 16980386013) (lf 3162371) (lf 12885590080))) (node (node (node (lf 9740061023700435124228) (lf 122608700391444) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1581229) (lf 1117024664621449384) (lf 3408225)) (node (node (lf 79724190736521) (lf 9127264264) (lf 79724190736521) (lf 79724190736521)) (lf 15906414733) (lf 7852679251) (lf 113259361976336)) (node (node (lf 10805813389) (lf 950322) (lf 10805813389) (lf 10805813389)) (lf 8191327264458147414166) (lf 16980599005) (lf 100067101294636)) (node (lf 11342766217) (lf 106390194929471084095537184) (lf 3178773) (lf 123159127523406))) (node (node (node (lf 13624254603) (lf 14966882372) (lf 13624254603) (lf 13624254603)) (lf 1581121) (lf 62129722712109) (lf 3482023)) (node (node (lf 1243008891726479364) (lf 882782497342423052) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 999912930287337614) (lf 16712130791) (lf 100066027552796)) (node (node (lf 1269911) (lf 120959433146436) (lf 1269911) (lf 1269911)) (lf 67626206978123) (lf 2105567) (lf 8265123224305089069100)) (node (lf 1351139264859291660) (lf 1925351) (lf 3162419) (lf 131956025983066)))) (node (node (node (node (lf 873778601320824964) (lf 1080987063388209236) (lf 873778601320824964) (lf 873778601320824964)) (lf 63225878437907) (lf 7047274535) (lf 3211591)) (node (node (lf 6346382602072256233604) (lf 122608700784708) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 1630279) (lf 7584210991) (lf 3506559)) (node (node (lf 14496825480) (lf 107759924707348) (lf 14496825480) (lf 14496825480)) (lf 1089990970752647314) (lf 136905775456473) (lf 8265123215508996046876)) (node (node (lf 1843361) (lf 15838642284) (lf 1843361) (lf 1843361)) (lf 51133398294557) (lf 8657969217) (lf 138550679928886))) (node (node (node (lf 4765048839) (lf 972852292678778888) (lf 4765048839) (lf 4765048839)) (lf 66524816023593) (lf 13282160193960349040680) (lf 3424599)) (node (node (lf 7600842263877932630150) (lf 1044953867785855064) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 14698537163) (lf 13577380161132323242064) (lf 92368640737296)) (node (node (lf 1286173) (lf 107763548586026) (lf 1286173) (lf 1286173)) (lf 64327672045589) (lf 16846315707) (lf 113260972589096)) (node (lf 100617059377319) (lf 1826911) (lf 3285391) (lf 131954281152576))) (node (node (node (lf 11342520455) (lf 120952655151124) (lf 11342520455) (lf 11342520455)) (lf 1417373) (lf 7315742763) (lf 3514795)) (node (node (lf 87970662170764) (lf 129751499767816) (lf 87970662170764) (lf 87970662170764)) (lf 129755929673868) (lf 16846315731) (lf 123154966773776)) (node (node (lf 270363) (lf 655416) (lf 270363) (lf 270363)) (lf 1777753) (lf 1153060609606910172) (lf 11543412780)) (node (lf 127554691580040) (lf 1013431976714764448) (lf 3391773) (lf 14362001492))) (node (node (node (lf 13624369291) (lf 778320) (lf 13624369291) (lf 13624369291)) (lf 1441222253865320480) (lf 13429788191944845590572) (lf 3277173)) (node (node (lf 1243039678521843716) (lf 458772) (lf 1243039678521843716) (lf 1243039678521843716)) (lf 62128917192783) (lf 16577880247) (lf 8265006121918684200988)) (node (node (lf 1826967) (lf 120959567364166) (lf 1826967) (lf 1826967)) (lf 104576584825607806998102042) (lf 2056415) (lf 105564793733166)) (node (lf 15906218155) (lf 1089999768121016514) (lf 3391803) (lf 136354475212896)))) (node (node (node (node (lf 1409392645) (lf 9298140915524447191126) (lf 1409392645) (lf 1409392645)) (lf 31339772796951) (lf 15638257863) (lf 3244363)) (node (node (lf 3154255887) (lf 945866978798223434) (lf 3154255887) (lf 3154255887)) (lf 127008023109831) (lf 16175194319) (lf 12885426211)) (node (node (lf 3959644179) (lf 11140481062) (lf 3959644179) (lf 3959644179)) (lf 64327672045651) (lf 140754200477912) (lf 94569274638376)) (node (node (lf 319523) (lf 115456506216504) (lf 319523) (lf 319523)) (lf 68725987057693) (lf 17249050849) (lf 1135007169977679926))) (node (node (node (lf 11208351879) (lf 891789698409218060) (lf 11208351879) (lf 11208351879)) (lf 1126004372998013082) (lf 136904835915945) (lf 3277145)) (node (node (lf 44531361898505) (lf 630578715964833800) (lf 44531361898505) (lf 44531361898505)) (lf 14832722117) (lf 1153054011731837160) (lf 774698306382430224)) (node (node (lf 10477894764999764770828) (lf 882798990016839722) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 103367511432038939215151174) (lf 2072701) (lf 131952670539816)) (node (lf 1035923583082487942) (lf 778319) (lf 3293449) (lf 1008911876090396736))) (node (node (node (lf 756683911430455428) (lf 12819152934) (lf 756683911430455428) (lf 756683911430455428)) (lf 532543) (lf 15906726091) (lf 3178857)) (node (node (lf 1543675923) (lf 9395650572) (lf 1543675923) (lf 1543675923)) (lf 1695823) (lf 13724918087124272316500) (lf 927820693713305616)) (node (node (lf 221199) (lf 15570108472) (lf 221199) (lf 221199)) (lf 66526963769429) (lf 1007735) (lf 131952938975276)) (node (lf 90068884532266470469812234) (lf 942181) (lf 3490079) (lf 16643981396))) (node (node (node (lf 24740957921293) (lf 15570108479) (lf 24740957921293) (lf 24740957921293)) (lf 614467) (lf 15906726061) (lf 3449251)) (node (node (lf 1237127) (lf 655380) (lf 1237127) (lf 1237127)) (lf 1513271053890756686) (lf 2039929) (lf 119857237147676)) (node (node (lf 1318945) (lf 14496235600) (lf 1318945) (lf 1318945)) (lf 121510733373595) (lf 1958111) (lf 136351119769646)) (node (lf 1417357) (lf 7047258181) (lf 3440961) (lf 138555109113976))))))
set_option maxRecDepth 524288 in
private def p16391 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1a262448524820b09ac082468584f6275a254c26d09511a0e0d189a28cff09ec4fc467b8b22280233bc181136919be1e18a368cc70eec51a46578a62198a322c2651425181e12f89fa852709ec14943d184f627d2184c023140d08b60b5822c81eb008c07a420584ca08120efc1a103bd07760d081dc856b09fc15a429987720f4213ec27d05310a7613e829c8447098c11141b5833e06d2103c265040d0ac613f82b0844b098c112421b8346086a13ac25f04e909ce12f827284e3097c138428f84f60a3a145c27b05150a6e13e829a85030a04184437587760dd2172c3bf05c9181630386048bdb181c2f645cd8c0e17320b1c65702c5176632b85d88bf3195c32245cb8cae172a2e1c5f90b8517062fc85c08cdb19bc33646278cde189a2f3c66f0bcd18de33f86368cd31a2c34446438d16190a2fbc68b0bed179634585e48bbf1a542ef45b58d2a16d2320c6950c81189634a86248beb1a542fa465d8cd219da324c6690c9118fe334863e8c5b19ec316461f8cf6187a31dc6850c7518ae342862a87cb1a0c1f245af8d0616ba317c6830c5d159e34c85668cb71a5c2b345df8d26159a1f2c65b07c9177632e83e482c7177c0b145b58bba058a003c5b5000d16be2d780068477098411d423d84c208f21bbc3bb06ed0dce1dd8372867f0ef419f4341877a0d02173c3bf05cd0abe13f82ae856709fc15942ad84fe0ab21e7c3b9079d0f2e1dc83ca879b0ee41e64a0b831628f214ac1cf147109e61418294833b067413c49d3878a282a4d6c189135926c62cc89b0939b09ec4e9438384da2732106c26d0419084e136821285eb0f1c17a431987860e0a15ec28705790bbe1e382ee85db0f1c17642f3878e0bca114c26b045108be135822e86230a24188423f84d208fa189c28906310a9e1448312850b0a141534355878a0d521a9c3c506a50d461e28350844f09ac113422b84d608aa152c28505490a8614282a085470a14151431785120c5a1a6c3c506990d3e1e2834e87b30f041ec438b87860e2a1c3c3c3070d0e161e1838487130f0c1c443d787820f5a1eac3c107a90f6e1e083da85530a141544a21881e288250cc2891431275613589d494a3128426340d981b200fc0df4a4f937604422f9c67f0be5293625084c09497064c06c4a4989be0a44523c6110cf129160708a269487174c33c447988f212041fb42a9808e10ac1544a41816202b400b429184f60a42007c00f07da06b251fc26b09e604041154a3d877216641e74a3b873a288a51cc02714360f9c0d649a7864e269a51bc131014a05f22edc6070bb5288e0c58a22946b0484296830706e528ce0c9810e93d727ac0a043d387720f4a14ac029052928c6210844a945f127424d83f6945b09ac08082269457194433ec67f0cf9280e1dc8185073a0f3a4d7c411140526ae48e89ab064a26ba514c56b0ae6155a513c27b004603cc5028290944b25d44858325130d288e1dc8599079e279c13b4a218056080c0d64a1f82ca05bc0874a1d82da05dc0874a1b8076070250cc3c3078a0c4250bc429084a160a10cc1a3043119960c6810e8cc71674332431585120c52325c415006610e42dfc0510cc6192c2df497b850a107c152497992f225ec1708984942b10840de4a13813e081a508c46900f207a2108c26d042112a610684a5895212941fb428d84f60a3213cc5ad04f1283e46780c111c128362c485449417040c1a84a0980420a4e20182928c23192c30845d38c96174a503c27b027a274c07a8a058c2617562fc85d4940700b40d649b9885626e2500c35f079d27fe24b8265013e08124fec0a901ad27ee2c68274935b0ee42ca82fd07a1269613d8403051d268e268833101c203cc10c85ef81b6173a1eec5ad07b9036e34185ee81ab036c0b480d487bb0f040ce83dc822f045c4d184051359045e20084031349044e0898167022d27e600e828f009a16f62de860a93ef102c0d649b184be26c24fac01d051d0416082822a93d300ac0d649e584be16544f289e90bf617a634a85e893e7193c2ebc68b0bad045608181148cd719ac31249f18a6214bc1fb49ef84ce169c13c49ed84ce09e24f5c15f019127a624b81b1040d0bc61e380b505e1279e30186558cae19524f2c263046226c24f1c2690a76199624d858288ef0f94332847681eb0ce407080f48b7b1a142de452589421312290c5250ad614824f0c59d0aad277e1f286658cca1a0c32d49dd88aa11d24edc195022127660c6811093af0a3c23b86678c1a19ec33345b78b6e19dc27049d589fa0424115461b8c361a0c30449d3880a008c19c829293a312f425d85828ba319a42e849cf893e1312116c16902ce08442bc822c939b128410849cb80da025a4e1c3c107b9132628b85190b05130e261856d099119d62f786830ce902fe05f89c285e312ac178420f84da083a4e4c3c709560bd24e3c101021d27161e382f09387006c47f466b8d2a19aa30ac6830c3516c62d886148bc71a0c2f146178c2e1872330c10302f918d62db86348c4710e42d9c5b30cc1185e2d98616841709b410545b98b72188a2f0c6830bc127061418294937f03344dec6530b9319bc2e44105820e041400b49bb81fe03f400b49b9808e07024dbc3c3056e0bc213bc25f04ed26d603f80c4936715bc2b68285050e0bd2021c03f008605f24d8c18b04e9) (q (ReplayFast.packedGroup 6 0x2a5a504c27b14112d6e0138b5a95a307f45684b6582ca05c406b41dd80c6115c0ee4b63880a0a425b0c2b9015e0bba5afc41b083a160a33dc35f0cf501b60368069041d2d763f686d505f21f325adc1d513ed2d660c883d696af15e42ba84d9145d2d560b7816702a9118e23182bc96a7108c1524b51808205f25a7c1d504ae27da5a6c3c7015605f2410c3b9077a2082251c4a307ed2d2e1d382b715772aec1ed816502d20e242ba89c4957b01b40f4466f832619bc57383c315792d262d389be968f066c06b4b45830a05125a1c6590c0a26c25a0c4d1043121ce0e7805e90c304f437d42a9878a0f1c43982a910c12cfe03681e6936b06244da4b3d882209e201bc2e1006d2cb623081e89417062c2cc827513ce282a50cc3c507862862548c2f90142062454880ca8b8710344e040838042020c2e18613051d10662308490806f00dc20c829a800f001c30f8b2c94330a9c50c800d07d62702591c3c5078e2c822dbc5b70c1d206607080f2902b0bdc4084715801a0a9a189c3f3062517461e083c30e2a20541c98818851b1744307828c9487008c59144e18022025a24cc0f314861382051c0a3093118ee31d860a9677165c24a818705f6296652c82749673165417e89ad166f28d425c40d38122034a52cca590c012c8601e82a28e1f0e443874a998b1a149c54c4ae188062c8233dc3b90736136c33d8a2b0a1d17be57086f88a47168c291421b81c2134407985ef04352cd61458b338b6610da598c50b039210e2597c50506c12cb6032845505612c7e20a8b1e96572a9c2da85fa9563060c55846818c0a1a02594c5930a1e1a043028274964f164c13a4b2587c60862591c0f30ba2183c4e64b218522199c23a44df8a0e137a58fc03305c20a6a30bc6170561217e42f8b1f02eb05d40b5810e963f073c582479d84621e7258ec3790621291619c8a44963711641584b198856011c0e14aaf955e050a13ec41504f92c5e1a18b15807a0a12589c02d08222702588c02d138117c626880e1162208642f885d301e52c4611a8b0f81e6290c26f4b0d8812270214ec41500660a72585c343083e0a12584c4d109bd2c1e2048278960b09ac1368b03807606ea580c2610a52177a57fc597150b061c5424afd95fa2bfc3e782fb0dad2bfe17e82f70d9d2bf636c87d105f21fd257dc5ab137d2be62d184450981151e2948546949316a45244af78b52270a57ac16f07152bce2b5857909812bc6039806905ad189e0c480a10c4e0f4a577c031003a0144576c5bd051927d62c589f495d7169428f4ae9814a029c00b4ae780b2015400b4ae5832e29de2cf8a7694c7298c13a423b823614a411d4aad83120be45564ae3873e0512570c2f70e052b7e274850e81cb039c072817c941b149c1ca8a0c824f09a4093817c95bb1b6c3fd82fb0fa52b6e25580b505e52b6636d87fb05fa1fda56bc23d15a609da56ac23d15a717dc2fe4ad180da2b3e23081e694c3062c53049ff8fee1b6c17c87d28b73061c4ff85970bd217ec13a444f8a5a16e2226c44d07ce113a566c03103692b162558ac49597149c2a3462785ca189c3294ac982060d4a4fac3cf13ea15124fcc58b13f12b1e5208210958b02d410845b983b627fc2dc823c9587076c4ff4ac185e228445094abb856e2aea55fc07f13452af6096817c957715a42b68389157305c44e24ab793da15ac2b68ab68bb7176c0a245b98bee17aa173c17107110ace17382e5082a16e41594ab7836e08440b9822e956b10ac0238284823f047c11d4a13816a284a040c0810b86184a2d9c5b30c1529be2998a6e94bb062c52e4ab3814a035a558c277028a2abe2ec8602955b028406443b38b3e0eca344c5a90d112aae0918125002d177624b809f0c9a194c2f485c90cda27fc2ee80c8955313d42c14499893208122eec1ed096d16e62dc85dc954f163413b4299873e162c14c4aa583b227fa551c5a907b52a8623081e48cc30f143304a9f8b52275a54ec58d15312a6e2d584c6953309dc2a386690bf904561b38114952f04a45374a3d947a12da54ac07f151d2a062cb8a809527167c1d78a48952326f41e94a8f813e076c06489ff0bd21712546c173021d297e1cf808b830a0bf403f89ad14be194c0af85c9019102160458085002d2a2e24484c281a701740c980d295130bf452e4a87820208aa52dc49514b52a1613b8a6301912a0e29b812b047d2a065338673096d29fe15e82d68bb7176c3484a7d807606fa4fcc9f9053129ee21081be94f3298c13b43b383220ecc1ed4a77875e0f6a4ebc19113ad29d6094838894e704741cc8a718a4e0dd2537c2b70711297e0c28a5e94db06340aa4a6b856e29a6099853d0711299e0c18a658b2e09da531c5cb0c05179e054820e83e309dc0f885e70c0129862cc827694bf26b44f9814494bb166413b89e70531296e05082e494b319b425c4a578236051252ac48f14a7024416e46738c0a19ca524c19b07b528f651a83d294730474293830706e528de14c8a358caa19c2509c4ab041d17362e684b8940f102c5184a018c6a183a4fdc52706e527e62a389f58cd2193a0cec2670339275e1d883da831f063c4f649bf832a27b24dac2fd137e26b232dc1630cb5268e06484b70b9b17343394699880a292234bc49f097d1a562c5839f079d1a4e19188f88d1723ac4c981ed1275) (ReplayFast.packedGroup 6 0xec404a817102a90b6616c85c305a91b3e16d841113820b6a2c2cab5042212ac5d843f58b4a0dac1ec43ed812a0ec40c88b55021d0ea65aa81108587061c13b4287850e0a0c1fa83ed09220b6a093ca63019102565ac836706d6024c54f858513820b0c1f383b3176e0a8404a87dd0ff61f4409387fc812b024c2c28b5913820d9c16183e7176e0a841d9836b011e025436886cf0db61b74093c4db12f102560c883b1012616141ed8b5913820d9c1f582c30ad20ea418883e7176e0a8404a8979130e1f243e583070f9902562c28b59059e024c1418bb7076206441ed83c1011202542b889bb076606741b5808f00f62a7c53c814b02fa0264532847317a2049c4c14a658f7629943ea4bd188e6136c56e898294f31d843ab84db0ec503160c38a7901892ede1d8819107b615b40498b5906ce16144e082c307ce2b0602082ec8b0b023c5db86d1153e2edc56087dd024f2d640ce87af030e097c04a83b103220f6c2c283b306ce0dac044809305f61f243ef87d70d4a1f845a589bb077a13a43ec812704ee149c3bd85fb092e177a5dbc3b117892b061d88bc503222a7c1d8807b012602240478b59033a0dac56086d10f5e1a940c389bb021e01245e44ac19582165c2c9881a95832edc5e8412783220f0405a812715812f465e287c296b30ec45ac432f865e2f4c5e84bc994f203325e2cbd712de264419c890495ff0f9c1f7849095af017c01c803d05e5299617d8afe80830a1402089c48bef00f402f4149830201fc0a445eb88ba124211ec5750ad21302102c5750ad213120edc441087627c20abc1db0b2e125c0ab820502b2057c56b41578bd617a42fb85fb047a055c5324b6f832e0dac2d289c281ef1114078c5a3098d000e07b800301e11bd61ce838f0de9003e12c800e949f0ffc5b447c78b1e1f1a2dec4f7150d042627e810881a310ac2de402596de2f243fb83590fd1003e0c9800f178a2f7a007cba5178a03440128ba7010e003c5274bc595262f145ad8ba4978b2f145d2810b1706094c5d3857904562c6e58d8bdd97c208d411b8786978b0d5c5ee84c317ba25844af825312ae12c45e287b70fea0e345054be18f2a08c43dc4bdf973204425eecba717b62e925e5c4bb179514265df85090a1626525edc02717b12f265b7835f17912dbe3ed87df06ba1f5a197cbd1065a0cbc4854b53807a2d4a3dec7bf0de60e4c3de4a2587261eca4b5c02116dd1a4e4b5869314492f6620781ac97af2f5c485833311f12f5e19b833512e91cae119872a884b10940de4a378b2a28dc25b4b1b8e661d0411987288ce719cc5e141cb919e257c0e58920933f106c2058448933b288c39e455b8ab61d7a4ccc7370e7a0bdc39f49118ce62992480c18b030a1bc2339c6731201243e0338b1a921b24344888323121d06fe21281be864b266419c8325133d26664ce832713312f5625888d697a7263419c890297a325d44b6833111f125ae5128327067225aa5e7c7dd0f920bdc3ed4bcd886a1fda288c4350a212f2e20d840708912f261ad87e49273115449c4bc78ada15e428f405387a200740294925806600c44924bc58aea15b42ab43cd830a0f323c9c7fb04661e4a5bec18316f92ade0d3801692332adc08745118b26144413a491592320c8c48a4a618f6a29843db4bc38b2e09d25e0c8eb0a0e23b2480c597096d1a4e3498900977f256c4c585071319298617b87ac947b165451e49e7831616641e989e714c12ef62cb84b50ce629925ddc09105ad0dce293811d07320dca536c12914d929d626d835f073627d2340c2f90f591446340851087530ea453a4adf8d022b7a5dcc18b07a52df6275823316f92ede2c787c0879b046c1e64bb581560bba3e3c5910b261f1a5bec59316f92ece1c9839d0fb11f161cb87c49763108c1504baf8f621ee41ad87ae9753024406a45818b0215d42bf856d17512eb602082a4975701d40be4ba9942e070a5d3c05d174b064c5468a4a974705c411f4b9982ce2e62571c167045527ce1cf89f315c52e8623281e4973f00ac4e54b9d883611225c9c2cf09852ade5c981128c0f060c3038681156d2e6e4f481ad004e0352083c22b0452041c0df4b9982e6035a5cbc4850aad2e5624284c29727040c1b64b9188b612425c7c465167d2e363438544894f106c22344a3894e128a55bc58709b6143a116cab7036e08b22adc75d05ee1d5228ac52d02420dca288c5150ab614425c5c529168b136c2a243cd968a0f3253ec07103cd036653e80d8971316441e94b878906130a4f9c9f3079d2d164f98b44970b0e9c1ea4b838af215b428e4b81873e282a2a0c59507a512ce2ca84b307a508be2a085de8213042411746438c8617f20a4c11d0bb62b2a0a3c14702ae05225bcc06b16f12dfe1d58556826704cc11f45bd808e06fa029c5bd00a52df613a86810a25013e018804e96f7054c04b44e1801213825bcc14b012d2b261b38ac896ef005404b404f803a013a5bac03d12f5013e0278b738b7a0f42259c6530cda12ca5b8c02306722dbe268869896db00f41524b3380422ccc1474b4181c22d025b5c12301d11a16201868489bf0ff426f4b6980420a3a33dc5870cf5189e17c862695c706145714a8983122a2251cc397147107760f681dc969f009c5a74b6783062a9a14cc185053129be1d58a6e822b065c08a4a97875a))) (q (q (ReplayFast.packedGroup 6 0xc0418c83bd07720d0c3f24451877a0ee44e282ed02e20d0c537882286330e8c140830106ca0c641dc83ab0ff10e9618c83bd07720eac411436586020ef41dc87e511120d9426d830107720da43fb4385877a0ee43f242e785da0bbc2ba82e686330c641c2857515710e8e1df83b906021f3a1b2c30107721f6a1b0c30b09450c065b7836711120c041d383bb077a20741d7880b09b6207a180c367108e0a0455d83670c690bfe29a853907ed0ab624f89c485030ef41df82ff056e1f2c17f82b7077e0a0415683650fa50ab61df83b905fe0adc3e7428185fe0adc140827d11120efc18082ad0f910c0617f82b716b20bfc15b8281077e1f241db800109fe0c0444483bf09b61f52180ca770b3e14cc0b58b970b850bfe4238367055d0afe05582f2855b22ec19b885885030eec1de82810fc60efc1de83b9074e0adc4044281850222241dd82ad05020abe1dd83b90fd90ab61b283af053b1f643f984db0fe10a06444828106f20efc1dc83a7056e200c19c832310a50a061bc8889077e0ee415f83a7056e22344018327109909f614e888904fa0a04436429d80022c42140c4b107fa2294440862b0c1627344d28021107621441458333139a0b1c42b427d91120a74156889504fa0ce442d427d87fa22541b088b9077a0ee414586090b6218bc13e8281113a22c41a188470c7622f2156c29d055e0ab443642b58056025a156c2c905a221d41df83b911120ff45eb828b0c1618ac17f84ad0c1e1924304861500020eec50082ad056a1144180849110c614fc1d142af853a0e94157886d11120ff419c88750c3620ea157c29d10da0e94157888907fa0a2c30485b10c5e09f4140860d107a0ef430d862d113d183641f861b11310e96157829d11120ff41d28621051618242d8827d10e2222441e83fd0c1a030441983fd0516182431782810c3a21e2310c29d10d918761dd83bd06862c8415b880a874b0b145eb886c855f21ec14e888907fa0d84436429d80020abc44282cf05960b0414e884311422edc30e862b0c7209e441b429d91120a741d286290c2a18845db8845066e20ea310c8a3066e21421d2c001053a09e444483a5066e20ec31c8830874b211431c8838853b00044448279053a0a0431886330c56187c41e8639176e20d214ec83d04f20ef41d28bb7113e20d431c86290b620a743168898874b09e4310861d0c9218ac31c883904f20eec1dc83a5027a20c231cc3bf07722cba316c3430fad0c061df83bb157a2cfc53482f10f990abe44282cf05960b040008889077e0ee4157832b108a228c5db861d0c560c04060827910710abe0008889077e0ee415786390c7a18543168301107a2edc060827910692cbe06083009403080c1fe883d0c3700845db861b051d0ad61df83bb00ce116415a4881877e0ee45e882ff0c561872157c3bd07722cba000c41110da22241fc88810002103c157802310ae0ccc1b0828b0c122ec43178280855f103c1fc8a01055e0a3c5d8c6090c1616c4315827d114a22c444e88b90686211c45ec2d3056e18d2452c3bf07722ec2157c3bd07720cb428282af0521211e1dd83bd0fc518d61df83bd0f950006440888907d60fe41df83b9000200841b08a01051e182430585b10c2a18ac13e8bb705fe12c420788b1113a229445c837906860c42000c88907f2000419182810c6a183c14540019112220442382d111122204423838d07d60fe41df83bd0772000413e836117be0ce44e6860b0c560bfc25888b1117222741a183110c770e9c4064361877a0ee4196850505160abe31d836080030fe41df83bb077218642d8862d0c3e182417f828f0962000415788bc97bf0efc1dc8bdf05fe12c442d4bdf87f20efc1dd86290c561854305828f00020abc5ef4847877e0ee4207884709620bfc315860b139a20ea5dbc3bf07762eda5efc2c710a12f5e199833910ad2206205888094030c8c1488a01050122f645e8847058e2292140c3bb077a133c140460d877e0ee4180860d05152f4e034806f13892f461df83bb08aa0ab213ec3bf077a09f25dbc065055d2ec625882fe96b30ee41df87ce95bf07dc567412986d204a2439c39f151100ee013803b10e52afe13584f30b05298e0238a6294f3110421d83f694cb13c428e40438086070a531c42b0549135627c8352815b12841c180ad041907a626b84d50b0502b605681e893db10840e0430386061836316860c9367061c2c98adf04e9261e0c0807f02891f460c08abe8b5b168c29244ed880e111a0a3c32b0662051a206c4ef09da0fda0c7c5a7031d0fb62d1847909da1472194c18706510ece08083b1832e04420cdc19b0b5a27b2194ca6301950b6e24f82878b52131a0c8c59503120bf41e9412989e20d4a092c98d13220ca44ba4095832202541b381238206044204aca9f0762025412b825b050e06440aa83ed0246016c1d9412387da10341d8809504ae06440aa81250252048c16d8027057a0fa40d6440d876202540c88b55130e10343e889c0930f0254091819107620554094812505aa25e622f82bc8d9f0a845d88427884e160a2e1cb5f088d0b6e367802d05b50ece02b8aaa8247170c0c883b107b615b4179812301fe00f433241238b860ec40c883db0ada271415c82f313660ecc04a8a9f050a05545aa8123002e095c57f82dd0fa300a408745c38322) (ReplayFast.packedGroup 6 0x7642fc85df0f060ddc19e82128e1f05dc1e083c30ede1c3c388476f87820f0c1cf8399101d1abe1e18bb302ee1bea335c49505ee165452d866b0d5d1d9e050849508e6268a0bbc76f0ece07ac0bb856f07820f140b6857b06da043c5ad851c8ee3217418f833310aa2864427476f82da05dc088476d8666223a3b3c3c10ece1db43b7839504ae096c3b9476f8eda0f041e182570edd1db63b383c304ae096c3b8476787861db412b87668edb218c12d82570ed9218e1e0839104ae1da23b8c39b071e1dc240ac6530b92218a347c3c3078e205440042a98022017a109c213035e0aa20c5c18b12211a361af8a0285131a3c2fc868d0c6e0a22438c47b09060fda436c47d091610322dbc2f905f6205a149c4050666150c2db82928a6714cc5bf43a9831a0ea2431c189019101160228b5082930e640a4446980fe2a120f3c85702a901e603c846903cd216e05980168d4b062453a45a78a4e0e442ef864d0d49109e1ac89e68847108c21342838506169a2edc2830bb521661418ac6877f0a0c1df430b85060c2a17fc28305fd04b6141812c85430a0c150485785062aaa0edc28303b50fb614183ec881b0a0c2064853850629e2428c283156d128e14184a28cdf0a0c337484d85062d5a423c28315d104161418104894b0a0c2524479850611e2422c283145d12a614184a890870a0c4f8483f850626ea00bc283002d0fde14183f6889f113c16b483d8aea131a31ac1850c6920ee2c682c28c93125c32448398b322ee241bc187178520d6000887690670a0c52048318b1a2e2a227c2dd075a0af2090c121089d187e0cb83da8b9b187c4874129820604a22a5c595092a173455640e3830e038a053c3990c7502161418193014e015457380851565029e14180d51496029c04245498a9615642a441d38842074c50d482786862ad22f8c023080a17c2411c7f90e020e643f6482189de10b240fc2830a6e14ec53c481d872e0e841ce88268d9b06140c181810d9920260b981108fcb165c52c40f78fca15e407b46918b321a421d9c36b07651f962d184450a391f8e2cd851c8faf097c08e8b2a8d4b162c1e74633803a18ca144c307068205744fd42838d4a0a2414186928a2308dc288400f801e13123e5c529031629d2357c2fd096d1a465a18bb8864b0624192465f80ba28ca32bc5a90989038e24a80e28c93165c25c416f82de044231ecaaf0585050e0c1811d028518ee293858d0a8908ee569823a8c7301fc55846358b1627ca319cb7300a118c62b985690a3d18be00785e68b5f16bc2dd805087eb065c1fa462d893e0bb2315c0b5139118a62938a390b0e136c3208b8c8c43135c188461d82060da4088461b85ee1cda1eec36707b906b612781ac8c1b0eac15e45dd873e06144fc445d893e2d4a22dc45b08ba160a2edc48d08fe0fda180c3b50601169e25283f708c2083a2d2c3790769079623081e48acb008c147455d839e06b229fc59d098d14e60e78a208a6b15ac2bc84c683cb2cb40f28071042107f623081fd092113564c2897f065a25a21a8c10309e20da41a8445188c207f455e444383122e2221fc59d149906d626881b48873265c47681ed1279105e20b8b30877f110420643bd8382285401f820e876313cc11443a5830e01fc5e443a3878a2aa21c2c5a902b3122426240e385f62442066c4cf01c62c3a063c0c702b203321b2c58d023a0e64558436194ce046c56a4353884a285426341e383c601c45d5434f846e26c21a6c497066316540c882fd166d0c962ca819105fa177218dc18115290c66192890c861710fc22183f686030b544bc82dc85d708c40d8892084330a2c52384de836b105c10e81c90872197c2f080db036a001410c42e982f60f040b683c701ae2bf20d0c1a100c616ba040c08107a10b9e1cf818513e90a8651784c68263107c150412d826204b215dc5db0a890a761b3810307610a065a587d884fb08cc303415b8d22181413b4009832e270a000c281053a056c5c2829d02b60e9c0008281053a056c174856911120efc1eb816507120aec3e4400185020a740ad82eb0ad60ba413e800111120efc4e083a700120f5c0b3835312f60b9c3e442eb877e0ef43e582e982b62d2c14e42e7916e0cc442c412d825a005a15dc2bb065a0cac18d889306f2223215dc89106460ccc45683791169056e1df83b90f9e0a74140827d000222242b283b702b615741dc82e705120e1418587db09460ba41a4829f05fe0fdc15d82f1138a1df40b881790156160c36b82eb0fea29bc3fc84db0fee169c3da8bbd058611b42fd846b0bd22a92175c3b70772195c2d187f909b61fda174c4a305da0bcc15d817309aa0fda173c29d056e0ef41dc82e9053a0a0444483a505ce0e2c0b889c50af215b440684db0a3e2082173c29d077a0ee417486af04fa0004444857505fe0bb420f82e710190ba614e828106020bac2bc857505d22bd41a842eb853a0bac0b989b685d70a04180829d06a215cc4db817105d60e2a180c34f069a05cc2bc82f2855f065c57b429d855e0a0444483bb053a0f542d28300853b0a74157828107760ef43f184f115d50a7615783af11120eec14e43018b3e0a72140c30107760ee414087ec85cf22bc193885885030e8c180828100020ef41dc836506320a2422882e706c2208a173c3a3050214d41d582e68a6b)) (q (ReplayFast.packedGroup 6 0x1f0a15ec2bd05ad0cd63a287490c6a1baa175c77b0f5e0bac3c642a980160aa2007c67f151619fc24484f90cfe2c1c048867f001e29242d489cf0cae2d1c0528bbb074e118a190c321066a26a20abc7470e561cd2007c67f02ae121c007415782ae024433f415782ae13e2240c5a3077e147a0abc4810e1a2c1c33f8027169e2e640ab819309f614b2407c80f0f6920963dc835f0f5d06c6399877703621e1a411c77f03621e523aac9ab0eaa269c18e470d891219fa27ccba90cfd1206545867e88f31d843a882330e9d0e8e240859d08f2210c1d143ed888a0fb438644f189f20eda18bc75d0d221d42139c59304e50396072831684d309a4278446b858e11aa1bfc85706fd13be3a889e70eb90fb61f684ef0fc506f60d781bd078b217c1e2467f974e19fa28dc8230a361c1c1c987f2903f1d0c39e839f0dd113c62788682903b0e7c37d4817973214b230bc969130a23fc19e8944806f24d44ab892112aa00dc4a9430386062da21bfc4f104b90af615e837f05b9116603b812d0579019e00d80cc806f116403382e10c2e00da409c99b11de07b449f48118e66279c39e480f8fee1e445be8700901b24a44c6835d128d202e49b88e303da25ca007c59d001d200e22f89c490030e2411547bf87122a1a11fc23f04b91eae03c82d48f3b0e9c53f478396b6044a211c40708451dd620589e88a27163c289453b8b22161c41544ed847e14dc29d447b84661dd21fbc40709da2bfc2a8854d08f50f0613483b707820fda29ec537047d0a162ce8285076d13d6097825c8847116c24841338a7a04ca097c23f025e04ac428428588460a1427a84788ee7275455a477183d20c523b7c569107909f6275827c8d1f153c347476d87120eda19ac33506391d5618e833913550fde29b83f689f30e8c27c83f68cf70624352855f0cf51cde228824b13951c7658e846a8a7714ec1fb468f8aa60eda2d2c153139513ee2d282d6871313ec27b83f6841b04b41c441e583ca083220ac4150d1d1c6e1f5841905aa093450847198a9a15441db4717881a1472388c07f0de106d628381b48e1f01ac04b470d97062be2385c40f08311b3e2b985690a391abe0c686608d1f0ffc59941998332035a341c10d021605f2340c85702f919fe5cd840b170d19d617f84668cd71ed43c882330fed186e41f89d8870f1b0c36d82330d9105e6096838682d705ac0bc80d68ba310f4438449b89361af22e1c56b0af2131224dc75505f21d72146c49b0519119e23382bc8b6f0ec4225841d0451160e35b82f90e6d15fe36182f90f1515ee34086c88aef1b743ea82f90ff1133e10e868288ab115413f8401099e277c4ee456f84d2207c1db452d81ae2d9407488468a370e7c1c886fe89e304bc095801689bf127c5ce43fd82d22a3215fc73f0d6e1cf415f861a87b3167c1d783d882f700740bd41b587fa06d207ac33901ea28145b144c989e20da428f431d89920c7448d833312250c7618e831f122d132648a891c80eb01d40be42e78a520b9a0abc48914a501160ab80448847055c211445b82ae116a25bc1570991078e0ab81e288f7055c2e141e982ae07a21f0c1570d9d010e0ab804287a7055c55f43c782ae2d7a072c15701c90f160ab8a168787055c4e843c182ae278a1dbc1570b0505f60ab817c86ef161c5a242bb823614a415d433b87c20ac20abc84b1116219c19e815685d308045ed42cd8672290a0abc15710fa21bc165857f0ade13140ab887d10de0cec16682e8867721bc1bb88a906762864453437790de28742b783c1078a15ec1b68b070a390cee4378a1d1646226c19d8377160e220a1bbc357115615bc1e2857b085e141428d87e886df0fc41f5844886c3030433f435d89a208745a0867509bd0cf62028a44851b11ec26240f3851a03ca189c0e11485084e210844883170c4c15e417b818202020bbc35d0fd505b611b879c82af062c1c685770ade0f141e183c70aae055c4bc82c1002a0a9c0b6817711660c7444b4177863e1db20b6c56f0aee0e340c5855702ae0f1c16482ab08da12140bd83c102da0f0c0bb880f1002204433580d70dc505de0bb856f0aee0e340c58557090a123c0ab82ab078e0b24109817b078205b41c988030ed20d842db833c86c305ec1e0816d108201fc19ec0d70dc9084e236817b078205b41e387110e121c4c33580d70d65062e0bb818b0e1e17420c5c3c1078620740c5838f072a1c720c5c3c30782207438c839b0e2d055e0bb83c10786055c0c58213067a20741ce848510490cf61e186fe84270e3c1ca83970e3a121438d418b82ae0f041e1818b072e0e743f6418b82ae062c0bb83c104260bdc380421387820f0c1e3870d071e1c2a0c5c8ab066e1dc20abc46d02ee0f041e183c70e1e1744242833d02ae1c44384871305ee12540c582530f79055e0bb870f0ba2121423683c107860f1c0ab8393030a20043478811092a24443de859507860f1440582130ce219541e9835d1692204a109c3c3078e200424a8595096d055e23681770e1e17441e08485102e123c3b483c3101e0dbc1e383c1100612542bf817b04a609343df87ab02ae2a041b0878305c20764109433d82ee1c3c2e88485091e15fc0bd83c1078a0edc1e183c7105e1abc3b48253049a1c44401880f101a205c3df87ab023a125453385970a5a0d8430185fb02ae) (ReplayFast.packedGroup 6 0x14ee3ff87bb04661e5a19ac3350e5e046c37542bf801e02e415f45258f6e279c3fa43b1835e217c4e38a1f0085042608483b106d9140e3b489e70ea502363e286f6810f021c046883e809b0074576804c89bb266440844af844e08ac21480d8870312bc39e418b887220ac26e881281cf039c03b838103150afe15f8810895f2f343fa422f895e08ba27bc17301d202ba278c1b715890cb62b5832c89db201c37382fb10350e461c88a2288cb1624276437987920de2104c465041107ee0fd871a87770eec2d344ed85f61d9a23acaff0a120a0a189c31312d1038e35f87650ea6038c3b54209841229f2083c3f109ee041a0b6c56b02d902ce17880d10165116e358870305f61be222cc4a9041605c429e443782e20bcc22c442d92e2241c4ca833d12950f363ee84350fbd02c62c280b1016a0a8a1e5c4a9150620cc10541bf902a0f2a0bac1750fc102ce17782ed016606fa1e0c6b70e7e0bf439e43798a76162c2ca882c815f02bc42d432d8ada10b2191c70506b61bf217fc7130de61acc071870885d71b743fe82fb0fa906ce3f086fb07321f620bac3910fb105b62b985790afa13c2097c5bf08e9002e005812f02632e0c078412f80161114089816d04b204bc1b5835702e904be098812e82eb2bec12b884e82db002c22285a30762044c1b4851702da12ec57d854b03ca2f640ba800d0ee21a4c175416d82da002c222811306d2168c1d88afb0a4a0bac16b89f70d260de438a416d801611143ba412f82da075c005816d02260dac57d812f0396044c39e873306ae1ce4505839b090a1d0a0b6c12f091204bc57d84bb0016110421d84450b460ec4089886906d2145c25b845b07820bfc056862112c625444ac832305d504be005812f09fe23dc4a8896306720cb2097c12f03ae04bc00585a3036504be005844510a9002e089800b02ea063450f83fd0cc204ba0abc16d02ad03d63e982330f1500460088b2c801703d400543838e020be437c40f581ea2e520d9caf3149a06ca005c0f51516002a1b0c3891635002e07a84c301ea075c57d876f17b20ff40058383159e0d821d1c6ef04661c121b0ca1f047d08163eb871e827b065c4e340f586c206940898a1f07fa05d407a86af025f2a7c1b640f5945a0d8409780f507fa05d450f811308162bec1c18357087a10bc09e825d0b3a210c10284bb0aaa0e8c10dc61f06d908162ce800f070e11e44f089cf098a0e341d7849317420b5c407884108720aac3dc87ad0a06189a09ec00f070e00841c1843d038a08e4276807905ae12ec25e85d103d21a4c30b878904362bbc06088dc81eb04f409b88f712a2258c07a8940827b044c1ab8afb0f86003c25688f711c21c4436486b1027a288a097c361034a00ac1b0843d08162bec007812f097a2de439b82d1090a2142097c36115f6170c114884b0f060d5c015820500f610f4217800f09c2025c4e58437107a04bc2ce855715ca2d841c68841101e1bc43d0857b079920f600784e112f6127c41e485189da187c12e818d12310d861b08afb10a22c6a1b0c85512ae2544467892111c200c41b0840512c521560ff877487130e241144851845213dc20e88710b851ca639987410e521d0c374827d0e71213e399881f1339212e049866480eb20fc332407180e201d2424c00d16ed2106511880e90530b7441482d68127024c044883e8e231f0c4a8895712c6238420283028be31c44364413182621a340e388d9119a17c4464483d856a13845e982a4862723fc4a28313130920be46d80c111fd20ae48488f303da236a3a4c45715c1199e2bd87b48b7f199c147443780562de40fa823e836708a40e584ad0e461ca44a888cf1242257c0d98749003a00c42df8436826323440e38922808301040984829856e0ed23ebc6b700fe1ba22c1c5830e791f1e17980b314f51f0e50789568f3b07343a043bd88420ef23c4c8d111b2232418988cc8edb102c109421b92ea23e410d89428eab0014079404d803a01323a4c3ff08062682271c8f712a2258c26ec33d12810f7e27183df09b9052623985890291128e24b8a3c88cf128c1764275978609d43e3882886fb0b7416b837d08cd14261f985088e8f1ee421a87b68c7b1eec3da83910f650e3e1c7839b0fe50e2e227863c82a3162c548414d82a205340be412d825a0e2a190c4b11211052e0a7814b02f90c763aa831d066e0c822b8c57d0ae214722b7c71f0ec210d43af4379978a0de434940218ade008c01088da8e8b166c38b473584d61db2395c69512e2265448385f112951c36424833d10c918ae5098a110c551c2e279810489f713ec349469583921a3648f892311e217c4498467f87de0fa42244657873a0e6c383463d89f60b722f7c79d05b90bae17587388667258c47b833912a10cae2f78700824b0494195896d06662622196c8e112c625444b5894086570cb4195896e8a130fac24845058a122efc4af850512c518d625182f28adf238c00f88f88a97168c2b74067864e019a144c39505110bde17b854a8b4b05a440444638306118a0fcc1f90b4903d601180f48be30ce42f841f583ea2e7a29dc58f0a7518a60c286948a5b07dc38544f98b221a321e2c1af0789121e0c0863c8433101410c4081803a0202231c3bb0fad033619380cc846b0e5c31441ad804e06b2079c02301e505b60b68789046a)))) (q (q (q (ReplayFast.packedGroup 6 0x1f7c06fc5870a4e2d9c54e86030bf617f42fc85df0cd229cc1b984e909ce029c35584548083010431640b7812a1bea03ecafb000f015403e83dd000e1f7410780b680fb025437d8ae50fc201f45b387ae80fb05ec00380df0fba0a0403e40df8bfa19a430185f90bb217ec5b7805500020474293839914e20dcc4c382ab05e213b42c3807d0d5a1f04402825f014e0b8c56585df09ce115203ec055016d001e003817a806b097c1328778800f2dbc572809500aa1f843bd86fb0fbe1a8c3ee809f092e06042c380b705f62d2c0d987d9023a05243ab824f0f5e077c53383651532121c30185fb00fa037c2fc85e914e2191401a800682f701543684163801e156a09dc1d10ee90196283890a800f09fc032800681b32c4c06c413980ae016c00b40d981b221aa077c0e101dd007e00f801b00462312097c2fd0b2a06fa05dc497040d02062d282108077015401d402f80c6100c0bd827b08ae04ec09c80190d0a04bc1e880810b12182405d85e303ba125c25c867102c6037c01781a084070384268849880db080c03640fd81fa2daa15fc5ef071509d64d882748537162c1dd4041883e010214ac0d3098d09b62228b8284d70d1405840c191aa03044c041e7831a079a134c2690b22164c3da42698fee16643dc42678f6a0bf43db41df8fb21f843d784630df5035620581de809f030402740d396260352047c0d3011d08ee30a85b100660b8419d829a842f100c319411f8a56085c08f41b983720e22105c40715fe082c22342198b522942109c11303aa1482107c0b115b50826176820905dd082e28c8517084507ee05483fc83cb12243c141e1897a101c1e183c7077e112a008c9ed00220ef20efc1d1042507062268a31001501363aa804c825f100c097419b80ee1a0a0b9c1db047905162ab81450a6214bc18541458d9e155a05ec15f017a0512095c055004e07542fb40e3881e04ac0f2819b094a1284562806d02e6082c07183fc8333257447b88e112a22504184896281c7103c2aa825b04a6132c2368b5b04f22f1417f80e30da201fc47588ed11c208644714173881e04ac0f284a5033612840368b130aaa07ea095c40f0256009c016824d001614b422c412b881e04ac126819a8257103c1e581e1158a01b41368859042204ac0b9824d0a5a092c074819910e20c3c0f485a916260c020ccc859081e0f2c095821102e62f64074824d0a5a092c0f08ac500da10f414381d7098e0cb413c8301061a2c82036c06d03320934228406d9442103c0cd806d0382003c15a81df039e092c22883fd041d077e12581e48383103c51084750a12106425481cf07f9066e2508b90833318bc16782d1090a284c0cc856d178a0c4c30f8afc833301b412d82b4832706bc562418b88ae077a0b5c23b16cd03964de80c680bf015402f40d7804a0d5c15740d583a2075400540d38db601fc38240b98ebe1af417e875c816f1f2417d86d081570034009805e815300e405b40a582e213da048c26304be1e1a046c6f50119023e38287b90fe20d943ff408788020fec4ca405d88ae24e202ac055011e2c4c5d2805d0326015412b80d7015602945cd8bdb07d2113a02ac055032604440438b98810b1cec1ad874080b328ac289405580aa064c04889fd02d6015404880a90326003c06a8b9916ca035c02c8b4d014a034c042836b162602e4048819301ae02940728199001e2f3c10084fb05b902e605c899f096e08041be40b981721c2c58140b992ae26040e48926810b034c02a809103262e645b28b4d01520d5c0c580850792066c58984af001e113406a80b9160615ec5ee895112be23dc470892107fe0c0c0678747067204ec2888822831702a402a809103262e64042819b095e2c6c4ab408596260212069c0550122064c5cc8b65169a02a41ab800f03160dac5a480d300aa02445cc819316ca2d340c58b4906d602a41ab881083330eac52a418b80aa02a40488b1317320d5c042819b15261ca40c984ae810b0154042809101aa064c06b80a500b20db4072830d102d039612c830081b31c3444340d38656298439c8a3b0e79033e3748705086a1c0a054c0a902e6197a054c0d300ab003c5d2805900ba03941b580cf00aa026405280a90e162d2438f87510ebe1d743a689e50e9d033e072836b174a017402c8357001e015405280a90156033c5a48b5b17b626bc5cd870b07d2137414a8a7d0d161a540c5405581ca0dac1b48ba500ba016402a835703262d2406b8b5b135e2e6c1348b830ae20f9c1f48abd0d062c542f3843701b20afc395803681cb03945d2805d0332029405580cf17b626bc5cd83e90bdd06665d280e5033a017402c8055032606643418a7706fd0666135837a81cb2e94085836d033201740c980e5015212bc58140e580ba2c1402a89d5038226e41f8842901ca0d520cccba50216017402c835717b626bc5cd83e907d615f41298241033205c405280ab019e211c1c580e88333094c133800f00ba11340cc80e500f61a4c19a83cd0e56257a2becba500ba2e6c1f489af17b615f40b880a5015202ac0678a7d06fa0b5c16e860d047d15f65d2805d17360fac4d7810906da003c08583570326035c2bd8693178a0d0c07282c7176a21a45ee84dc8af711340ab8739079a257a1bdcb1b10d103960c9866f01c90b4e1bd82d28a7b1ebc3c682330fbd) (ReplayFast.packedGroup 6 0xce447141db932a076c48341fb8126016a088c18d0221074e04a87b4829714144ff40ff830e1b5a079c0e714620d8206dc7bb0dba1fe410187fc80eb231446388c3117e141c5b8401781c2087406d4007829603fc015800f09862a6c3b784c700da167456880070e1e08fa003c0ff0986003c01581fb144201b41688089038a0b24256818d012601d400381d300b614e400b8bc50152029406e862d162e104c07982a705eb25c447c897512460d744a142a7854e10b2079c8f701e625420fdc0ff1725052e2508b8f0aea00ac0078b7905ea121418080890942127c007809303f6052a180cafb047d0bd626180ff81a61dd201ac0d30069001e07f8006857b01fc0c089ea854f0ffc59a427584de09d205ec18101790a8e1328bcb01b2145c14c428d854e0c62103c82106d20a8a0f7cbc111c1050e58a8398814f0dcc0a18327014d06160c2839f08e60bd42b085dc82bb0cdc18f813f02ba0d020f0c07f03dd049647388eb024a23920e9c0890c3505661ff8300815b2bf41db4037876e034c02a8037093e009c56b403781a62d2421d8055040e0da458a836b06ae0aa458384410b460124333828d10a60af40f087bf0912056429b867509ae074c0568aa1006d0af62d1828d0b5a0af41c243cd80760032103c1e50b462f1c26240af8b3621b41034077815e005c03b89c486cb1f843d786fb06ca1f621e5c18702b50f1e578807780ee05f21e1c955121e24d20adc58d02b618ea1dfc0d1084a0bca1dec02702250eee01d807c876f0edc47f419b8a0e066a1dcc40b083e0d8a1dbcb13128a25a419e89848603105c2d9830085a715ac57142cf861e1b443ed87af15121f72104c595079e28d425a415983ca12ec08b4151804e1572095c1a5089904a6210836281cf0fbc1f48362819b2d543324081845e08241b14067893e2b5a016c5a90d2d003600685a3005a2f1c0f284c4805b102c016800d16b6168c0ac84df005a009c02f8039050204ac094800d001e02ac5ad8b070b4605645e58067054e039c1694067801a102c42640378d2600dc39c82310f321e6c36281510f3d00b60068b130015003627f840b06de112420f805516de02041dc800d005a0ff40898635059e2bf44c2897d12d2234c47f840500cd02065b7805508162e740138ad715fa23fc5a48b0716de01542058b9d004e2b5c57e8969004602ac1b7867f09fe261420280cd12fa0b3c1db80808773102c224841f16de01541b783fd0c6a2bf44e0896912ae234c493898511fe071c19c873886c7112c0698446863b015417540db8bc2036c5928acc862b00c40e385ae859f0da418a41b987ce0fbc0dc4125963e0b842e6861880270c740098124851707144d7800a80272c2c1a18013059e14641b641b1891206c20edc33912e106c606984c2822f076c11740818b6e13fc5e3840d090202045758055160e2b5c57e84d512d225fc4c289271306045c0d8828b0c1e197431f83df06c6150c52e43b784022d6a0b7c16502dd03960728442837b147436784f303790eae2b589ce87332ad4005438b8b52187a1c4c3fd05590e16054828087070e0c358405b80b619921c0c56f01722602088c093022100be41a802e86fb20d432d437b906a2c021bcc8350b690cee41a8566866b20d42ef4155831a05545aa817100b6287a0a2c59b02890a0e2078282839307245ed432d8942041c212800a82c7058c24d432b809201aa189c46902be18e2187c30d0ff21c041d087da861b195c40e87e08613052c12e406b86ae044a034c06900d60a02181c60516cd0c061ff8290833710145b186990c160f8c311407380e6066a093c187024d0bfe0c6880880b7016c02b81a0808b01141514179802e0c340bc42f588e628da177ca290fc50b8e376818303021aea105c90b0a0e241a06cc0d90415066e06c819a80e3036403841e181b20782167c0d90ee1053606c814c829703640a5429981b21c62142c0d90d1d0a0606c868284cb03641fb426181b20a12121c0d90d5d011606c8044845f036425b41e381b2078a0f4c0d903d1084606c83e080870364021420f81b21982104c0d9078d081e06c83b682fb03640be420385fa279a0efc5a9074e187a0eec6d10eae01fc37d41cf84661bba067c0cf04a2073a067c05507821adc0e787410e7e1d0c1c083790772033c40f8a5f05321934327866903ba1cb413085290a8e1514280822e83bb090c38f41cf80aa1ccc1c083c114ba1d0c1cd8738806700cc31941cb8ebe01fc38141c9839e038a0dfc429020906ce2d58294834303640c68680826b07dc071410f81b20f1c1e281d6816f150c101407d80fa2cf405b40df826a0adc17a40b78e56138a051c0dd059901f603e81cb039a071c496407d919623540e481ca80832b6c03c8208806b127c56d87c6800f015c087400195ca1f8405b807d032e001c55183a7071a015400086890da21ebc01a87d88003065c0038aa3074e1f6405b807d032e001c551838d055e0d9c2d48b6f00aa037c0008041006b163401a404180fa1eba01ac11d0c721d5a000c527006a000437386c10dc21afc365858709d2060c5b38365153a180c2fd81ed08da17e42f485df14e6028c24982ab0dbe010425f40df80fa00d405b8197000e2a8c1c682af06ce12b45b78055000207ac1c2849303421b9c365818301bd068600081810f5e)) (q (ReplayFast.packedGroup 6 0x65c1ec8495074a02841ab836701921f443d885c70b8a172c237847101f618dc31283350ce20de41a0839102320aca071c5f104b21d4200ac3af0cd601543dc838704b211e400a838d0de20bf44d6864f0ca6175c2e482bd00aa0e1c4da869f0d422f7429e8825025e03b4075809b013a16ba054c055070e06243dc853b00d61ddc58d80e301521eca071c3ad14da092c063825700f6024c18487b7032202d43d6406b963601ac066c7b7018f034c061c007098502a62938a750a7901ae24b806b03a60254054825b0f6601541c381890f721e1c27580910a7618f414d850b167102a602a838705fa06241d68a6d0496095c03d83b5151e11e2035c06b0f4202a4124875081531bc402a838701e21ee400a80a90a7611940a48a5f0f5a1ecc5a587b4815301541c38ae50cd62094192406b8de201541c380f1092e1ee42c784ad0f0e13ac048811b00d614a43dd80a908f20c6c57282668153024402a83870f0e1ee4275858f092e03c4378811b00d614a412c87ba80d7027c19d837d0bda0884322404584661a6c34e859300aa0e1c0c38bdd04ee2a14301815f0136027432a85d90b96031c02480bf0b5e0114335806b1071011604a86ef0a7a03ac09f4041963602540aa82f70cd500562f8807f039d004657280ac800f0054008862d05920b1400381e5076e004400a849f05e60b6c17f862d0912131c2ce82ab1536003c23682b70a360f4406188e88023001c157800703ca0edc29a8523001e052a003c489000e0044589848306ae011417480a9008216ac54d832d054101060058015090a120c3b780e3019a127c179804102e208fa071c5a904320a840838352819b0edc007846d0706126c2bb86670d9a16345b386030caa18a436b807f03e102a61ab80cd04a202a2066c04505d20332022c35701c60112054ca9f090a0edc00a800f08da02a2071c251153e0edc00a8485001e11b40aa80a9871a0b141d6862d16ba03fc2bb4045808a02a4551816516260c0c1df8485002206743b7823e815312141db8015008a0674007846d071a0b141d380e3018602a2078c181030e1bc2071c6b10d921b7436a8183153102a631688e7001e06740ee88e504ba0b8411c82890f99011600883b7002a12141ab800f08da01141c682c50c5a0e0c24d857715f6199c3668aa71446180c2fe87cf0dae172c2f280a100fe19dc09281e0808b2bec054826d008902a600881b301e20116589801106ae01140dc85bd10e10116242801505aa071425680450a3602a2061c0c306ca01fc1b840a992de23a44c7841512ed011624283b7001e11b415b83830616126c2bb866713fe2d9c11985fd1702179436b81e103b204ca01ec7f30f661bfc13e878e8023120c06984bb097a020417489af0ae6034c25d8483001607042a58a3f00210056244801514c600f400582cb001e0a2c02283b70716160a022c0d303ad00f60078045002a07245ba82e914c600f457d8485034e0dfc14080a900e62db45a98207050e001c1f3827916420d0c1ab846d052a0b64096838d076e15dc4ff866716ba288c54c869303de030c372401581c600ec24f804501c60ba406982db01e200541a1836c802b038c5628027008a0ba4069803d0216127c0868077002a2b7c3b781b3090a03f424484f481c7038c06981d701c6011455a8345104e10ac06988710ede1362071c0e301a2002c160838881c7011413580b1158a0d1c11589b8808b079454583bd022611740d9803d03ca003c207820102a2038c14a853504c216940b781a116420ab402284f48343274c0f28a8b069212140d0829f055e0794291800f02960eda0d0c34b03420ef65ed811283430794007876f02262bec02b83bd02de16940718b6d03420ab411f42958aea15a414a43d380fa075c00583c087a31ac436486dd06021b521e7c7210e4e1c94213877a876b1e843d382330f090096012836d12b50a16278877c829b0a140a683b48797107420d829915fd019e03383b685a70f5416983d686bb2414495899106ba25221dfcad10f55080e02a87f70e0a1b6c3dc87fb04061d8210fc59b043d01be03782b4874b1edc17d86c884bf125c2c784b8843f2f1c28f8631015e28a20b5cb670bf6060c12f816b0236087c1bc43918ab2158425c42ad88c201e453e82ac86e31d443b18a990eb50d96378870715321bfa0eec1dd06c90c2e2bf8790841f14c4297830b0d9d06ee5188a150b46041c42283d281ff199c54c839101fd01160c6820f008a0ab40be82c505922d5201fc1bb007e0efa099c13304b90cae02a80ac83f301540fc400380461754001833901de253a10dc56b09e6086a172cbd511a90ace17284d306e20aca191c001076d0bde1c68a5c84070bf42cb83a50656080a0c8caad05ee1724285865303210c0e06982188513067414487a90f762dbc3ff870700aa1b742c98397023a18e4124876285130f445b78055072a0a245d7832306061b4c3f484db07950c0e51c83030c8d0a2629383cf0e0a1bf4274828906ed0f3e02a83cf147208d432387b90db6181441d43d186ce2b242b58008879f1ec43f4818309b6056a1ccc7e70fde08d43fd438587d20fcc22f846685770e8415d436181a6034401a43378482078a033c3c100ce160a193c40f0bd608fa18fc6e50d660e4c37143198b361322180cb670c8629ca153c8db11da) (ReplayFast.packedGroup 6 0x241c496898b132a133c4a540c5818a05640cd8930818b203448140bf86ba263a05ec0c7011d02a626d84e906b62ca2048c27304e2061c36d408f81222dbc04740918fea1f74048825b0ffa0e6c05487b714460d5c1ac82ff02de090c3f34091811e2d2404840a99692023a048c7f50fba1c0c1ce80550db2062404787b70b32024457e8a2304ee0d5c1ac86030fce17e404783510b4a0c1418c8bc70ffa26dc1b987ee811f1f743fd80a90e06023c3db80bd0fea0d7c51d40bd811e01ec0548703011e1edc3fd87dd053a1f9c274835b0c0e2b943fe408f81521c0c05e824f00aa1b640e5818104de1fec3ee825304821ff404787a509b60aea05ec7dd0ff602a438187f506be094c3fe84db05ce09043d240a98ff602f43ee80950fea015436c867b015102f63ee87fb012a1fd41af80bd0ffa09543db80090a4902f63ee87fb012a1fd41af80550db20e6c3528a230a521edc12287a48153096c3fe40a791e2241c0da88f4813b083c0a2846b0e8902362cd8717028a083c53281e90e39020e04687bc806f0e3c0ba402f8d620bf4381402980c6100c0178082802710e4415880b067a253446f81ed1265003e0098029076e003c06180d301560272009c19d16de004a014c029138210245c34025804a04c40ff8036804b030c0078afb076e199c2c189ff046e039c0128b75014e102c0b640a7801e040c154800706aa09640ff82be813b077c000829d0519026e35a8a5d0d71026601385f68127001c262409181221c0c3fa826f0a4a29741ab838d073e087c3fe40918fea063430e87e7084e1f72047c08f0b0e06743dc408f833a1eea042c26f010a13fc03d80950dd2061c02a8b2712b617fc30183670c6e176439d89b309d2136c3a18259049a0814396815d14ad02160cb84ff06ae048c042407b802a01540808015002608ac4ea82270af22ad401d83fd027a0bcc056403d807a00540db83c9002601ae02a8045958a02b201ec7770efe00244f3835f0ef5004e0638007001e00541db80090f72030c0798013007a199c1b083ab045100f61db8009007a1ee2009c013007b065c04a82af06ce1bc43d787b103be29dc3d982350f75004e25083e70812003c080866715b602d41788143056e13f40a680130f5d00d606f8280801300540048055007a01040228055006a27fa022c00900aa00f40208015046e160c01ac00702022a1c4ea822715e62ad401a404195b208dc1e0403d802a040402a80090372031c57e803d150e275411385730af22ad40db8ac105e6092403c8ba2807b002402a80c715b20054134803d00821b1c02286dd0f961b42022c0550db2096c3588a670c06195427c86d080830bf43d282c305fa180c32a80410ffa1f2c3ee404185fa1f7427c825b0e0500f602a8afd04d21b5c3d187f5007a13c43be8497008217ec2f48645035e08a4272837b04b21fe2020c0550dae299c41d870104b61fe201ec7f50f461b5c57e80b9058617ec2f48ac30509002602a8ae5001200f436d4009802a2b940008041030e164c04a82770c0617e40048707008a1fcc08e83970c721d8c124829d0f52198c3f5404580aa077c5a582ea8013000404a819700aa00241c683a1072a2a8c37f8b4b08b5002600084db0b26061c13b85fd0cd217fc33e809506ee056c2a4855f08da2a1c2b584fd0c3e00241d383570a1a10bc25886ff15e60e62020c09500aa1b7435883a109b6060c0ad86d5150e27541d3821b05a500f60c380950ffe1c142c682770c0617f42ec85f90cd200041d0803d014e1fc201ec05503be2d2c56e4015963601541c38015005a0edc01e8ae50cd500f617e82f90f2603d400380d30b3a1a5a016c0150a7601041d1802d074214f2016c53b012201541c38015008a01ec04f806b0cd601041d18b1b0002024c04c8793000e034c0ef82af047a16a40d8802d06ae0d9c23c8211011e0a2401e4099802a01041d18055070e011403d809f00d619ac048800101260ed42c68187049211e403f847303e1024e5b385fd0cd205ac4188794812301541c3801500820e8c2c68b1b0626069423c407b88f61dfa035c01500820e8c5b386030b96176402a838716360e7c4398a2314ba1e4c1ab81b1017a11e433b805b8092044a020c01500aa0e1c58d8095031a19ac02d804102aa0bf41c6879314460d5c09180d680b72c6c0fd807b002a163402a838701320ff402480c4808b00542c68055070e2c6c03587930122025433582fd008201ec022809313b2199402d8357009202d454887d28127024400a8055070e01ac3c980950cd60bf4049804081230054035879300aa0e1c0c383b705fa0bec3358001012208cc26d86ef0f160e845a5815b0f1d024656e870505e22d2c15583010fe101ae0638b1a802b2c6c06680150a7601ac3bb87b900aa0e1c58d84ad01221bc404d87b5076e0e943d68b4b00020bc43d984db07420aac08e852706ea19043438a0c81370bf40c281a50ea1024600a80a903a5005612d806b0eee2c6c00a87b7000e034c21f401584b211e402a806b0eee038c3dc878709d60e1c5ee8091095a163c00a80ed158a06bc07d866b04ce209437880f109d61a7c350844301ca194432786530be6175c2e480c902be058404d809d017e08942d7821501c21e840a08a6b144903ee2cf861e81db12b437880f10d3e1a8402a80ad0f5a))) (q (q (ReplayFast.packedGroup 6 0x15d400640598b46024a02ac2890a2a191c302805480af003c4674041804e2b9405140258062115c031801900a216bc2dd85e307ca047c0c54013866215042b18058802300441ab825304b201041ab8013022e14fa009c25304b2010424f8163076d00460128259049a096c00883ed00262e0c0138b1303a20cac3498ac51742015c034806716162d8202bc80b10560ce421c4013804a0044107802704b608bc58981a90026015c0d4808d0d25015e5898259049a009c50882d68027017c04e401184b209341298357004e166c18c8a3f01060cac29980570022004c1b7831116261a4a009c59b004e14cc177807d071a1cfc038801301360c941e740838b36020c0554025810a009405680ab815604c4006c44103760032056c0250b36020e250811714a1009612d825304b20d5c013859b0a660092020c07309dd004e009874b0e62048439340258fba1f6c05680250082279a012c6f3004a020c04540ad80e6140a042c357010a09641f6807304a6140a042c027028a03dc1c6825304b61bec3ee87db0116009c2cd87db004a288c2998084801309bc0044007800e0f2a055c00702e5028e00381fc8133001c2604079800e2bfa03ac14702b901be013882880af02c4315404796de009a01fc19f062900b60e68074804f00fc0038027005a0364203832b0b4a011a020c08f006705ec17e87da805b010401f8007004e2bfc0168bad016a02ac0194041805a01040528a63007e009c2078047800e12445c88802808300fc01380070a122bfc1418033800e00b406880be805b001c195803f004e0e142078490804f009c01f800704ca003c016402f82ce2002016c007065600b456d8041014a11f4245854d0aa20f1401782f30e6a05c40b48042805f153402080a50aa20f1401689bf0926001c047832b15b6009c02081c504b600fc236811304060ec41ab817f00de015c4888433162600244a888cf0066254a016c47d091601040528ab502da001c1958299014a011c55a89d50171009e013848b08fa1d12013c041007e001c10780af065612ac2aa821f09260d5c217825b08da023c02b89ef048e05fc0b28a6f004e12cc104802f05fa0e4c0164027804e1df43f687a302421d7202bc06f177a015c480870080df1d443bb803b064a1ed2020c03f000e1554020886d0fc60a8c10f4041800e1134051807d007e0cac12d808f076e01e40598099059210d44af88eb0082094c03740a3800e02f201fc0ad034a07dc05180070656284c01f40a3891e001c0d280a3025601f439f80c506ae01ac391873d019e0d3401b40ab814a02ac58c40a3800e069419582e9076e2c4c0fb81ab1426032405180b3007e0ae40df81070bb5032606a800c818b003c08940bf80fa02f603883b6817312ac2c040ad88fe12343df40ab8ee6029600781d681230244483406580ca23da048c321076d015602a8090805f0154017409b80aa026a020c0550081028e02a83d28133015456c409780aa036a042c055063d01e602a838080ef0154171407380aa02e2038c055078101be02a85f080d30154270406780aa0ad202fc05503e9015e02a86cc808b01545bc403b80aa1b2201cc0550db900de02a86b6806b0154361402d80aa1b52013c0550dad009602a86ca8027015435c4011942a06f2007c0111626004c01d8027001e0edc0008333145a00b2007c045076e009401a8055015a0b7c013801100ce031401b8b130026003c085810d007602f401688e112be254452784b10c12258430a82c500720f0a022c0c5021600ec1134027804a069402a8025006a03141b5803b008a02b41b4801100ce00dc589801300ae003c085810d004e1b3c5c183b7017201dc06e837f00be0eb412581e301d20c44284843910160b34415405f905200e427a4011806e155401d80c5004a2c4c01a806700be0edc085810d00aa00445628ae501720b5c1e380790272202c41580dd059a10e2033c0c500aa01a401b802716f6017e0d28024806f003c061803680730154038813515bd00de5898039006e23dc4b18951004a031403480a3027100de0628055007201a45898025178a003c013803b00be0dac36787db015a069404b80bf04b62a5c01b405f818a2c4c5e28013007614f4191810880732c4c0128bc5007603140078013004e015402b81e705ba0c8c08480390a7a23dc4ae886111c100e65c186cf015e0b3a009c025001e0314013803b033a26fc2d081a504a2004c01c80671626017a033c05500d2025a02fcbc50332146c05f4013818a04340858025034a00ec02a819d15f6011419b80ad04a226fc2d0856d00ae009c589801300ee27141768849014a2c5c57f82d6802701bc162801301720eda01cc025137e15a40ce80c5021a27bc02b8027041a01cc0bc836c804b009401ac00f0185009606280550132009c02f8039004a015405582a9033a26fc1288241015a15b401a40258192009403380550e821ce439980850d6d032600783ba80cf03141b58025804e0154007803b00fa019a007c02703aa102c5838b5b019211341b1849d001e015456b8024819307541e640c5818a00ec109800d0a41031601d8a2d16260cbc06281d508162d6c22681ff035a07ac0f98201095a00840ab8951126a1d244b040c58a0a031447b895112822dc44b140c5865e0bd40628023014e242a062c07d018a) (ReplayFast.packedGroup 6 0x26002836b06ae0022002c00b040200140d28071001a2c4c008807d076d001612c8257001e07fc089836b000a018a008c1ff001e21fc0f9897111d6241c46a802912750026001807309dd001e001808e800b2c4c037400396260014001833300660eda002c00306660c8a001c003018a009c20781eb000a001c1b58362800b000c062800f006d000e007800916260044006800312ea250c4688401003600145e280b712dd00160048b130022000c468801b128603840f58153058e019c4b3806104fe00fc491813b085a0734017400380122c4c008800d000610b401781cd0031000e0f5802308060a3c3098003026e019c030827b0eea04ec0e28005067203ac46c803f12610046015800d03d6232447c890b11ea007413d840303461344149890502a60b1c0fc806900ce0edc02e88fd00c22694304861504760f9415888fb08260142002c403144e00140708633119900260098b110022005402c800f001200840128017038e1a3200bc01100b2003400b80590772249410b401791c6250c4918017006216ec2e7804b00fe03ba00ac00f00120044062800d1626021c00f802103b61a4c1538025039a00b40eb801512ea141c325882712c9005600a828e805b07343a0850712ea00542b2402580322342009c00f0012102c20883f90022007c0ed82a7002625d446c8565039a0056309801500a5004e20883390a0e23440d4879c80130024024805e80130024006802d120e01940098025121500b647a801100b223c4516821d0069002600880c5001a00b403881a7001100d6464882f006900262058b0d001202145e285530a9e0202016c00d018a2c4c043800f0042241c464890b04161a4c0e6864b014e209c47d401f80260064009800d1626007c01c88eb11da00b40cd40399412184c001807f00990066466833d11b1004e0068087162623444b888e312ea00642838943161219e42e9881911f10046062801306d60042012c401004a19e43088a0905220074460402587be11cc04c401580fe000a009c00d00130004239800a8003002c01c80130ff2025438380150f76165c0008009004a0ecc1fa8797071a08c41898743034a1d8a012c01500f60002004cb6f0011000600a87bb00261fe404a87070072002c41b85ff0c6e00940418b6f0ffe00045a587f3072e0a743f5835b060e13a419f829700a9009600a87bb0072002c41b86010cda180c2fc80130ff202543838025167619241c887d50f022d2c17887f305561f8408e839706e9009600987f9004a2dbc3ff4025802a1eec01c800b106e180c2ec85ff0c6e165c00987f9012a1c1c0c084350e86015c02487e1034a04543b187eb00fe0c4c274835b00ea2ca200ac013033a1fe2009c3c900260c3c00a40138026063c01283570792024a012c025002b004c5a48014804b0f24187838d02220ea200ac00b00720bf452e87ba80271ffc009803d0075004e00980410029004e3cb87ff0072002c17e8189004a10d4009803d86be1f82012c7ff001600e417e8189079200943c0803d0f76018c05a81950086110c023865302c203e42e480cb02fa012450f404386ae048c0bb403d804a1e043ff84eb007206241e4808d0bfe17cc01e81610142088c0c987d4807b00e400582fd0d220d5c2ca805b065100963ff800b0b2a00e417e818907921aa43538497013e00f43dd808d06521f9409386730b7217ec218843303da17a42fa8025017500f63ff803d06ae05dc08189da807b002c24b84eb04c6165401c82fd03121aa4353844300260c9425186510c9a10c4219867d066a143c22984cd08ed00ee01c800b05fa1ffc22186590c0a19342f48189007a26c400987bb085e10d43a1822d0f02027c01d80ba807b00e400582fd0ffe110c32c8605007a0d3c3dd8041849e1d8c022804304a21c1a01ec03900160bf43ff84430ca619b432685e90e8600f404f80bb0082097a01ec781045a00f2023c4eb0072002c17e84430ca217cc1e48223035e01aa022c2510619010e01c808b00150106217803b835e029201bc037076e009c0ce81c5005e00ec507807b06d6009a01dc1c51626009c0ce803b00820dac0044041919e257c4a883ff00a500de5898027033a00dc020833302f501061b5807a806f2884023402f806e013c013819d081e0104510806d005607fc022802f00f2026c0a7808913ae010c2b58104805f0b44013825b0a9a1544034810f07b6070c23e802e809f2c4c005800d076e0b9404884b112e2100c3198005059a265201bc3b703ae025c04e89af006e288400682e5096225c449681db15dd00de0eb809d135e025c1db8037001a12c44b88403009d00de0eb8037008f009c0ce83b7141e011c03d409d83ae025c1db81ff013a12c4100800c813b23ac0608036809f2354475804f1259023e03983b6806700cc005c00b011d026e005832680d7002c035409980161f7204bc00b0e7d024e005809680e7002c039408d801609d2042c00b094d020e005831c80fb12c4006402983da00a2038c00b0899018e005832a80bf003c464405185be0a92006c00b001e235c4b0800d038a07340e389930eda24ba006c909001e235c00d8b1312e6003430985c100a200141668996801b25cc48489cd132d002e589800f001a031c0058a07018501662058128801b168c00680991706003602c80c70942)) (q (ReplayFast.packedGroup 1 0x312001c005000d0006001800915ca0dac1b3809500010026004800a8003001403b807b0ea21d84000875701521d62005c005000601cc1ab807b062d) (ReplayFast.packedGroup 0 0x1819d0002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16391 : (runProg 6 (evenMask 217) (s16391,get4 s16391 0) p16391).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4429 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4431 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  intro h24 h36 h74 h76 h82 h88 h90 h92 h94 h100 h102 h104 h106
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u89 := (R u94 (R u90 (R u82 Z1319 82) 90) 94)
  have u122 := (R u94 (R u90 (R u82 Z1332 82) 90) 94)
  have u30 := (R u94 Z1500 94)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s16391 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5818 u106 106),(R u1 Z4 1),(R u1 Z4 1)⟩,(R u94 (R u82 Z1120 82) 94),(R u49 Z2546 49),Z3617⟩,⟨⟨(R Z270 u38 38),(R (R Z6391 u24 24) u88 88),(R Z270 u38 38),(R Z270 u38 38)⟩,(R u49 (R u1 Z1679 1) 49),Z2790,Z3864⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R (R Z7089 u24 24) u74 74) u88 88),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,(R (R Z2052 u36 36) u38 38),Z3073,(R (R Z5153 u36 36) u100 100)⟩,⟨⟨(R u15 Z760 15),(R (R (R Z7549 u24 24) u88 88) u104 104),(R u15 Z760 15),(R u15 Z760 15)⟩,Z2339,(R u127 Z3261 127),(R (R Z5472 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5858,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1349,(R u113 Z2624 113),Z3666⟩,⟨⟨(R u15 Z309 15),Z6611,(R u15 Z309 15),(R u15 Z309 15)⟩,(R Z1812 u100 100),(R u127 Z2841 127),(R (R Z4515 u36 36) u100 100)⟩,⟨⟨(R u15 Z634 15),(R (R (R Z7308 u24 24) u88 88) u92 92),(R u15 Z634 15),(R u15 Z634 15)⟩,Z2143,(R (R Z3121 u92 92) u122 122),Z5211⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z7685 u92 92),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,Z2367,(R u127 Z3294 127),(R (R Z5653 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z6076 u104 104),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u94 (R u90 Z1527 90) 94),Z2684,Z3733⟩,⟨⟨Z366,(R (R Z6717 u24 24) u88 88),Z366,Z366⟩,(R u102 Z1956 102),(R Z2907 u88 88),(R Z4806 u106 106)⟩,⟨⟨Z693,(R (R (R (R Z7489 u24 24) u88 88) u89 89) u92 92),Z693,Z693⟩,Z2212,Z3182,(R (R Z5275 u36 36) u100 100)⟩,⟨(R Z967 u81 81),(R u127 (R u79 Z2437 79) 127),Z3359,(R Z5735 u106 106)⟩⟩,⟨⟨⟨Z194,(R (R Z6240 u24 24) u88 88),Z194,Z194⟩,(R u63 (R u15 Z1569 15) 63),(R u113 Z2733 113),Z3794⟩,⟨⟨(R u1 Z414 1),(R (R (R Z6947 u24 24) u88 88) u92 92),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1978,(R Z2990 u26 26),(R Z4883 u106 106)⟩,⟨⟨(R u15 Z735 15),(R (R (R Z7510 u24 24) u88 88) u92 92),(R u15 Z735 15),(R u15 Z735 15)⟩,(R Z2263 u36 36),(R u63 Z3238 63),(R (R Z5380 u36 36) u100 100)⟩,⟨Z1063,(R u49 Z2514 49),Z3498,(R (R (R Z5773 u36 36) u100 100) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5824,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1171,(R u113 Z2570 113),Z3632⟩,⟨⟨(R u102 Z282 102),(R (R (R Z6399 u24 24) u88 88) u122 122),(R u102 Z282 102),(R u102 Z282 102)⟩,(R u113 (R u65 Z1705 65) 113),(R u102 Z2795 102),Z3874⟩,⟨⟨(R u79 Z557 79),(R (R (R Z7093 u24 24) u74 74) u88 88),(R u79 Z557 79),(R u79 Z557 79)⟩,Z2104,Z3087,(R Z5165 u106 106)⟩,⟨⟨(R u15 Z767 15),(R (R Z7557 u24 24) u88 88),(R u15 Z767 15),(R u15 Z767 15)⟩,Z2345,(R u63 Z3266 63),(R Z5601 u106 106)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5869,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R Z1389 u89 89) u92 92),(R u113 Z2635 113),Z3689⟩,⟨⟨(R u79 Z334 79),(R Z6636 u104 104),(R u79 Z334 79),(R u79 Z334 79)⟩,Z1817,(R u127 Z2850 127),(R (R Z4587 u36 36) u100 100)⟩,⟨⟨(R u79 Z648 79),(R (R Z7315 u24 24) u88 88),(R u79 Z648 79),(R u79 Z648 79)⟩,Z2147,(R u63 Z3128 63),(R (R Z5237 u36 36) u100 100)⟩,⟨⟨(R u90 (R u82 Z905 82) 90),(R Z7758 u122 122),(R u90 (R u82 Z905 82) 90),(R u90 (R u82 Z905 82) 90)⟩,Z2378,(R u127 Z3298 127),(R (R Z5671 u36 36) u100 100)⟩⟩,⟨⟨⟨Z141,(R (R (R Z6114 u24 24) u74 74) u88 88),Z141,Z141⟩,(R u94 (R u90 Z1531 90) 94),(R Z2696 u100 100),Z3746⟩,⟨⟨(R Z377 u24 24),(R (R (R Z6734 u24 24) u74 74) u88 88),(R Z377 u24 24),(R Z377 u24 24)⟩,(R u102 Z1960 102),(R (R Z2911 u88 88) u104 104),(R (R Z4849 u36 36) u100 100)⟩,⟨⟨(R Z697 u30 30),(R (R (R Z7497 u24 24) u88 88) u89 89),(R Z697 u30 30),(R Z697 u30 30)⟩,Z2229,(R Z3202 u30 30),(R Z5297 u106 106)⟩,⟨Z979,Z2454,Z3395,(R (R (R Z5761 u36 36) u100 100) u106 106)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R (R Z6354 u24 24) u88 88) u92 92),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u127 (R u79 Z1595 79) 127),(R u113 Z2745 113),Z3823⟩,⟨⟨(R (R Z455 u74 74) u89 89),(R (R Z6955 u24 24) u88 88),(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,Z2015,(R u63 Z3024 63),(R (R Z5063 u36 36) u100 100)⟩,⟨⟨(R u79 Z744 79),(R (R (R Z7524 u24 24) u88 88) u104 104),(R u79 Z744 79),(R u79 Z744 79)⟩,(R u76 Z2278 76),(R u127 Z3248 127),(R Z5399 u106 106)⟩,⟨(R Z1074 u81 81),(R u113 Z2526 113),Z3536,(R (R Z5777 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5844 u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1180 u88 88),(R u113 (R u82 Z2577 82) 113),Z3639⟩,⟨⟨(R u102 Z289 102),Z6551,(R u102 Z289 102),(R u102 Z289 102)⟩,(R Z1736 u36 36),Z2801,Z3879⟩,⟨⟨(R (R u76 (R Z614 u74 74) 76) u92 92),(R (R (R Z7117 u74 74) u92 92) u122 122),(R (R u76 (R Z614 u74 74) 76) u92 92),(R (R u76 (R Z614 u74 74) 76) u92 92)⟩,(R Z2130 u106 106),Z3095,(R Z5174 u106 106)⟩,⟨⟨(R u79 Z788 79),(R (R (R Z7563 u24 24) u88 88) u122 122),(R u79 Z788 79),(R u79 Z788 79)⟩,Z2351,(R u63 Z3270 63),(R (R Z5613 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5959 u74 74),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1399,Z2652,Z3699⟩,⟨⟨(R u79 Z343 79),Z6667,(R u79 Z343 79),(R u79 Z343 79)⟩,(R Z1894 u38 38),Z2871,(R (R Z4758 u36 36) u100 100)⟩,⟨⟨(R u79 Z659 79),(R (R (R Z7319 u24 24) u88 88) u122 122),(R u79 Z659 79),(R u79 Z659 79)⟩,Z2152,(R u127 Z3152 127),Z5254⟩,⟨Z922,(R u102 Z2389 102),Z3318,(R (R Z5711 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R Z6139 u74 74),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,(R u94 (R u90 Z1538 90) 94),Z2700,Z3760⟩,⟨⟨Z390,(R (R Z6796 u24 24) u88 88),Z390,Z390⟩,(R u102 Z1970 102),(R u49 Z2921 49),(R (R (R Z4861 u36 36) u100 100) u106 106)⟩,⟨⟨(R u94 Z713 94),(R (R (R Z7502 u24 24) u88 88) u92 92),(R u94 Z713 94),(R u94 Z713 94)⟩,Z2238,(R u94 Z3218 94),(R (R Z5363 u36 36) u100 100)⟩,⟨(R u82 Z1000 82),Z2478,Z3417,(R (R Z5765 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z6367 u24 24) u88 88),(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1627 u24 24) u30 30),Z2766,Z3831⟩,⟨⟨(R (R Z482 u12 12) u26 26),(R (R (R Z7054 u24 24) u74 74) u88 88),(R (R Z482 u12 12) u26 26),(R (R Z482 u12 12) u26 26)⟩,(R Z2027 u104 104),(R u127 Z3050 127),(R (R Z5138 u36 36) u100 100)⟩,⟨⟨(R u79 Z748 79),(R (R Z7528 u24 24) u88 88),(R u79 Z748 79),(R u79 Z748 79)⟩,Z2312,(R u127 Z3252 127),Z5411⟩,⟨(R (R (R Z1102 u18 18) u24 24) u30 30),(R u113 Z2531 113),Z3560,(R (R Z5781 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5849 u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1259 u26 26),(R u49 Z2610 49),Z3645⟩,⟨⟨Z300,Z6571,Z300,Z300⟩,(R Z1786 u36 36),(R u63 Z2826 63),Z3886⟩,⟨⟨(R u15 Z620 15),(R Z7159 u74 74),(R u15 Z620 15),(R u15 Z620 15)⟩,Z2135,Z3114,Z5186⟩,⟨⟨(R u79 Z792 79),(R Z7646 u92 92),(R u79 Z792 79),(R u79 Z792 79)⟩,Z2358,(R u63 Z3274 63),(R Z5625 u106 106)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6015,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1447,(R Z2671 u36 36),Z3725⟩,⟨⟨Z353,Z6683,Z353,Z353⟩,(R u102 Z1901 102),(R Z2884 u24 24),Z4780⟩,⟨⟨Z676,(R (R Z7403 u24 24) u88 88),Z676,Z676⟩,Z2156,(R u127 Z3164 127),(R (R (R Z5270 u36 36) u100 100) u106 106)⟩,⟨Z952,(R u63 (R u15 Z2411 15) 63),Z3326,(R (R Z5715 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z6159 u74 74),(R u76 Z178 76),(R u76 Z178 76)⟩,(R u94 (R u90 Z1544 90) 94),(R u49 Z2719 49),Z3764⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R (R Z6805 u24 24) u88 88) u122 122),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,(R (R u102 Z1974 102) u104 104),(R (R Z2961 u89 89) u122 122),(R (R Z4865 u36 36) u100 100)⟩,⟨⟨(R u15 Z728 15),(R (R (R Z7506 u24 24) u88 88) u92 92),(R u15 Z728 15),(R u15 Z728 15)⟩,Z2243,(R u63 Z3232 63),(R (R Z5376 u36 36) u100 100)⟩,⟨Z1023,Z2503,Z3456,(R (R (R Z5769 u36 36) u100 100) u106 106)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z6379 u24 24) u88 88),(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z1657 u88 88) u92 92),Z2781,Z3848⟩,⟨⟨Z512,(R (R (R Z7085 u24 24) u74 74) u88 88),Z512,Z512⟩,Z2039,(R u127 Z3061 127),(R (R Z5149 u36 36) u100 100)⟩,⟨⟨(R u79 Z754 79),(R (R (R Z7538 u24 24) u88 88) u122 122),(R u79 Z754 79),(R u79 Z754 79)⟩,Z2326,(R u127 Z3257 127),(R Z5457 u106 106)⟩,⟨(R u94 Z1110 94),Z2541,Z3613,(R (R Z5785 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5819 u106 106),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u82 Z1121 82),(R u49 Z2547 49),Z3618⟩,⟨⟨(R Z272 u38 38),(R (R Z6392 u24 24) u88 88),(R Z272 u38 38),(R Z272 u38 38)⟩,(R u113 (R u65 Z1695 65) 113),(R u102 Z2791 102),Z3866⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R (R Z7090 u24 24) u74 74) u88 88),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,(R (R Z2056 u36 36) u38 38),Z3084,(R (R Z5154 u36 36) u100 100)⟩,⟨⟨(R u15 Z761 15),(R (R (R Z7550 u24 24) u88 88) u104 104),(R u15 Z761 15),(R u15 Z761 15)⟩,Z2342,(R u127 Z3263 127),(R Z5490 u106 106)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5859,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1366,(R u113 Z2632 113),Z3668⟩,⟨⟨(R u15 Z320 15),Z6615,(R u15 Z320 15),(R u15 Z320 15)⟩,(R Z1813 u100 100),(R u127 Z2846 127),(R (R (R Z4561 u36 36) u100 100) u106 106)⟩,⟨⟨(R u79 Z645 79),(R (R Z7310 u24 24) u88 88),(R u79 Z645 79),(R u79 Z645 79)⟩,Z2144,(R Z3122 u92 92),(R (R Z5212 u36 36) u100 100)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z7752 u104 104),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,(R Z2369 u38 38),(R u127 Z3295 127),(R (R Z5668 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z6083,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u94 Z1528 94),Z2688,Z3735⟩,⟨⟨Z368,(R Z6718 u89 89),Z368,Z368⟩,(R u102 Z1957 102),(R (R Z2908 u88 88) u104 104),(R (R Z4828 u36 36) u100 100)⟩,⟨⟨(R Z694 u30 30),(R (R (R Z7491 u24 24) u88 88) u89 89),(R Z694 u30 30),(R Z694 u30 30)⟩,Z2217,Z3194,(R (R Z5276 u36 36) u100 100)⟩,⟨(R Z969 u81 81),(R u127 (R u79 Z2443 79) 127),Z3380,(R Z5736 u106 106)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z6335,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u63 (R u15 Z1572 15) 63),(R u113 Z2738 113),Z3799⟩,⟨⟨(R u1 Z415 1),(R (R Z6949 u24 24) u88 88),(R u1 Z415 1),(R u1 Z415 1)⟩,Z1980,(R Z2991 u26 26),(R Z4884 u106 106)⟩,⟨⟨(R u15 Z741 15),(R (R (R (R Z7511 u24 24) u88 88) u92 92) u122 122),(R u15 Z741 15),(R u15 Z741 15)⟩,(R (R Z2268 u12 12) u36 36),(R u63 Z3241 63),(R (R Z5381 u36 36) u100 100)⟩,⟨(R Z1070 u81 81),(R u49 Z2515 49),Z3517,(R (R Z5774 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5838 u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,(R Z1176 u88 88),(R u113 (R u82 Z2571 82) 113),Z3633⟩,⟨⟨Z285,(R (R (R Z6400 u24 24) u88 88) u122 122),Z285,Z285⟩,(R (R Z1733 u36 36) u38 38),(R u102 Z2796 102),Z3875⟩,⟨⟨(R u76 Z600 76),(R (R (R (R Z7094 u24 24) u74 74) u88 88) u122 122),(R u76 Z600 76),(R u76 Z600 76)⟩,Z2121,Z3091,Z5167⟩,⟨⟨(R u15 Z768 15),(R (R Z7558 u24 24) u88 88),(R u15 Z768 15),(R u15 Z768 15)⟩,Z2347,(R u63 Z3267 63),(R (R Z5609 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z5870,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,(R (R Z1390 u89 89) u92 92),(R u113 Z2636 113),Z3690⟩,⟨⟨(R u79 Z335 79),(R (R Z6652 u104 104) u122 122),(R u79 Z335 79),(R u79 Z335 79)⟩,Z1871,(R u127 Z2852 127),(R Z4649 u106 106)⟩,⟨⟨(R u79 Z656 79),(R (R Z7316 u24 24) u88 88),(R u79 Z656 79),(R u79 Z656 79)⟩,Z2148,(R u63 Z3137 63),(R Z5240 u106 106)⟩,⟨⟨(R u90 (R u82 Z907 82) 90),(R Z7765 u122 122),(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,(R u102 Z2382 102),(R u127 Z3299 127),(R Z5689 u106 106)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R (R Z6116 u24 24) u74 74) u88 88),(R Z162 u12 12),(R Z162 u12 12)⟩,(R u94 (R u90 Z1532 90) 94),(R Z2697 u100 100),Z3756⟩,⟨⟨(R Z378 u24 24),(R (R Z6765 u24 24) u88 88),(R Z378 u24 24),(R Z378 u24 24)⟩,(R u102 Z1967 102),Z2912,(R Z4852 u106 106)⟩,⟨⟨(R u94 Z705 94),(R (R (R Z7498 u24 24) u88 88) u89 89),(R u94 Z705 94),(R u94 Z705 94)⟩,Z2230,(R Z3203 u30 30),Z5303⟩,⟨Z980,Z2475,Z3397,(R (R Z5762 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z6362 u24 24) u88 88),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u127 (R u79 Z1598 79) 127),Z2750,Z3826⟩,⟨⟨Z466,(R (R Z6956 u24 24) u88 88),Z466,Z466⟩,Z2016,(R u63 Z3025 63),(R Z5066 u106 106)⟩,⟨⟨(R u79 Z745 79),(R (R Z7525 u24 24) u88 88),(R u79 Z745 79),(R u79 Z745 79)⟩,(R u76 Z2287 76),(R u127 Z3249 127),(R Z5400 u106 106)⟩,⟨Z1076,(R u113 Z2527 113),Z3538,(R (R Z5778 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5845 u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1181,Z2594,Z3641⟩,⟨⟨(R u102 Z291 102),Z6555,(R u102 Z291 102),(R u102 Z291 102)⟩,(R Z1737 u38 38),Z2806,Z3880⟩,⟨⟨(R (R u76 (R Z615 u74 74) 76) u92 92),(R Z7131 u74 74),(R (R u76 (R Z615 u74 74) 76) u92 92),(R (R u76 (R Z615 u74 74) 76) u92 92)⟩,(R Z2131 u106 106),Z3096,(R Z5175 u106 106)⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R (R Z7564 u24 24) u88 88),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,Z2352,(R u63 Z3271 63),(R (R Z5614 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5975 u24 24) u88 88),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1401,Z2658,Z3701⟩,⟨⟨(R u79 Z344 79),(R Z6672 u122 122),(R u79 Z344 79),(R u79 Z344 79)⟩,(R Z1896 u38 38),Z2880,(R Z4761 u106 106)⟩,⟨⟨(R u79 Z660 79),(R (R (R Z7398 u24 24) u88 88) u89 89),(R u79 Z660 79),(R u79 Z660 79)⟩,Z2153,(R u127 Z3153 127),(R (R Z5258 u36 36) u100 100)⟩,⟨Z935,Z2390,Z3320,(R (R Z5712 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),(R Z6147 u74 74),(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,(R u94 (R u90 Z1539 90) 94),(R u49 Z2705 49),Z3761⟩,⟨⟨(R Z400 u88 88),(R (R (R Z6799 u24 24) u88 88) u104 104),(R Z400 u88 88),(R Z400 u88 88)⟩,(R (R u102 Z1971 102) u104 104),(R u49 Z2929 49),(R (R Z4862 u36 36) u100 100)⟩,⟨⟨(R u94 Z717 94),(R (R (R Z7503 u24 24) u88 88) u92 92),(R u94 Z717 94),(R u94 Z717 94)⟩,Z2240,(R u94 Z3219 94),(R Z5366 u106 106)⟩,⟨Z1006,Z2479,Z3418,(R (R Z5766 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z6368 u24 24) u88 88),(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R Z1628 u24 24) u30 30),Z2768,Z3832⟩,⟨⟨(R (R Z483 u12 12) u26 26),(R (R (R Z7068 u24 24) u74 74) u88 88),(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,(R Z2028 u104 104),(R u127 Z3051 127),(R Z5141 u106 106)⟩,⟨⟨(R u79 Z751 79),(R (R Z7529 u24 24) u88 88),(R u79 Z751 79),(R u79 Z751 79)⟩,Z2318,(R u127 Z3253 127),Z5414⟩,⟨(R u94 (R u82 Z1107 82) 94),(R u113 Z2534 113),Z3575,(R (R Z5782 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z5850 u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1260 u26 26),(R u113 Z2621 113),Z3661⟩,⟨⟨(R u15 Z302 15),(R Z6576 u104 104),(R u15 Z302 15),(R u15 Z302 15)⟩,(R Z1788 u36 36),(R u127 Z2834 127),(R (R Z4429 u36 36) u100 100)⟩,⟨⟨(R u15 Z621 15),(R (R Z7162 u74 74) u122 122),(R u15 Z621 15),(R u15 Z621 15)⟩,Z2139,(R Z3118 u122 122),Z5187⟩,⟨⟨(R u79 Z793 79),(R Z7650 u92 92),(R u79 Z793 79),(R u79 Z793 79)⟩,Z2360,(R u127 Z3291 127),(R Z5634 u106 106)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z6031 u74 74),(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1470 u30 30),Z2678,Z3726⟩,⟨⟨Z354,Z6691,Z354,Z354⟩,Z1911,Z2886,Z4788⟩,⟨⟨Z682,(R (R Z7408 u24 24) u88 88),Z682,Z682⟩,Z2191,(R u127 Z3165 127),(R (R Z5271 u36 36) u100 100)⟩,⟨(R Z964 u81 81),(R u63 (R u15 Z2417 15) 63),Z3351,(R (R Z5716 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z6163 u74 74),(R u76 Z181 76),(R u76 Z181 76)⟩,(R u94 (R u90 Z1545 90) 94),(R u113 Z2727 113),Z3765⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (R (R Z6887 u24 24) u74 74) u88 88),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,(R u102 Z1975 102),Z2977,(R (R Z4866 u36 36) u100 100)⟩,⟨⟨(R u15 Z730 15),(R (R (R Z7507 u24 24) u88 88) u92 92),(R u15 Z730 15),(R u15 Z730 15)⟩,Z2245,(R u63 Z3233 63),(R (R Z5377 u36 36) u100 100)⟩,⟨Z1025,(R Z2504 u104 104),Z3458,(R (R (R Z5770 u36 36) u100 100) u106 106)⟩⟩,⟨⟨⟨Z247,(R (R Z6383 u24 24) u88 88),Z247,Z247⟩,(R u49 (R u1 Z1669 1) 49),(R u102 Z2782 102),Z3854⟩,⟨⟨(R u15 Z531 15),(R (R (R Z7086 u24 24) u74 74) u88 88),(R u15 Z531 15),(R u15 Z531 15)⟩,Z2040,(R u127 Z3062 127),(R (R (R Z5150 u36 36) u100 100) u106 106)⟩,⟨⟨(R u79 Z755 79),(R (R (R Z7545 u24 24) u88 88) u122 122),(R u79 Z755 79),(R u79 Z755 79)⟩,Z2328,(R u127 Z3258 127),(R (R (R Z5466 u36 36) u100 100) u106 106)⟩,⟨(R u94 Z1111 94),(R u49 Z2542 49),Z3614,(R (R Z5786 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5820 u106 106),(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1153 u24 24),(R u49 Z2549 49),Z3619⟩,⟨⟨Z276,(R (R Z6395 u24 24) u88 88),Z276,Z276⟩,(R u113 (R u65 Z1701 65) 113),(R u102 Z2793 102),Z3868⟩,⟨⟨(R u79 Z550 79),(R (R (R Z7091 u24 24) u74 74) u88 88),(R u79 Z550 79),(R u79 Z550 79)⟩,Z2083,Z3085,(R (R Z5155 u36 36) u100 100)⟩,⟨⟨(R u15 Z762 15),(R (R (R (R Z7551 u24 24) u88 88) u104 104) u122 122),(R u15 Z762 15),(R u15 Z762 15)⟩,Z2343,Z3264,(R (R Z5588 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5863,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1367,(R u113 Z2633 113),Z3680⟩,⟨⟨(R u79 Z328 79),Z6623,(R u79 Z328 79),(R u79 Z328 79)⟩,(R Z1814 u100 100),(R u127 Z2847 127),(R (R (R Z4564 u36 36) u100 100) u106 106)⟩,⟨⟨(R u79 Z646 79),(R (R Z7311 u24 24) u88 88),(R u79 Z646 79),(R u79 Z646 79)⟩,Z2145,(R (R Z3123 u92 92) u122 122),Z5216⟩,⟨⟨(R u90 (R u82 Z901 82) 90),(R (R Z7753 u104 104) u122 122),(R u90 (R u82 Z901 82) 90),(R u90 (R u82 Z901 82) 90)⟩,(R Z2370 u38 38),(R u127 Z3296 127),(R (R Z5669 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6087,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u94 Z1529 94),Z2691,Z3739⟩,⟨⟨(R Z374 u24 24),Z6721,(R Z374 u24 24),(R Z374 u24 24)⟩,(R u102 Z1958 102),(R (R Z2909 u88 88) u104 104),(R Z4831 u106 106)⟩,⟨⟨(R Z695 u30 30),(R (R (R (R Z7494 u24 24) u88 88) u89 89) u104 104),(R Z695 u30 30),(R Z695 u30 30)⟩,Z2223,(R Z3200 u30 30),(R Z5294 u106 106)⟩,⟨Z970,(R u127 (R u79 Z2446 79) 127),Z3392,Z5743⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R (R Z6350 u24 24) u88 88) u89 89),(R u1 Z201 1),(R u1 Z201 1)⟩,(R u63 (R u15 Z1573 15) 63),(R u113 Z2739 113),Z3810⟩,⟨⟨(R u65 Z447 65),(R (R Z6950 u24 24) u88 88),(R u65 Z447 65),(R u65 Z447 65)⟩,Z2001,Z3018,(R Z4885 u106 106)⟩,⟨⟨(R u79 Z742 79),(R (R Z7522 u24 24) u88 88),(R u79 Z742 79),(R u79 Z742 79)⟩,Z2274,(R u63 Z3244 63),(R Z5390 u106 106)⟩,⟨(R Z1071 u81 81),(R u49 Z2524 49),Z3528,(R (R Z5775 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5839 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1177 u88 88),(R u113 Z2573 113),Z3635⟩,⟨⟨(R u102 Z286 102),Z6547,(R u102 Z286 102),(R u102 Z286 102)⟩,(R (R Z1734 u36 36) u38 38),(R u102 Z2798 102),Z3876⟩,⟨⟨(R u76 Z609 76),(R (R Z7108 u74 74) u92 92),(R u76 Z609 76),(R u76 Z609 76)⟩,Z2122,Z3092,Z5168⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R (R Z7560 u24 24) u88 88) u122 122),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,Z2348,(R u63 Z3268 63),(R (R (R Z5610 u36 36) u100 100) u106 106)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z5872,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,(R Z1392 u92 92),Z2645,Z3691⟩,⟨⟨(R u79 Z340 79),Z6655,(R u79 Z340 79),(R u79 Z340 79)⟩,(R Z1892 u38 38),Z2859,(R Z4661 u106 106)⟩,⟨⟨(R u79 Z657 79),(R (R Z7317 u24 24) u88 88),(R u79 Z657 79),(R u79 Z657 79)⟩,Z2150,(R u63 Z3140 63),(R (R Z5248 u36 36) u100 100)⟩,⟨⟨(R u82 (R Z913 u81 81) 82),(R (R Z7832 u104 104) u122 122),(R u82 (R Z913 u81 81) 82),(R u82 (R Z913 u81 81) 82)⟩,(R u102 Z2383 102),(R u127 Z3300 127),(R (R Z5709 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R Z6131 u74 74),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,(R u94 (R u90 Z1533 90) 94),(R Z2698 u100 100),Z3758⟩,⟨⟨(R Z379 u24 24),(R (R (R Z6793 u24 24) u88 88) u89 89),(R Z379 u24 24),(R Z379 u24 24)⟩,(R u102 Z1968 102),(R u49 Z2917 49),Z4855⟩,⟨⟨(R u94 Z707 94),(R (R (R Z7499 u24 24) u88 88) u89 89),(R u94 Z707 94),(R u94 Z707 94)⟩,Z2236,(R u94 Z3212 94),(R (R Z5317 u36 36) u100 100)⟩,⟨Z990,Z2476,Z3399,(R (R Z5763 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z6363 u24 24) u88 88),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u127 (R u79 Z1599 79) 127),Z2753,Z3829⟩,⟨⟨Z477,(R (R (R Z6958 u24 24) u88 88) u122 122),Z477,Z477⟩,(R Z2024 u104 104),(R u127 Z3045 127),(R (R Z5078 u36 36) u100 100)⟩,⟨⟨(R u79 Z746 79),(R (R Z7526 u24 24) u88 88),(R u79 Z746 79),(R u79 Z746 79)⟩,(R (R Z2289 u100 100) u106 106),(R u127 Z3250 127),(R Z5402 u106 106)⟩,⟨Z1086,(R u113 Z2528 113),Z3543,(R (R Z5779 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5846 u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1247,(R u49 Z2597 49),Z3642⟩,⟨⟨(R u102 Z293 102),Z6563,(R u102 Z293 102),(R u102 Z293 102)⟩,(R (R Z1762 u100 100) u106 106),(R u63 Z2814 63),Z3881⟩,⟨⟨(R (R u76 Z616 76) u92 92),(R Z7133 u74 74),(R (R u76 Z616 76) u92 92),(R (R u76 Z616 76) u92 92)⟩,(R Z2133 u106 106),Z3097,(R Z5177 u106 106)⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R (R (R Z7565 u24 24) u88 88) u122 122),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,Z2354,(R u63 Z3272 63),(R (R Z5615 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5999,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1403,Z2665,Z3703⟩,⟨⟨(R u79 Z346 79),Z6675,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1897,(R Z2881 u24 24),Z4773⟩,⟨⟨Z669,(R (R (R Z7399 u24 24) u88 88) u92 92),Z669,Z669⟩,Z2154,(R u127 Z3162 127),(R Z5261 u106 106)⟩,⟨Z941,(R Z2397 u106 106),Z3321,(R (R Z5713 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z6148 u74 74),(R u76 Z172 76),(R u76 Z172 76)⟩,(R u94 Z1542 94),(R u49 Z2706 49),Z3762⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z6803 u24 24) u88 88),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,(R (R u102 Z1972 102) u104 104),(R u113 Z2952 113),(R (R Z4863 u36 36) u100 100)⟩,⟨⟨(R Z719 u74 74),(R (R (R Z7504 u24 24) u88 88) u92 92),(R Z719 u74 74),(R Z719 u74 74)⟩,Z2241,(R u94 Z3223 94),(R (R Z5374 u36 36) u100 100)⟩,⟨(R u82 Z1012 82),(R Z2501 u104 104),Z3420,(R (R Z5767 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z6371 u24 24) u88 88),(R u65 Z237 65),(R u65 Z237 65)⟩,(R Z1629 u30 30),(R Z2776 u38 38),Z3842⟩,⟨⟨(R Z484 u26 26),(R (R (R (R Z7082 u24 24) u74 74) u88 88) u89 89),(R Z484 u26 26),(R Z484 u26 26)⟩,Z2029,(R u127 Z3056 127),Z5143⟩,⟨⟨(R u79 Z752 79),(R (R (R Z7530 u24 24) u88 88) u122 122),(R u79 Z752 79),(R u79 Z752 79)⟩,Z2319,(R u127 Z3254 127),(R (R Z5433 u36 36) u100 100)⟩,⟨(R u82 Z1108 82),(R u113 Z2535 113),Z3589,(R (R Z5783 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5855,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1343,(R u113 Z2622 113),Z3663⟩,⟨⟨(R u15 Z305 15),Z6595,(R u15 Z305 15),(R u15 Z305 15)⟩,(R Z1789 u36 36),(R u127 Z2837 127),(R (R Z4431 u36 36) u100 100)⟩,⟨⟨(R u15 Z622 15),(R (R Z7169 u74 74) u122 122),(R u15 Z622 15),(R u15 Z622 15)⟩,Z2141,(R (R Z3119 u92 92) u122 122),Z5189⟩,⟨⟨(R u79 Z794 79),(R (R Z7651 u92 92) u122 122),(R u79 Z794 79),(R u79 Z794 79)⟩,Z2361,(R u127 Z3292 127),(R Z5636 u106 106)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z6047 u24 24) u88 88),(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1471 u30 30),Z2680,Z3727⟩,⟨⟨Z357,Z6695,Z357,Z357⟩,Z1923,Z2896,(R (R Z4789 u36 36) u100 100)⟩,⟨⟨Z689,(R (R (R Z7410 u24 24) u88 88) u122 122),Z689,Z689⟩,Z2203,(R u127 Z3166 127),(R (R Z5273 u36 36) u100 100)⟩,⟨(R Z965 u81 81),(R u63 (R u15 Z2420 15) 63),Z3352,(R Z5733 u106 106)⟩⟩,⟨⟨⟨(R u76 Z184 76),(R (R Z6168 u74 74) u122 122),(R u76 Z184 76),(R u76 Z184 76)⟩,(R u94 Z1550 94),(R u113 Z2731 113),Z3773⟩,⟨⟨Z406,(R (R Z6918 u24 24) u88 88),Z406,Z406⟩,(R (R u102 Z1976 102) u104 104),(R Z2988 u26 26),(R (R Z4867 u36 36) u100 100)⟩,⟨⟨(R u15 Z731 15),(R (R (R Z7508 u24 24) u88 88) u92 92),(R u15 Z731 15),(R u15 Z731 15)⟩,Z2248,(R u63 Z3235 63),(R (R Z5378 u36 36) u100 100)⟩,⟨Z1046,(R Z2505 u104 104),Z3460,(R (R (R Z5771 u36 36) u100 100) u106 106)⟩⟩,⟨⟨⟨Z258,(R (R Z6388 u24 24) u88 88),Z258,Z258⟩,(R u49 (R u1 Z1675 1) 49),(R u102 Z2787 102),Z3860⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R (R Z7087 u24 24) u74 74) u88 88),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,Z2050,(R u127 Z3063 127),(R (R Z5151 u36 36) u100 100)⟩,⟨⟨(R u79 Z757 79),(R (R (R Z7546 u24 24) u88 88) u104 104),(R u79 Z757 79),(R u79 Z757 79)⟩,Z2329,(R u127 Z3259 127),(R (R Z5469 u36 36) u100 100)⟩,⟨Z1112,(R u49 Z2543 49),Z3615,(R (R Z5787 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5821 u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,(R Z1154 u24 24),(R u113 Z2568 113),Z3620⟩,⟨⟨(R u102 Z277 102),(R (R (R Z6398 u24 24) u88 88) u122 122),(R u102 Z277 102),(R u102 Z277 102)⟩,(R u113 (R u65 Z1704 65) 113),Z2794,Z3873⟩,⟨⟨(R u79 Z555 79),(R (R (R Z7092 u24 24) u74 74) u88 88),(R u79 Z555 79),(R u79 Z555 79)⟩,Z2084,Z3086,(R (R Z5156 u36 36) u100 100)⟩,⟨⟨(R u15 Z766 15),(R (R (R Z7556 u24 24) u88 88) u122 122),(R u15 Z766 15),(R u15 Z766 15)⟩,Z2344,(R u63 Z3265 63),(R (R Z5598 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z5865,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,(R (R Z1388 u89 89) u92 92),(R u113 Z2634 113),Z3684⟩,⟨⟨(R u79 Z331 79),(R Z6632 u104 104),(R u79 Z331 79),(R u79 Z331 79)⟩,(R Z1815 u100 100),(R u127 Z2849 127),(R (R Z4585 u36 36) u100 100)⟩,⟨⟨(R u79 Z647 79),(R (R (R Z7313 u24 24) u88 88) u104 104),(R u79 Z647 79),(R u79 Z647 79)⟩,Z2146,(R u63 Z3127 63),Z5218⟩,⟨⟨(R u90 (R u82 Z904 82) 90),Z7755,(R u90 (R u82 Z904 82) 90),(R u90 (R u82 Z904 82) 90)⟩,(R u102 Z2376 102),(R u127 Z3297 127),(R (R Z5670 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6095,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u94 Z1530 94),(R Z2694 u100 100),Z3741⟩,⟨⟨(R Z376 u24 24),(R Z6730 u122 122),(R Z376 u24 24),(R Z376 u24 24)⟩,(R u102 Z1959 102),(R (R Z2910 u88 88) u104 104),(R (R Z4839 u36 36) u100 100)⟩,⟨⟨(R Z696 u30 30),(R (R (R Z7496 u24 24) u88 88) u89 89),(R Z696 u30 30),(R Z696 u30 30)⟩,Z2224,(R Z3201 u30 30),(R Z5296 u106 106)⟩,⟨Z978,(R u127 (R u79 Z2447 79) 127),Z3394,Z5747⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R (R Z6352 u24 24) u88 88) u89 89),(R u1 Z213 1),(R u1 Z213 1)⟩,(R u127 (R u79 Z1589 79) 127),(R u113 Z2743 113),Z3813⟩,⟨⟨(R u65 Z450 65),(R (R Z6951 u24 24) u88 88),(R u65 Z450 65),(R u65 Z450 65)⟩,Z2002,(R u63 Z3023 63),(R Z4887 u106 106)⟩,⟨⟨(R u79 Z743 79),(R (R Z7523 u24 24) u88 88),(R u79 Z743 79),(R u79 Z743 79)⟩,(R u76 Z2275 76),(R u63 Z3247 63),(R Z5398 u106 106)⟩,⟨(R Z1072 u81 81),(R u113 Z2525 113),Z3531,(R (R Z5776 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5843 u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1179 u88 88),(R u113 (R u82 Z2574 82) 113),Z3637⟩,⟨⟨(R u102 Z288 102),Z6548,(R u102 Z288 102),(R u102 Z288 102)⟩,(R (R Z1735 u36 36) u38 38),(R u102 Z2799 102),Z3878⟩,⟨⟨(R (R u76 (R Z612 u74 74) 76) u92 92),(R (R Z7112 u74 74) u92 92),(R (R u76 (R Z612 u74 74) 76) u92 92),(R (R u76 (R Z612 u74 74) 76) u92 92)⟩,Z2128,Z3094,(R Z5173 u106 106)⟩,⟨⟨(R u79 Z787 79),(R (R Z7561 u24 24) u88 88),(R u79 Z787 79),(R u79 Z787 79)⟩,Z2349,(R u63 Z3269 63),(R (R Z5612 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5922,(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z1393 u89 89),Z2647,Z3697⟩,⟨⟨(R u79 Z341 79),Z6663,(R u79 Z341 79),(R u79 Z341 79)⟩,(R Z1893 u38 38),Z2860,Z4680⟩,⟨⟨(R u79 Z658 79),(R (R Z7318 u24 24) u88 88),(R u79 Z658 79),(R u79 Z658 79)⟩,Z2151,(R u127 Z3151 127),(R Z5251 u106 106)⟩,⟨⟨Z917,(R Z7839 u122 122),Z917,Z917⟩,(R u102 Z2388 102),Z3317,(R (R (R Z5710 u36 36) u100 100) u106 106)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z6132 u74 74),(R Z164 u36 36),(R Z164 u36 36)⟩,(R u94 (R u90 Z1537 90) 94),(R Z2699 u100 100),Z3759⟩,⟨⟨Z380,(R (R (R Z6794 u24 24) u88 88) u92 92),Z380,Z380⟩,(R u102 Z1969 102),(R u49 Z2920 49),(R (R Z4860 u36 36) u100 100)⟩,⟨⟨(R u94 Z711 94),(R (R (R (R Z7500 u24 24) u88 88) u89 89) u122 122),(R u94 Z711 94),(R u94 Z711 94)⟩,Z2237,(R u94 Z3213 94),(R (R Z5342 u36 36) u100 100)⟩,⟨(R u82 Z999 82),Z2477,Z3412,(R (R Z5764 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z6364 u24 24) u88 88),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1606,Z2757,Z3830⟩,⟨⟨(R (R Z480 u12 12) u26 26),(R Z6972 u92 92),(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,(R Z2025 u104 104),(R u127 Z3049 127),(R (R Z5117 u36 36) u100 100)⟩,⟨⟨(R u79 Z747 79),(R (R Z7527 u24 24) u88 88),(R u79 Z747 79),(R u79 Z747 79)⟩,Z2303,(R u127 Z3251 127),Z5408⟩,⟨(R (R Z1100 u24 24) u30 30),(R u113 Z2530 113),Z3553,(R (R Z5780 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),(R Z5847 u106 106),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,Z1254,(R u49 Z2598 49),Z3644⟩,⟨⟨Z294,(R Z6568 u122 122),Z294,Z294⟩,Z1765,(R u63 Z2815 63),Z3885⟩,⟨⟨(R (R u76 (R Z617 u74 74) 76) u92 92),(R (R Z7136 u74 74) u122 122),(R (R u76 (R Z617 u74 74) 76) u92 92),(R (R u76 (R Z617 u74 74) 76) u92 92)⟩,(R Z2134 u106 106),Z3105,Z5183⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R (R (R Z7566 u24 24) u88 88) u122 122),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,Z2355,(R u63 Z3273 63),(R (R Z5616 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z6011,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1412,(R Z2670 u36 36),Z3719⟩,⟨⟨Z349,Z6679,Z349,Z349⟩,(R u102 Z1899 102),(R Z2883 u24 24),(R (R Z4774 u36 36) u100 100)⟩,⟨⟨Z671,(R (R Z7401 u24 24) u88 88),Z671,Z671⟩,Z2155,(R u127 Z3163 127),(R (R Z5269 u36 36) u100 100)⟩,⟨Z948,Z2401,Z3324,(R (R Z5714 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u76 Z175 76),(R Z6155 u74 74),(R u76 Z175 76),(R u76 Z175 76)⟩,(R u94 (R u90 Z1543 90) 94),(R u49 Z2707 49),Z3763⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R Z6804 u24 24) u88 88),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,(R (R u102 Z1973 102) u104 104),(R u113 Z2955 113),(R (R Z4864 u36 36) u100 100)⟩,⟨⟨(R u15 Z726 15),(R (R (R (R Z7505 u24 24) u88 88) u92 92) u104 104),(R u15 Z726 15),(R u15 Z726 15)⟩,Z2242,(R Z3224 u122 122),(R (R (R Z5375 u36 36) u100 100) u106 106)⟩,⟨(R (R Z1021 u88 88) u92 92),(R Z2502 u104 104),Z3452,(R (R (R Z5768 u36 36) u100 100) u106 106)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R (R Z6375 u24 24) u88 88) u104 104),(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z1630 u24 24) u30 30),(R Z2778 u38 38),Z3847⟩,⟨⟨(R (R Z485 u12 12) u26 26),(R (R (R (R Z7083 u24 24) u74 74) u88 88) u92 92),(R (R Z485 u12 12) u26 26),(R (R Z485 u12 12) u26 26)⟩,Z2038,(R u127 Z3057 127),Z5144⟩,⟨⟨(R u79 Z753 79),(R (R Z7535 u24 24) u88 88),(R u79 Z753 79),(R u79 Z753 79)⟩,Z2321,(R u127 Z3255 127),(R (R Z5454 u36 36) u100 100)⟩,⟨(R u82 Z1109 82),(R u113 (R Z2540 u81 81) 113),Z3591,(R (R Z5784 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z5856,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1344,(R u113 Z2623 113),Z3665⟩,⟨⟨(R u15 Z308 15),Z6607,(R u15 Z308 15),(R u15 Z308 15)⟩,Z1808,(R u127 Z2840 127),(R (R Z4513 u36 36) u100 100)⟩,⟨⟨(R u15 Z630 15),(R (R (R Z7307 u24 24) u88 88) u89 89),(R u15 Z630 15),(R u15 Z630 15)⟩,Z2142,(R (R Z3120 u92 92) u122 122),(R (R Z5198 u36 36) u100 100)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z7677 u92 92) u122 122),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,Z2364,(R u127 Z3293 127),(R Z5637 u106 106)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6067,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1499 u89 89),Z2682,Z3729⟩,⟨⟨Z360,(R Z6713 u74 74),Z360,Z360⟩,(R u102 Z1955 102),(R Z2906 u104 104),(R Z4792 u106 106)⟩,⟨⟨(R Z692 u30 30),(R Z7424 u92 92),(R Z692 u30 30),(R Z692 u30 30)⟩,Z2210,Z3177,(R (R Z5274 u36 36) u100 100)⟩,⟨(R Z966 u81 81),(R u63 (R u15 Z2421 15) 63),Z3357,(R Z5734 u106 106)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z6238 u24 24) u88 88),(R Z190 u100 100),(R Z190 u100 100)⟩,(R u63 (R u15 Z1563 15) 63),(R u113 Z2732 113),Z3793⟩,⟨⟨(R u1 Z408 1),(R (R (R Z6946 u24 24) u88 88) u89 89),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1977,(R Z2989 u26 26),(R Z4876 u106 106)⟩,⟨⟨(R u15 Z732 15),(R (R (R Z7509 u24 24) u88 88) u92 92),(R u15 Z732 15),(R u15 Z732 15)⟩,Z2254,(R u63 Z3237 63),(R (R Z5379 u36 36) u100 100)⟩,⟨Z1048,(R u49 Z2511 49),Z3465,(R (R (R Z5772 u36 36) u100 100) u106 106)⟩⟩,⟨⟨⟨Z261,(R (R Z6389 u24 24) u88 88),Z261,Z261⟩,(R u49 (R u1 Z1678 1) 49),(R u102 Z2789 102),Z3861⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R (R (R Z7088 u24 24) u74 74) u88 88) u104 104),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,(R (R Z2051 u36 36) u38 38),Z3071,(R (R Z5152 u36 36) u100 100)⟩,⟨⟨Z758,(R (R (R Z7547 u24 24) u88 88) u104 104),Z758,Z758⟩,Z2330,(R u127 Z3260 127),(R (R Z5471 u36 36) u100 100)⟩,⟨(R u94 (R u82 Z1119 82) 94),(R u49 Z2544 49),Z3616,(R (R Z5788 u36 36) u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16391 ok16391)
