import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s38303 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490077) (lf 8117459179931387346952) (lf 57349)) (node (lf 51129237020685) (lf 927848738507571264) (lf 990885382684540970) (lf 51129237020685)) (node (lf 1564847) (lf 1008926174573494362) (lf 1564847) (lf 1564847)) (node (lf 16040911047) (lf 1004423674189283364) (lf 16040911047) (lf 16040911047))) (node (node (lf 1188959098322862084) (lf 3227975) (lf 909804095912099852) (lf 1188959098322862084)) (node (lf 15100813457) (lf 1080949682139791376) (lf 891820483057057852) (lf 15100813457)) (node (lf 14698504331) (lf 9150512907644345892928) (lf 14698504331) (lf 14698504331)) (node (lf 17181843694) (lf 882810542673657912) (lf 17181843694) (lf 17181843694))) (node (node (lf 9731956871) (lf 3195253) (lf 882786895388966932) (lf 9731956871)) (node (lf 102816082649227) (lf 1134999475275661336) (lf 8560280150977884684358) (lf 102816082649227)) (node (lf 12544200348022960848916) (lf 127558314950719) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16712130745) (lf 1044943972181205062) (lf 16712130745) (lf 16712130745))) (node (node (lf 702645114753925252) (lf 1116999920173121560) (lf 7748515306650433257508) (lf 702645114753925252)) (node (lf 101717107859607) (lf 1080969474154692636) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832853149) (lf 1044957718492545036) (lf 14832853149) (lf 14832853149)) (node (lf 2056431) (lf 630578721870413832) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1597575) (lf 3309863) (lf 9003056017858387312648) (lf 1597575)) (node (lf 8117288054694580748428) (lf 1117005970372755534) (lf 7453367409167124955186) (lf 8117288054694580748428)) (node (lf 1630403) (lf 1080969475362652206) (lf 1630403) (lf 1630403)) (node (lf 16175145189) (lf 1004410480183771174) (lf 16175145189) (lf 16175145189))) (node (node (lf 1138699) (lf 3162451) (lf 6789140490831622602772) (lf 1138699)) (node (lf 15369314469) (lf 1080963975791165456) (lf 115454224498748) (lf 15369314469)) (node (lf 100949364644900102929465358) (lf 963883575726997582) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846315699) (lf 122608834625596) (lf 16846315699) (lf 16846315699))) (node (node (lf 1140957193) (lf 3416479) (lf 9002893894868871446548) (lf 1140957193)) (node (lf 96218744414351) (lf 1080969473886257176) (lf 1098993765584617552) (lf 96218744414351)) (node (lf 16711950551) (lf 882810539452432392) (lf 16711950551) (lf 16711950551)) (node (lf 8255135803) (lf 111057922941002) (lf 8255135803) (lf 8255135803))) (node (node (lf 1253401) (lf 107214598897718) (lf 945846087204864036) (lf 1253401)) (node (lf 12953526455) (lf 1117024659453181980) (lf 12953526455) (lf 12953526455)) (node (lf 1843297) (lf 81368088805396) (lf 1843297) (lf 1843297)) (node (lf 17249050873) (lf 6567779555349635563528) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 4630814725) (lf 3309875) (lf 7305649320498383061004) (lf 4630814725)) (node (lf 1319063) (lf 131955757334563) (lf 945853785531105330) (lf 1319063)) (node (lf 12027664488512300269574) (lf 1080969475899523126) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7181262891) (lf 122606955495466) (lf 7181262891) (lf 7181262891))) (node (node (lf 11476885643) (lf 3178845) (lf 747678909252026388) (lf 11476885643)) (node (lf 127005875298439) (lf 9150512881256066826256) (lf 891820485607211076) (lf 127005875298439)) (node (lf 1728595) (lf 9298167932724164952142) (lf 1728595) (lf 1728595)) (node (lf 16980549861) (lf 891820484734795844) (lf 16980549861) (lf 16980549861))) (node (node (lf 1812111379) (lf 123158389325859) (lf 8560280123490093989908) (lf 1812111379)) (node (lf 12550856883) (lf 8265123213309972791320) (lf 12550856883) (lf 12550856883)) (node (lf 104576584825608357357961242) (lf 1044940126038065160) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 70926889558125) (lf 990907373118521426) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 101715094446217) (lf 878301994572759086) (lf 9002812839971183280166) (lf 101715094446217)) (node (lf 136902151184553) (lf 100066833104950) (lf 136902151184553) (lf 136902151184553)) (node (lf 13060808272824844697634) (lf 1044916484390510612) (lf 13060808272824844697634) (lf 13060808272824844697634)) (node (lf 3260675) (lf 7231925392399170682888) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2617368583) (lf 3326269) (lf 882782497342455820) (lf 2617368583)) (node (lf 2214830097) (lf 1135043458626453624) (lf 7305793459875714990136) (lf 2214830097)) (node (lf 1613961) (lf 8265006138411358617658) (lf 1613961) (lf 1613961)) (node (lf 7449927727) (lf 1098971775352168490) (lf 7449927727) (lf 7449927727))) (node (node (lf 1155211) (lf 3211625) (lf 801722102901522452) (lf 1155211)) (node (lf 828755251310133384) (lf 756690509505986584) (lf 9002956971651933814852) (lf 828755251310133384)) (node (lf 1089990970954113218) (lf 9150566962934502342742) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577781975) (lf 107764958199876) (lf 16577781975) (lf 16577781975))) (node (node (lf 1220629) (lf 131954482741264) (lf 7231952429390097743908) (lf 1220629)) (node (lf 16443187365) (lf 131952670900252) (lf 16443187365) (lf 16443187365)) (node (lf 68725987057755) (lf 1004403881369075724) (lf 68725987057755) (lf 68725987057755)) (node (lf 139105000128732) (lf 127558314983528) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 12550643867) (lf 107214598209590) (lf 1098969576329019430) (lf 12550643867)) (node (lf 9224227823600260169882) (lf 1116998271979421760) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16443580645) (lf 882795693293994020) (lf 16443580645) (lf 16443580645)) (node (lf 3260685) (lf 891787497708158984) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 548869) (lf 3440927) (lf 909801898767892488) (lf 548869)) (node (lf 85837127663781805736280084) (lf 981891934036115520) (lf 8560280135584721895466) (lf 85837127663781805736280084)) (node (lf 96718788228421268288241696) (lf 1117015864165466208) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 9076870068535266164902) (lf 90167202013220) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9731907719) (lf 3195211) (lf 945832893065330700) (lf 9731907719)) (node (lf 319523) (lf 837761899331797008) (lf 990899676335603772) (lf 319523)) (node (lf 14832722061) (lf 1135012667535818816) (lf 14832722061) (lf 14832722061)) (node (lf 7852679251) (lf 122607895183416) (lf 7852679251) (lf 7852679251))) (node (node (lf 13892706443) (lf 3342709) (lf 945837291111677972) (lf 13892706443)) (node (lf 11409850508) (lf 819738700702728216) (lf 1044946171204337738) (lf 11409850508)) (node (lf 65426781003847) (lf 1004384089891045384) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905641238713) (lf 122608834936902) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 5838659603) (lf 878301993364799516) (lf 9002893903664964468772) (lf 5838659603)) (node (lf 7010591510958326464662) (lf 1080977170736201756) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 139103322218653) (lf 1098955282677751820) (lf 139103322218653) (lf 139103322218653)) (node (lf 2023647) (lf 6567707497755597504520) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1597587) (lf 3309867) (lf 6789068428839538032652) (lf 1597587)) (node (lf 990879889489035404) (lf 119859854393428) (lf 882803390747803698) (lf 990879889489035404)) (node (lf 178126521409602) (lf 1080981569990737966) (lf 178126521409602) (lf 178126521409602)) (node (lf 16712081641) (lf 122606687223846) (lf 16712081641) (lf 16712081641))) (node (node (lf 5033271307) (lf 3391829) (lf 7453223277486374420500) (lf 5033271307)) (node (lf 1876133) (lf 9150422809263519252496) (lf 134148203872316) (lf 1876133)) (node (lf 131405532717199) (lf 1135020364117213262) (lf 131405532717199) (lf 131405532717199)) (node (lf 68727597867123) (lf 115461539381308) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 44532435656713) (lf 3359103) (lf 9002902902068126203924) (lf 44532435656713)) (node (lf 1071961176664260774) (lf 8265069170114444247064) (lf 127550597431376) (lf 1071961176664260774)) (node (lf 16711868569) (lf 891787499385962504) (lf 16711868569) (lf 16711868569)) (node (lf 16980598971) (lf 122609640030288) (lf 16980598971) (lf 16980598971))) (node (node (lf 18143619751945) (lf 13087604820) (lf 1098968476817162276) (lf 18143619751945)) (node (lf 106115288719529) (lf 837765199477293102) (lf 106115288719529) (lf 106115288719529)) (node (lf 12987084341976450695200) (lf 882810540257738772) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17249018097) (lf 7305649318299359805448) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 10000375941) (lf 3506487) (lf 747674509326467084) (lf 10000375941)) (node (lf 1269911) (lf 1008926174237950042) (lf 9003001997752602951730) (lf 1269911)) (node (lf 15503843527) (lf 9150512902146787754038) (lf 15503843527) (lf 15503843527)) (node (lf 16846250187) (lf 1004411579963850794) (lf 16846250187) (lf 16846250187))) (node (node (lf 1155085) (lf 3375457) (lf 765693304540315668) (lf 1155085)) (node (lf 8486322021408760414342) (lf 1134986279256752144) (lf 8117477227315245695044) (lf 8486322021408760414342)) (node (lf 50033483997203) (lf 1008923970718318676) (lf 50033483997203) (lf 50033483997203)) (node (lf 8121147495) (lf 1004413780731969604) (lf 8121147495) (lf 8121147495))) (node (node (lf 3422773267) (lf 878287698908119056) (lf 9003056024455457079316) (lf 3422773267)) (node (lf 16308986035) (lf 9150593950447406153752) (lf 16308986035) (lf 16308986035)) (node (lf 121510733439131) (lf 74774039224328) (lf 121510733439131) (lf 121510733439131)) (node (lf 68727329366077) (lf 115455969452114) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12416458905) (lf 107214061338670) (lf 891803990382575654) (lf 12416458905)) (node (lf 33539064487979) (lf 1116992774421282870) (lf 33539064487979) (lf 33539064487979)) (node (lf 1876163) (lf 1099000914557960212) (lf 1876163) (lf 1876163)) (node (lf 3326211) (lf 9002812823478508863496) (lf 3326211) (lf 3326211)))) (node (node (node (lf 10134560903) (lf 3440961) (lf 882782498147827724) (lf 10134560903)) (node (lf 4362346521) (lf 7084234350616960499728) (lf 8560172056890246201400) (lf 4362346521)) (node (lf 1663051) (lf 131953878270010) (lf 1663051) (lf 1663051)) (node (lf 16175194343) (lf 1004410480989077554) (lf 16175194343) (lf 16175194343))) (node (node (lf 10537246853) (lf 3342697) (lf 801722104780570644) (lf 10537246853)) (node (lf 1044936279962468488) (lf 8264843990133075312664) (lf 1044942872938086468) (lf 1044936279962468488)) (node (lf 8929206034056095482002) (lf 9298167937122211463254) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2039929) (lf 1098986069003329604) (lf 2039929) (lf 2039929))) (node (node (lf 46730922074117) (lf 107213659242520) (lf 882795691481989156) (lf 46730922074117)) (node (lf 134152768077988) (lf 1080959578549895196) (lf 134152768077988) (lf 134152768077988)) (node (lf 68725718605853) (lf 882782499154460684) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056863) (lf 134155384815724) (lf 1056863) (lf 1056863))) (node (node (lf 12550627467) (lf 131954483052598) (lf 828755793951522858) (lf 12550627467)) (node (lf 68723839311901) (lf 131955221135438) (lf 68723839311901) (lf 68723839311901)) (node (lf 15369543845) (lf 1004411579561197604) (lf 15369543845) (lf 15369543845)) (node (lf 3195157) (lf 990866690986704904) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178789) (lf 1044909887320621064) (lf 77978150488493595035746308)) (node (lf 86322065875085) (lf 1135014321366990912) (lf 828760191998033970) (lf 86322065875085)) (node (lf 140750441922720) (lf 1135043456814514296) (lf 140750441922720) (lf 140750441922720)) (node (lf 24160051302) (lf 1099000915631702052) (lf 24160051302) (lf 24160051302))) (node (node (lf 92918464454789) (lf 3342667) (lf 1098955282677628940) (lf 92918464454789)) (node (lf 1368227) (lf 963862688898400272) (lf 108857020432444) (lf 1368227)) (node (lf 13557596300) (lf 8265123235300205346880) (lf 13557596300) (lf 13557596300)) (node (lf 7718199347) (lf 1044957721445335096) (lf 7718199347) (lf 7718199347))) (node (node (lf 7600842263877932630150) (lf 3424633) (lf 1098959680723976212) (lf 7600842263877932630150)) (node (lf 11409850508) (lf 837753099212242968) (lf 9002956974950468698186) (lf 11409850508)) (node (lf 12618104422856248672278) (lf 1004393985495842824) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712016057) (lf 122609103142986) (lf 16712016057) (lf 16712016057))) (node (node (lf 10268893319) (lf 107212853379100) (lf 8117459195324550135844) (lf 10268893319)) (node (lf 9076653868811560468630) (lf 1116978477548601372) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 794719) (lf 1004392886789505044) (lf 794719) (lf 794719)) (node (lf 9445859000902036996286) (lf 7305577260705321746440) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1409359877) (lf 3522863) (lf 7453151215494289850380) (lf 1409359877)) (node (lf 778273) (lf 16106815523) (lf 9002902918560800620594) (lf 778273)) (node (lf 1459212463387459588) (lf 1135039059170656302) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 9150666052579048063144) (lf 105014501408806) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 5033517067) (lf 3424599) (lf 8560027921910960783380) (lf 5033517067)) (node (lf 10847144912192639614982) (lf 1080969473349386256) (lf 1098999263142838332) (lf 10847144912192639614982)) (node (lf 1071978770998050958) (lf 9150548944137946316878) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 13724936103172250681428) (lf 122610311200828) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 720655664502898824) (lf 3506559) (lf 9002920916466635718676) (lf 720655664502898824)) (node (lf 20401618990) (lf 981868287690965016) (lf 1098993765584830546) (lf 20401618990)) (node (lf 2039961) (lf 1004413776705437704) (lf 2039961) (lf 2039961)) (node (lf 16846250171) (lf 127556167467088) (lf 16846250171) (lf 16846250171))) (node (node (lf 10330428900450345598984) (lf 16107503651) (lf 9002956954059747770404) (lf 10330428900450345598984)) (node (lf 136901614297241) (lf 963865989043896366) (lf 136901614297241) (lf 136901614297241)) (node (lf 15101304993) (lf 909808494965243924) (lf 15101304993) (lf 15101304993)) (node (lf 17248952513) (lf 8117306057544056471560) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 13221666949) (lf 3277113) (lf 801717704855011340) (lf 13221666949)) (node (lf 1237135) (lf 1135026965952036954) (lf 882806686598266936) (lf 1237135)) (node (lf 127008023109831) (lf 8043744286519220420662) (lf 127008023109831) (lf 127008023109831)) (node (lf 200119438647402) (lf 1004418177033715754) (lf 200119438647402) (lf 200119438647402))) (node (node (lf 9887580933094851559428) (lf 3514795) (lf 8560054943508725055508) (lf 9887580933094851559428)) (node (lf 128104447402149) (lf 1080983767000760336) (lf 945863679390908484) (lf 128104447402149)) (node (lf 102158438020456222141603906) (lf 131956025802836) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7986798679) (lf 122608700489796) (lf 7986798679) (lf 7986798679))) (node (node (lf 12013707411) (lf 878304191582781456) (lf 747687705345048612) (lf 12013707411)) (node (lf 8929061901273685835922) (lf 783718704608559132) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 138003407855771) (lf 860268902083624972) (lf 138003407855771) (lf 138003407855771)) (node (lf 114852675792889672658288700) (lf 1099000918718709842) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1946378259) (lf 131953072652323) (lf 882796791798988838) (lf 1946378259)) (node (lf 94902964506261946789871642) (lf 131953878958138) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1892547) (lf 1004396186398179364) (lf 1892547) (lf 1892547)) (node (lf 3227913) (lf 7453313342881852227592) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13355835527) (lf 3178821) (lf 882782500026875916) (lf 13355835527)) (node (lf 6510092321) (lf 9150269686876188377104) (lf 990893079265935416) (lf 6510092321)) (node (lf 12175328519692063694914) (lf 8265123232001670463546) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040943791) (lf 122607492530226) (lf 16040943791) (lf 16040943791))) (node (node (lf 1171471) (lf 3244397) (lf 7305739396888977145876) (lf 1171471)) (node (lf 10994736874783047434250) (lf 819747501359153176) (lf 7748542346939895201862) (lf 10994736874783047434250)) (node (lf 64327135158341) (lf 9298167939321234718810) (lf 64327135158341) (lf 64327135158341)) (node (lf 70926621024313) (lf 1004413780866187334) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 10182981044251920580612) (lf 878307490654584856) (lf 945846087204700196) (lf 10182981044251920580612)) (node (lf 134152767963284) (lf 9297978754052024352796) (lf 134152767963284) (lf 134152767963284)) (node (lf 68725718556701) (lf 76972189941772) (lf 68725718556701) (lf 68725718556701)) (node (lf 974943) (lf 6789032397843495747592) (lf 974943) (lf 974943))) (node (node (lf 1286173) (lf 927848738104918074) (lf 93463857561642) (lf 1286173)) (node (lf 1423205656265465884) (lf 16107503700) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 7986815079) (lf 105014366961700) (lf 7986815079) (lf 7986815079)) (node (lf 3326229) (lf 7305793433487435923464) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1597573) (lf 3309861) (lf 8560280116893024223240) (lf 1597573)) (node (lf 121506840682645) (lf 981897981551394894) (lf 97861904072754) (lf 121506840682645)) (node (lf 581699) (lf 837765193840148526) (lf 581699) (lf 581699)) (node (lf 16175145191) (lf 860288695038050342) (lf 16175145191) (lf 16175145191))) (node (node (lf 10268844169) (lf 3211601) (lf 9003001976861882023948) (lf 10268844169)) (node (lf 19596091426) (lf 1116985076229275664) (lf 990902974870536252) (lf 19596091426)) (node (lf 1695823) (lf 9298167925027583557696) (lf 1695823) (lf 1695823)) (node (lf 16443662515) (lf 1099000916973879352) (lf 16443662515) (lf 16443662515))) (node (node (lf 1140973577) (lf 3187075) (lf 7748515297854340235284) (lf 1140973577)) (node (lf 3154436111) (lf 7600923333064909127704) (lf 9003056054142271029322) (lf 3154436111)) (node (lf 14430134423) (lf 1004403881100640264) (lf 14430134423) (lf 14430134423)) (node (lf 8389615707) (lf 1044946177043005514) (lf 8389615707) (lf 8389615707))) (node (node (lf 12282159239) (lf 131954482839580) (lf 7748542328248197529636) (lf 12282159239)) (node (lf 66524279136281) (lf 8265123215508996046876) (lf 66524279136281) (lf 66524279136281)) (node (lf 1843423) (lf 1004396185324437524) (lf 1843423) (lf 1843423)) (node (lf 8658067521) (lf 8117233999950018412552) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 2483134469) (lf 3162419) (lf 666609717912698892) (lf 2483134469)) (node (lf 188431) (lf 138551552344148) (lf 945853783786258482) (lf 188431)) (node (lf 56630687948871) (lf 9297996782744185028662) (lf 56630687948871) (lf 56630687948871)) (node (lf 7315742795) (lf 860285396771553322) (lf 7315742795) (lf 7315742795))) (node (node (lf 11476770955) (lf 3391835) (lf 6789149498030877360148) (lf 11476770955)) (node (lf 100616656707719) (lf 7896134284241535614992) (lf 7453376426261984362564) (lf 100616656707719)) (node (lf 184724396580942) (lf 9150566958536455831630) (lf 184724396580942) (lf 184724396580942)) (node (lf 16712114419) (lf 12818677820) (lf 16712114419) (lf 16712114419))) (node (node (lf 87970662170760) (lf 107214597963811) (lf 1098959680724140052) (lf 87970662170760)) (node (lf 11289920815357227327522) (lf 1134990677303263256) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 51133398278171) (lf 945830694914506760) (lf 51133398278171) (lf 51133398278171)) (node (lf 68727732084845) (lf 7248535632) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10268893321) (lf 136350717468792) (lf 1044925280752042020) (lf 10268893321)) (node (lf 12416524441) (lf 1135002774884286510) (lf 12416524441) (lf 12416524441)) (node (lf 942183) (lf 945837291984273428) (lf 942183) (lf 942183)) (node (lf 3187075) (lf 6789167505832317108232) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1006706695) (lf 3506491) (lf 9002812825677532119052) (lf 1006706695)) (node (lf 1826959) (lf 1135030262339436640) (lf 945857082320977976) (lf 1826959)) (node (lf 13356277897) (lf 9150593966940080570422) (lf 13356277897) (lf 13356277897)) (node (lf 24428642413) (lf 105014769844266) (lf 24428642413) (lf 24428642413))) (node (node (lf 1206980094371930116) (lf 3228003) (lf 801722101559345172) (lf 1206980094371930116)) (node (lf 101716168319113) (lf 9298167898639304491024) (lf 1098986069003206724) (lf 101716168319113)) (node (lf 133605361377491) (lf 136355548954708) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712130791) (lf 1004423676336767044) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013756563) (lf 963877532305375248) (lf 7305712384087305895972) (lf 12013756563)) (node (lf 12013838485) (lf 92369446404124) (lf 12013838485) (lf 12013838485)) (node (lf 9224371956933029609626) (lf 738667311078342668) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1153060609606975708) (lf 122610311331932) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 6107127827) (lf 1135014320159031342) (lf 9002893904764476096550) (lf 6107127827)) (node (lf 855786745484361882) (lf 105564391243840) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1990851) (lf 1004403882979688484) (lf 1990851) (lf 1990851)) (node (lf 3457291) (lf 8560117987306438590472) (lf 3457291) (lf 3457291)))) (node (node (node (lf 1122313) (lf 3293509) (lf 8117459182130410602508) (lf 1122313)) (node (lf 15100813469) (lf 702640712344371216) (lf 9002956965054864048184) (lf 15100813469)) (node (lf 14698537163) (lf 9298276008120105762874) (lf 14698537163) (lf 14698537163)) (node (lf 8855513644349823500462) (lf 97863783407666) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5301723147) (lf 3211631) (lf 8117396136133673811988) (lf 5301723147)) (node (lf 15772016811) (lf 981877087944785944) (lf 1044943972181082182) (lf 15772016811)) (node (lf 51132995510293) (lf 1135043461646352504) (lf 51132995510293) (lf 51132995510293)) (node (lf 13872528070710259417144) (lf 1004418178912763974) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10537312403) (lf 963877532842246168) (lf 1098968476816998436) (lf 10537312403)) (node (lf 93696104730989123407855638) (lf 9150422815860589019164) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101305051) (lf 1004423672578670604) (lf 15101305051) (lf 15101305051)) (node (lf 2105583) (lf 7453115184498247565320) (lf 2105583) (lf 2105583))) (node (node (lf 18143888187405) (lf 1008913531397734458) (lf 882798990822244394) (lf 18143888187405)) (node (lf 516143) (lf 1008923975550238806) (lf 516143) (lf 516143)) (node (lf 16040927463) (lf 945846088077295652) (lf 16040927463) (lf 16040927463)) (node (lf 3490073) (lf 8117450172732132589576) (lf 3490073) (lf 3490073)))))) (node (node (node (node (node (lf 90117) (lf 3522845) (lf 891787500258377736) (lf 90117)) (node (lf 51131384569877) (lf 105558753960000) (lf 93465736773674) (lf 51131384569877)) (node (lf 1581121) (lf 131956026441818) (lf 1581121) (lf 1581121)) (node (lf 16040911015) (lf 1044940127917113380) (lf 16040911015) (lf 16040911015))) (node (node (lf 1188963496369373188) (lf 3293511) (lf 7748542315054057996300) (lf 1188963496369373188)) (node (lf 15101075617) (lf 9297861653864642740240) (lf 909834881834975292) (lf 15101075617)) (node (lf 8634058124478159274122) (lf 981890277923520576) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 140753663541480) (lf 1004410481391730744) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 11745239183) (lf 3228021) (lf 891794094777925652) (lf 11745239183)) (node (lf 129205167055019) (lf 6862972505321892069400) (lf 990900776921169990) (lf 129205167055019)) (node (lf 12544308438262509879316) (lf 127556167467103) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 141303956283625) (lf 1044957722384859206) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1237015) (lf 1135014318682636312) (lf 8117450188125295378468) (lf 1237015)) (node (lf 100617327796375) (lf 9150449837458353291292) (lf 100617327796375) (lf 100617327796375)) (node (lf 139103053766813) (lf 105012756578316) (lf 139103053766813) (lf 139103053766813)) (node (lf 2056415) (lf 9002641686692668473352) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1204363) (lf 3326247) (lf 1098953083654602760) (lf 1204363)) (node (lf 990879889489084564) (lf 1135020368882270286) (lf 882803388868755506) (lf 990879889489084564)) (node (lf 1663171) (lf 9298023799943902789678) (lf 1663171) (lf 1663171)) (node (lf 16712016101) (lf 1004411579695415334) (lf 16712016101) (lf 16712016101))) (node (node (lf 1006739467) (lf 3227987) (lf 738671706776043540) (lf 1006739467)) (node (lf 11342749829) (lf 9150404794865009737744) (lf 120952453726268) (lf 11342749829)) (node (lf 100949364644900102929432590) (lf 981897974504915022) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16309182643) (lf 111063492804668) (lf 16309182643) (lf 16309182643))) (node (node (lf 44531361882121) (lf 3441021) (lf 7748524305053594992660) (lf 44531361882121)) (node (lf 131403384971431) (lf 9298023787849274884120) (lf 1044956066809086032) (lf 131403384971431)) (node (lf 15101255833) (lf 882780300131205128) (lf 15101255833) (lf 15101255833)) (node (lf 16980599027) (lf 122609103372362) (lf 16980599027) (lf 16980599027))) (node (node (lf 13745439023113) (lf 107214867333178) (lf 990882084149657636) (lf 13745439023113)) (node (lf 12416639145) (lf 1135039057962696732) (lf 12416639145) (lf 12416639145)) (node (lf 70925010313297) (lf 105013293056020) (lf 70925010313297) (lf 70925010313297)) (node (lf 17249050865) (lf 6789140484234552836104) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 9463472261) (lf 3326259) (lf 738667310071709708) (lf 9463472261)) (node (lf 1319055) (lf 131955758227542) (lf 9002956961756329164850) (lf 1319055)) (node (lf 12027736546106338197510) (lf 9298023804341949300790) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 109412288176133265261412394) (lf 882810541734133802) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 13624369291) (lf 3244381) (lf 9002758786880050085908) (lf 13624369291)) (node (lf 6715398561535624495238) (lf 981863889644453904) (lf 9002902928456405270596) (lf 6715398561535624495238)) (node (lf 50033618231379) (lf 1117024662808625230) (lf 50033618231379) (lf 50033618231379)) (node (lf 1135043461982863588) (lf 1004411581708681284) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 3422724115) (lf 136352529055779) (lf 990873289130475540) (lf 3422724115)) (node (lf 12282388627) (lf 1080983767537631256) (lf 12282388627) (lf 12282388627)) (node (lf 104576584825608357357895706) (lf 1044909887320743944) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 70926889558077) (lf 1004423677276291154) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 10268876937) (lf 878304193596047406) (lf 828753594928267302) (lf 10268876937)) (node (lf 136902151184537) (lf 963870387090407478) (lf 136902151184537) (lf 136902151184537)) (node (lf 1892581) (lf 1044957719029415956) (lf 1892581) (lf 1892581)) (node (lf 3285391) (lf 7453286321284087955464) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4764917767) (lf 3350935) (lf 76971183144972) (lf 4764917767)) (node (lf 4362346525) (lf 5756068777307456864272) (lf 882806687403638840) (lf 4362346525)) (node (lf 15637979273) (lf 1080969476167958586) (lf 15637979273) (lf 15637979273)) (node (lf 7449731119) (lf 1099000916034355242) (lf 7449731119) (lf 7449731119))) (node (node (lf 10537279629) (lf 3228009) (lf 7748434233061047418900) (lf 10537279629)) (node (lf 1044936279962468516) (lf 6862891440528599253016) (lf 8560280149878373056580) (lf 1044936279962468516)) (node (lf 981902380672499858) (lf 9298140915524447191126) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577781943) (lf 107759388057668) (lf 16577781943) (lf 16577781943))) (node (node (lf 46730922074131) (lf 1116999919636250640) (lf 7305739405685070168100) (lf 46730922074131)) (node (lf 16443187349) (lf 1116985077034582044) (lf 16443187349) (lf 16443187349)) (node (lf 53332555816989) (lf 105012756185100) (lf 53332555816989) (lf 53332555816989)) (node (lf 140754468896988) (lf 1099005860212703327) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 14698127515) (lf 963877534855512118) (lf 7231925411090868355114) (lf 14698127515)) (node (lf 35738222026781) (lf 1135012670488936512) (lf 35738222026781) (lf 35738222026781)) (node (lf 15638241445) (lf 1004410480049553444) (lf 15638241445) (lf 15638241445)) (node (lf 3293453) (lf 909801896486076424) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 90119) (lf 3473695) (lf 9002920909869565952008) (lf 90119)) (node (lf 85837127663781805736280076) (lf 1008913531800387648) (lf 9003001993354556440618) (lf 85837127663781805736280076)) (node (lf 106115624272032) (lf 1135030262674980960) (lf 106115624272032) (lf 106115624272032)) (node (lf 1908841) (lf 122606553235492) (lf 1908841) (lf 1908841))) (node (node (lf 92919001325703) (lf 3244363) (lf 990868890010124300) (lf 92919001325703)) (node (lf 352291) (lf 864783497096069136) (lf 1044942872669356092) (lf 352291)) (node (lf 14832672909) (lf 8043744292016778559552) (lf 14832672909) (lf 14832672909)) (node (lf 7852679219) (lf 945860937456959544) (lf 7852679219) (lf 7852679219))) (node (node (lf 11745222791) (lf 3252619) (lf 990873288056471572) (lf 11745222791)) (node (lf 1392804) (lf 8264961083723387158552) (lf 111057922818122) (lf 1392804)) (node (lf 47834326425623) (lf 860277697908342792) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712114361) (lf 1098987168514957382) (lf 16712114361) (lf 16712114361))) (node (node (lf 5838659591) (lf 878304192388087836) (lf 7453376408669798318116) (lf 5838659591)) (node (lf 9076653869361651925158) (lf 981870486714220572) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16980353181) (lf 1099000914021089292) (lf 16980353181) (lf 16980353181)) (node (lf 2023615) (lf 6789068426640514777096) (lf 2023615) (lf 2023615)))) (node (node (node (lf 7158066364012550996100) (lf 3326251) (lf 666609714691473420) (lf 7158066364012550996100)) (node (lf 270363) (lf 123151745450019) (lf 9002893911361545863218) (lf 270363)) (node (lf 1459212463387459588) (lf 1080983769014026286) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 136905372803241) (lf 1004418176765280294) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 2885804043) (lf 3424597) (lf 738671708118220820) (lf 2885804043)) (node (lf 1368103) (lf 9297996761853464100880) (lf 1098993765584617532) (lf 1368103)) (node (lf 131405532684431) (lf 8043744299713359953998) (lf 131405532684431) (lf 131405532684431)) (node (lf 66528306159701) (lf 115455096930364) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 5435957257) (lf 3383707) (lf 909808493958610964) (lf 5435957257)) (node (lf 1071961176664260750) (lf 1080977170467766296) (lf 1099005860212703312) (lf 1071961176664260750)) (node (lf 2040033) (lf 1004411577682149384) (lf 2040033) (lf 2040033)) (node (lf 16846315739) (lf 120959097602128) (lf 16846315739) (lf 16846315739))) (node (node (lf 31337759285257) (lf 117660831776854) (lf 8117513238520078680100) (lf 31337759285257)) (node (lf 106115288719513) (lf 864786797241565230) (lf 106115288719513) (lf 106115288719513)) (node (lf 106390194929471084095471648) (lf 1004410478975811604) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 17249018081) (lf 7453223270889304653832) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 11074117765) (lf 3522871) (lf 7231925394598193938444) (lf 11074117765)) (node (lf 1269903) (lf 1008926176385433690) (lf 1044932977333436466) (lf 1269903)) (node (lf 13893165191) (lf 131953609834550) (lf 13893165191) (lf 13893165191)) (node (lf 16846250155) (lf 105014769614890) (lf 16846250155) (lf 16846250155))) (node (node (lf 15944059559947) (lf 3408225) (lf 7231889370199221420052) (lf 15944059559947)) (node (lf 8486322024707295297670) (lf 8265105194513416765456) (lf 8560199085085080240196) (lf 8486322024707295297670)) (node (lf 63228026216531) (lf 131955757334612) (lf 63228026216531) (lf 63228026216531)) (node (lf 8121147479) (lf 107757508788287) (lf 8121147479) (lf 8121147479))) (node (node (lf 5570453523) (lf 107213659176976) (lf 1098959680724369428) (lf 5570453523)) (node (lf 16308920467) (lf 9298167903037351002136) (lf 16308920467) (lf 16308920467)) (node (lf 138003542139083) (lf 122604674187272) (lf 138003542139083) (lf 138003542139083)) (node (lf 68727329235005) (lf 122609640243282) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12416393353) (lf 963877534318641198) (lf 91266713354278) (lf 12416393353)) (node (lf 33539064487963) (lf 1135007172930797622) (lf 33539064487963) (lf 33539064487963)) (node (lf 1876131) (lf 860278799299035172) (lf 1876131) (lf 1876131)) (node (lf 3350935) (lf 828737102253850632) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208302727) (lf 3506497) (lf 7748515293456293724172) (lf 11208302727)) (node (lf 6509830169) (lf 7600743184681767469072) (lf 882806689282687032) (lf 6509830169)) (node (lf 58829979639883) (lf 1135009369000935482) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175194319) (lf 1004411580500721714) (lf 16175194319) (lf 16175194319))) (node (node (lf 10537246853) (lf 3441003) (lf 9002812830075578630164) (lf 10537246853)) (node (lf 1044936279962452104) (lf 1080949682676662296) (lf 9003056050843736145988) (lf 1044936279962452104)) (node (lf 51132995625029) (lf 1117024663345496150) (lf 51132995625029) (lf 51132995625029)) (node (lf 66528440393833) (lf 1099000917779185732) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10182728842672787832836) (lf 878297595049787416) (lf 891802890870947876) (lf 10182728842672787832836)) (node (lf 134152768077972) (lf 6863008536317934354460) (lf 134152768077972) (lf 134152768077972)) (node (lf 68725987057749) (lf 1004410478438940684) (lf 68725987057749) (lf 68725987057749)) (node (lf 1007735) (lf 5460866824533992112136) (lf 1007735) (lf 1007735))) (node (node (lf 14698111115) (lf 1116999922186387510) (lf 7231952432688632627242) (lf 14698111115)) (node (lf 1423205656265465914) (lf 1117005968560816206) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1099005867796758692) (lf 909832139095752740) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3227925) (lf 1044909887320457224) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1106053) (lf 3195173) (lf 74774039101448) (lf 1106053)) (node (lf 121506572230805) (lf 113255335444515) (lf 7231952437086679138354) (lf 121506572230805)) (node (lf 1153027620231119008) (lf 6863008546213539004462) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 197920146923622) (lf 860280998456541222) (lf 197920146923622) (lf 197920146923622))) (node (node (lf 9731907717) (lf 3359055) (lf 9002956940865608237068) (lf 9731907717)) (node (lf 1400995) (lf 981877087407915024) (lf 108858899480636) (lf 1400995)) (node (lf 14765605004) (lf 1080983770221985856) (lf 14765605004) (lf 14765605004)) (node (lf 16577896691) (lf 105015709368376) (lf 16577896691) (lf 16577896691))) (node (node (lf 1187857) (lf 3449251) (lf 7305793440084505690132) (lf 1187857)) (node (lf 1343628) (lf 8043618169236979400728) (lf 8560280153176907939914) (lf 1343628)) (node (lf 12618104422856248573974) (lf 860280996443275272) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 9445854497302812360888) (lf 945866978798223434) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12282175639) (lf 963877533110681628) (lf 8560181053094384680996) (lf 12282175639)) (node (lf 1515577) (lf 1134992876326518812) (lf 1515577) (lf 1515577)) (node (lf 778331) (lf 860278798225293332) (lf 778331) (lf 778331)) (node (lf 2105473) (lf 7453151213295266594824) (lf 2105473) (lf 2105473)))) (node (node (node (lf 2483101701) (lf 3211569) (lf 666609716033650700) (lf 2483101701)) (node (lf 221207) (lf 16106815555) (lf 909824986633027634) (lf 221207)) (node (lf 1876165) (lf 7084387493895012302902) (lf 1876165) (lf 1876165)) (node (lf 1925227) (lf 122606687453222) (lf 1925227) (lf 1925227))) (node (node (lf 80396297311661228071944203) (lf 3490135) (lf 738671709997269012) (lf 80396297311661228071944203)) (node (lf 100617059377319) (lf 9150449830861283524624) (lf 127550597431356) (lf 100617059377319)) (node (lf 1071978770998018190) (lf 9298122896727891165262) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1675407239156768882) (lf 127556167467068) (lf 1675407239156768882) (lf 1675407239156768882))) (node (node (lf 720655664502898824) (lf 3539327) (lf 945837291111841812) (lf 720655664502898824)) (node (lf 20401471504) (lf 1008889885857841176) (lf 1044956067077619804) (lf 20401471504)) (node (lf 136354475983000) (lf 105012487913480) (lf 136354475983000) (lf 136354475983000)) (node (lf 16846119099) (lf 127550328922192) (lf 16846119099) (lf 16846119099))) (node (node (lf 10330428900450345582600) (lf 16107503683) (lf 8560280132286187012132) (lf 10330428900450345582600)) (node (lf 12953526441) (lf 1008901985317683246) (lf 12953526441) (lf 12953526441)) (node (lf 17248821409) (lf 1004413777510744084) (lf 17248821409) (lf 17248821409)) (node (lf 17248821441) (lf 738665112927502344) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 13221798021) (lf 3359035) (lf 8117369110137863028748) (lf 13221798021)) (node (lf 1564823) (lf 131956429316192) (lf 891813885987225656) (lf 1564823)) (node (lf 8486466157489704943750) (lf 1080981570527608886) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 200119438647402) (lf 1004423674591936554) (lf 200119438647402) (lf 200119438647402))) (node (node (lf 1206973497100812292) (lf 3539297) (lf 765693307761541140) (lf 1206973497100812292)) (node (lf 101716168335497) (lf 9298140877041540218896) (lf 990899676335702084) (lf 101716168335497)) (node (lf 102157552558725185994768402) (lf 1135026961187029076) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7986798647) (lf 945863686705791044) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161191059) (lf 878307490117713936) (lf 7453250307880231714852) (lf 14161191059)) (node (lf 12416606373) (lf 819747501627588636) (lf 12416606373) (lf 12416606373)) (node (lf 9224371956933029675210) (lf 666609717040283660) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852675792889672121417788) (lf 1044956066809110620) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1946378251) (lf 131953072824366) (lf 7748515307749944885286) (lf 1946378251)) (node (lf 94905178124558541550665754) (lf 1116994973444538426) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1892515) (lf 860285396368900132) (lf 1892515) (lf 1892515)) (node (lf 3260681) (lf 828737103596027912) (lf 3260681) (lf 3260681)))) (node (node (node (lf 11208417415) (lf 3195205) (lf 9002893890470824935436) (lf 11208417415)) (node (lf 10805813401) (lf 756690508969115664) (lf 101162318168120) (lf 10805813401)) (node (lf 12175256455500754599946) (lf 9298140900131284402234) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040911055) (lf 1004418177570586674) (lf 16040911055) (lf 16040911055))) (node (node (lf 3154255887) (lf 3260781) (lf 7453313349478921994260) (lf 3154255887)) (node (lf 10994736881380117200906) (lf 864783497632940056) (lf 909835983628353606) (lf 10994736881380117200906)) (node (lf 46734814781461) (lf 1135039062123446362) (lf 46734814781461) (lf 46734814781461)) (node (lf 13872528070710259515496) (lf 108858027147334) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10182981046450943836164) (lf 927848735823216664) (lf 990882084149493796) (lf 10182981046450943836164)) (node (lf 1499191) (lf 837755298235498524) (lf 1499191) (lf 1499191)) (node (lf 12839492374438441861204) (lf 945860934504169484) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 115457138689183988937637950) (lf 630578718649188360) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 33537051025429) (lf 107214866645050) (lf 990885382684377130) (lf 33537051025429)) (node (lf 532543) (lf 136350717116500) (lf 532543) (lf 532543)) (node (lf 7047274567) (lf 90166329475108) (lf 7047274567) (lf 7047274567)) (node (lf 3375385) (lf 7453367386077380771848) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1138823) (lf 3326245) (lf 990866692060708872) (lf 1138823)) (node (lf 121506840682637) (lf 1008919579315667022) (lf 1044932977064640562) (lf 121506840682637)) (node (lf 614467) (lf 1080966176827719726) (lf 614467) (lf 614467)) (node (lf 16712016103) (lf 1004403883113906214) (lf 16712016103) (lf 16712016103))) (node (node (lf 11342585993) (lf 3244369) (lf 1044912086612508684) (lf 11342585993)) (node (lf 160531180961796) (lf 1134999474738790416) (lf 1044946171204288572) (lf 160531180961796)) (node (lf 44535523139655) (lf 1117024661869101120) (lf 44535523139655) (lf 44535523139655)) (node (lf 16577880275) (lf 107764957872188) (lf 16577880275) (lf 16577880275))) (node (node (lf 44531361898505) (lf 3219847) (lf 8117450179329202356244) (lf 44531361898505)) (node (lf 7449468967) (lf 864774696976515096) (lf 1098989367538319434) (lf 7449468967)) (node (lf 14430036119) (lf 74771019038728) (lf 14430036119) (lf 14430036119)) (node (lf 8389615675) (lf 1044946171204460618) (lf 8389615675) (lf 8389615675))) (node (node (lf 14429642887) (lf 1116999920441557020) (lf 8560199067492894195748) (lf 14429642887)) (node (lf 66524816023577) (lf 9298140883638609985564) (lf 66524816023577) (lf 66524816023577)) (node (lf 1827035) (lf 1004400583371014164) (lf 1827035) (lf 1827035)) (node (lf 8658034785) (lf 8559955857719852957704) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 4630618117) (lf 3195187) (lf 9002677717688710758412) (lf 4630618117)) (node (lf 778263) (lf 981902379597906006) (lf 990889780731052082) (lf 778263)) (node (lf 47834057990151) (lf 7600923349557583544374) (lf 47834057990151) (lf 47834057990151)) (node (lf 7315742763) (lf 860288695306485802) (lf 7315742763) (lf 7315742763))) (node (node (lf 13624254603) (lf 3440987) (lf 747678906030800916) (lf 13624254603)) (node (lf 127005875314855) (lf 8043708236831480463376) (lf 891820483728162884) (lf 127005875314855)) (node (lf 1513262256791076880) (lf 9298140911126400680014) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16980549875) (lf 14966161468) (lf 16980549875) (lf 16980549875))) (node (node (lf 87970662154376) (lf 107214866432035) (lf 8117513229723985657876) (lf 87970662154376)) (node (lf 11289920813158002606098) (lf 8043744270026546003992) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 67626072694859) (lf 1004418174752014344) (lf 67626072694859) (lf 67626072694859)) (node (lf 68727732084829) (lf 14966161488) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 12416393367) (lf 136350717116483) (lf 1098968476817391652) (lf 12416393367)) (node (lf 16711622825) (lf 837769597523804214) (lf 16711622825) (lf 16711622825)) (node (lf 843811) (lf 1004418175557320724) (lf 843811) (lf 843811)) (node (lf 3219847) (lf 7231889363602151653384) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1543577607) (lf 3522875) (lf 828739301277106188) (lf 1543577607)) (node (lf 8191210140627507527822) (lf 1135030264486920288) (lf 990893079265771576) (lf 8191210140627507527822)) (node (lf 1908935) (lf 1117024661198012470) (lf 1908935) (lf 1908935)) (node (lf 1957999) (lf 93465736896554) (lf 1957999) (lf 1957999))) (node (node (lf 9731940491) (lf 3309923) (lf 7231925398996240449556) (lf 9731940491)) (node (lf 128105521160357) (lf 1117024658647875600) (lf 8117513256112264724548) (lf 128105521160357)) (node (lf 120410953375891) (lf 138554572243028) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712130743) (lf 1044942878508122180) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161240211) (lf 981863889644052496) (lf 801730898994544676) (lf 14161240211)) (node (lf 16443138213) (lf 963862689703706652) (lf 16443138213) (lf 16443138213)) (node (lf 9224371956382669815962) (lf 1004392886252634124) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 140754468946164) (lf 1099000919389798492) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 6107389979) (lf 878304194132918326) (lf 8117459196424061763622) (lf 6107389979)) (node (lf 1126004372998078634) (lf 963875884648546368) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1990819) (lf 105014366797860) (lf 1990819) (lf 1990819)) (node (lf 3178765) (lf 828737105475076104) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13745036271623) (lf 3342661) (lf 8560181039900245147660) (lf 13745036271623)) (node (lf 12953329817) (lf 7895909104260166680592) (lf 990893080339775544) (lf 12953329817)) (node (lf 15772278987) (lf 7896134310629814681664) (lf 15772278987) (lf 15772278987)) (node (lf 140753663541480) (lf 122607492759602) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 5301723143) (lf 3285391) (lf 8560117993903508357140) (lf 5301723143)) (node (lf 12550758539) (lf 1008898685709058072) (lf 108858899562566) (lf 12550758539)) (node (lf 64327672045589) (lf 122606687084582) (lf 64327672045589) (lf 64327672045589)) (node (lf 13872528070710125199416) (lf 990900776048754758) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 10537345173) (lf 981891931351760920) (lf 7305793448880598712356) (lf 10537345173)) (node (lf 93696104730989123407757334) (lf 9297996768450533867548) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 139103322218715) (lf 1044912086343737356) (lf 139103322218715) (lf 139103322218715)) (node (lf 2105567) (lf 630578719991365640) (lf 2105567) (lf 2105567))) (node (node (lf 33537319477269) (lf 131954483085370) (lf 8560172049193664806954) (lf 33537319477269)) (node (lf 1581247) (lf 131955758006358) (lf 1581247) (lf 1581247)) (node (lf 16577798375) (lf 1004418176631062564) (lf 16577798375) (lf 16577798375)) (node (lf 3375389) (lf 882780301003620360) (lf 3375389) (lf 3375389)))))) (node (node (node (node (node (lf 155653) (lf 3359007) (lf 909801896888844296) (lf 155653)) (node (lf 51131384569869) (lf 107215269298240) (lf 1098971775352045610) (lf 51131384569869)) (node (lf 4362575929) (lf 1117012565630582874) (lf 4362575929) (lf 4362575929)) (node (lf 16577781927) (lf 1044957720103157796) (lf 16577781927) (lf 16577781927))) (node (node (lf 1188963496839159812) (lf 3342663) (lf 8560199054298754662412) (lf 1188963496839159812)) (node (lf 8265006124671490523280) (lf 783718703803252752) (lf 107757508788284) (lf 8265006124671490523280)) (node (lf 14832722117) (lf 131954280923200) (lf 14832722117) (lf 14832722117)) (node (lf 17181843688) (lf 1004411580903374904) (lf 17181843688) (lf 17181843688))) (node (node (lf 13892722831) (lf 3277173) (lf 909808493555843092) (lf 13892722831)) (node (lf 8633913991695749628042) (lf 1080959578281459736) (lf 1044943972449714246) (lf 8633913991695749628042)) (node (lf 12544308438262509764628) (lf 1004379691844468744) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 17249018101) (lf 108864469827654) (lf 17249018101) (lf 17249018101))) (node (node (lf 3691192343) (lf 107213659275292) (lf 8560172045895129923620) (lf 3691192343)) (node (lf 135801968418983) (lf 7896134290838605381660) (lf 135801968418983) (lf 135801968418983)) (node (lf 16980386013) (lf 76973062479884) (lf 16980386013) (lf 16980386013)) (node (lf 2056383) (lf 6051198663690790535176) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1597579) (lf 3162411) (lf 6051198665889813790732) (lf 1597579)) (node (lf 990879889489084556) (lf 117660831105108) (lf 8117450195821876772914) (lf 990879889489084556)) (node (lf 1728707) (lf 1080977171944161326) (lf 1728707) (lf 1728707)) (node (lf 136904835899561) (lf 909832139229970470) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1812045835) (lf 3277139) (lf 7231862348601457147924) (lf 1812045835)) (node (lf 15369314469) (lf 7084387473004291375120) (lf 127550328799292) (lf 15369314469)) (node (lf 131405532717255) (lf 1008919572671791182) (lf 131405532717255) (lf 131405532717255)) (node (lf 9224480056519836713138) (lf 12818448444) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5435957261) (lf 3506557) (lf 8117459186528457113620) (lf 5435957261)) (node (lf 131403384971407) (lf 927825091759816728) (lf 120953527566416) (lf 131403384971407)) (node (lf 2040023) (lf 1004410478170505224) (lf 2040023) (lf 2040023)) (node (lf 16980599019) (lf 1099000918181838922) (lf 16980599019) (lf 16980599019))) (node (node (lf 31337759301653) (lf 107215269986368) (lf 1044925280483409956) (lf 31337759301653)) (node (lf 12416639129) (lf 9298275991627431346204) (lf 12416639129) (lf 12416639129)) (node (lf 12987084341976450695248) (lf 81370236289044) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 17249050849) (lf 738665109706276872) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 10000343173) (lf 3359031) (lf 8117306059743079727116) (lf 10000343173)) (node (lf 1564833) (lf 1117010368419266646) (lf 8560280139982768406578) (lf 1564833)) (node (lf 12027736550504384708614) (lf 927841584434233398) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040943819) (lf 1004410480452206634) (lf 16040943819) (lf 16040943819))) (node (node (lf 13624500363) (lf 3277149) (lf 6567806583544469602324) (lf 13624500363)) (node (lf 8486322024707362447522) (lf 1008885487811330064) (lf 909834882237677636) (lf 8486322024707362447522)) (node (lf 63227757764691) (lf 1135039061318139982) (lf 63227757764691) (lf 63227757764691)) (node (lf 2023543) (lf 909834889686761540) (lf 2023543) (lf 2023543))) (node (node (lf 5570207763) (lf 138551552344099) (lf 9003001981259928535060) (lf 5570207763)) (node (lf 16308953267) (lf 9298140881439586730008) (lf 16308953267) (lf 16308953267)) (node (lf 121510733439179) (lf 1044957718224109576) (lf 121510733439179) (lf 121510733439179)) (node (lf 70926889492541) (lf 1044950569250971730) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 12416393365) (lf 878307492130979886) (lf 7231952430489609371686) (lf 12416393365)) (node (lf 9150449853405433495704) (lf 1008906383364194358) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 1925349) (lf 81371108990996) (lf 1925349) (lf 1925349)) (node (lf 3293443) (lf 8117369107938839773192) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4765048839) (lf 3375425) (lf 1044912086343712780) (lf 4765048839)) (node (lf 6509830173) (lf 756688309945827344) (lf 7748515317645549535288) (lf 6509830173)) (node (lf 1908873) (lf 9150449853951027707962) (lf 1908873) (lf 1908873)) (node (lf 13503516619794991923246) (lf 1004403883919212594) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10537279629) (lf 3260777) (lf 8117369114535909539860) (lf 10537279629)) (node (lf 1044928033423917192) (lf 7084252369413516525592) (lf 990899677409542212) (lf 1044928033423917192)) (node (lf 1089988771729391762) (lf 1080987070233313366) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577650871) (lf 122608700719172) (lf 16577650871) (lf 16577650871))) (node (node (lf 46731190509587) (lf 1135014318145765392) (lf 828752496758816804) (lf 46731190509587)) (node (lf 16443023509) (lf 1134999475544096796) (lf 16443023509) (lf 16443023509)) (node (lf 68725718605909) (lf 122604942229516) (lf 68725718605909) (lf 68725718605909)) (node (lf 1056891) (lf 1099005867393450088) (lf 1056891) (lf 1056891))) (node (node (lf 12550627475) (lf 981891933365026870) (lf 7748434245155675324458) (lf 12550627475)) (node (lf 68723839311931) (lf 113260972638286) (lf 68723839311931) (lf 68723839311931)) (node (lf 16443547845) (lf 891817740586237988) (lf 16443547845) (lf 16443547845)) (node (lf 3326221) (lf 74772159889416) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 155659) (lf 3490079) (lf 945830694042075144) (lf 155659)) (node (lf 85837127663780156267462668) (lf 131954483134528) (lf 9003056036550084984874) (lf 85837127663780156267462668)) (node (lf 140750441922744) (lf 136355549347960) (lf 140750441922744) (lf 140750441922744)) (node (lf 197920146923622) (lf 1098983323445657636) (lf 197920146923622) (lf 197920146923622))) (node (node (lf 10268778631) (lf 3260747) (lf 1044912086343876620) (lf 10268778631)) (node (lf 417827) (lf 927833891879370768) (lf 107759387836476) (lf 417827)) (node (lf 14765605060) (lf 8265105220901695832128) (lf 14765605060) (lf 14765605060)) (node (lf 8255332435) (lf 1004418177973239864) (lf 8255332435) (lf 8255332435))) (node (node (lf 13892706439) (lf 3375481) (lf 1044916484390223892) (lf 13892706439)) (node (lf 11409850508) (lf 1080963976328036376) (lf 1098989367538090058) (lf 11409850508)) (node (lf 65426781003799) (lf 738665112055087112) (lf 65426781003799) (lf 65426781003799)) (node (lf 17249018089) (lf 1099000917913403462) (lf 17249018089) (lf 17249018089))) (node (node (lf 5838921751) (lf 878307490923020316) (lf 891802891542118436) (lf 5838921751)) (node (lf 9076653869361651925142) (lf 1008892084881096732) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1135030266232520860) (lf 860277698713649172) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1958111) (lf 666607515668217864) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1089541) (lf 3359023) (lf 7231790286609372577804) (lf 1089541)) (node (lf 270359) (lf 123156241842260) (lf 7748524321546269409330) (lf 270359)) (node (lf 178125514752004) (lf 1080987067548958766) (lf 178125514752004) (lf 178125514752004)) (node (lf 16175145129) (lf 1004423674323501094) (lf 16175145129) (lf 16175145129))) (node (node (lf 2885902347) (lf 3359063) (lf 7748371182666264117268) (lf 2885902347)) (node (lf 56628540203047) (lf 864770298930003984) (lf 1044956066809086012) (lf 56628540203047)) (node (lf 1071978770998051014) (lf 8265105228598277226574) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 68727329415253) (lf 122609640030268) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 79724190736521) (lf 3408255) (lf 7748542319452104507412) (lf 79724190736521)) (node (lf 1071961176664227982) (lf 9150512885654113337368) (lf 134148204101712) (lf 1071961176664227982)) (node (lf 1843353) (lf 909832137216704520) (lf 1843353) (lf 1843353)) (node (lf 16846315707) (lf 120952655151184) (lf 16846315707) (lf 16846315707))) (node (node (lf 10330320810210796666888) (lf 119859855032410) (lf 8560235096289913225252) (lf 10330320810210796666888)) (node (lf 101717107875993) (lf 927837192024866862) (lf 101717107875993) (lf 101717107875993)) (node (lf 12987084341976450596896) (lf 891794096455729172) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 17249018049) (lf 738665111048454152) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 13221601413) (lf 3178809) (lf 7305712370893166362636) (lf 13221601413)) (node (lf 1564827) (lf 131956026663002) (lf 9003056040948131495986) (lf 1564827)) (node (lf 15503909063) (lf 1116992771199762486) (lf 15503909063) (lf 15503909063)) (node (lf 15772246187) (lf 93464864358442) (lf 15772246187) (lf 15772246187))) (node (node (lf 15944059559941) (lf 3440993) (lf 7453250299084138692628) (lf 15944059559941)) (node (lf 101716168335525) (lf 1080981567977472016) (lf 909834884116725828) (lf 101716168335525)) (node (lf 50033618214931) (lf 1135024762163740756) (lf 50033618214931) (lf 50033618214931)) (node (lf 8121147447) (lf 107764957970500) (lf 8121147447) (lf 8121147447))) (node (node (lf 10134659219) (lf 878297594512916496) (lf 7231871364596804927524) (lf 10134659219)) (node (lf 133602945163411) (lf 1117024659184746520) (lf 133602945163411) (lf 133602945163411)) (node (lf 121510733373595) (lf 1098953083654496264) (lf 121510733373595) (lf 121510733373595)) (node (lf 68726792364093) (lf 1098993765584617535) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 6789122479188201341064) (lf 981891932828155950) (lf 1098969576328626214) (lf 6789122479188201341064)) (node (lf 67624059232307) (lf 864793394311331898) (lf 67624059232307) (lf 67624059232307)) (node (lf 1925351) (lf 1004393987374891044) (lf 1925351) (lf 1925351)) (node (lf 3178761) (lf 7231952413996934955016) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13355786375) (lf 3522881) (lf 8117450174931155845132) (lf 13355786375)) (node (lf 4362346513) (lf 8264825971336519286800) (lf 9002893914660080746552) (lf 4362346513)) (node (lf 50033081278475) (lf 8043744288718243676218) (lf 50033081278475) (lf 50033081278475)) (node (lf 16175194287) (lf 105015306485810) (lf 16175194287) (lf 16175194287))) (node (node (lf 1155205) (lf 3178861) (lf 828743699323617300) (lf 1155205)) (node (lf 1400875) (lf 9297861658262689251352) (lf 1098986069003436100) (lf 1400875)) (node (lf 64327672045651) (lf 1080987070501748826) (lf 64327672045651) (lf 64327672045651)) (node (lf 70926621122665) (lf 909835989198389318) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 83418980732527781374738436) (lf 878301993096364056) (lf 909817289648865316) (lf 83418980732527781374738436)) (node (lf 1098979476094877844) (lf 819740899725983772) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 53332555767837) (lf 891789698409218060) (lf 53332555767837) (lf 53332555767837)) (node (lf 1007727) (lf 6051162634893771505672) (lf 1007727) (lf 1007727))) (node (node (lf 14698373275) (lf 1135014320695902262) (lf 828755795293700138) (lf 14698373275)) (node (lf 11658900736126696767516) (lf 117659019165780) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 1892455) (lf 909817291058266148) (lf 1892455) (lf 1892455)) (node (lf 3277077) (lf 74774038937608) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1138821) (lf 3227941) (lf 1098953083654373384) (lf 1138821)) (node (lf 121506572230797) (lf 113262784577614) (lf 9002839868166017318962) (lf 121506572230797)) (node (lf 1597507) (lf 1080963977804431406) (lf 1597507) (lf 1597507)) (node (lf 24160174185) (lf 860285396503117862) (lf 24160174185) (lf 24160174185))) (node (node (lf 92919001325701) (lf 3539279) (lf 8560280119092047478796) (lf 92919001325701)) (node (lf 1466531) (lf 1008898685172187152) (lf 1098987168514752572) (lf 1466531)) (node (lf 120959836651660) (lf 1080987068756918336) (lf 120959836651660) (lf 120959836651660)) (node (lf 16846332147) (lf 122607895412792) (lf 16846332147) (lf 16846332147))) (node (node (lf 9346855575561) (lf 3506553) (lf 7453367392674450538516) (lf 9346855575561)) (node (lf 1433647) (lf 1080966175351324696) (lf 9003002010946742485066) (lf 1433647)) (node (lf 14430134471) (lf 860285394489851912) (lf 14430134471) (lf 14430134471)) (node (lf 2056315) (lf 1004418179181199434) (lf 2056315) (lf 2056315))) (node (node (lf 12282159251) (lf 981891931620196380) (lf 891802893421166628) (lf 12282159251)) (node (lf 35737953558553) (lf 8043744272225569259548) (lf 35737953558553) (lf 35737953558553)) (node (lf 778327) (lf 1004393986301149204) (lf 778327) (lf 778327)) (node (lf 8658067577) (lf 666607517010395144) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 4630585349) (lf 3244337) (lf 7748299120674179547148) (lf 4630585349)) (node (lf 221199) (lf 16107724884) (lf 909824988512075826) (lf 221199)) (node (lf 1613957) (lf 837769591886659638) (lf 1613957) (lf 1613957)) (node (lf 7449976939) (lf 1098983323579875366) (lf 7449976939) (lf 7449976939))) (node (node (lf 9597722763) (lf 3539287) (lf 9002749779680795328532) (lf 9597722763)) (node (lf 96218610196615) (lf 9298023783451228373008) (lf 1099005860212703292) (lf 96218610196615)) (node (lf 8781650092016033906830) (lf 8265123242996786741326) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1675405039932162132) (lf 127558314950716) (lf 1675405039932162132) (lf 1675405039932162132))) (node (node (lf 79724123619464) (lf 13087604771) (lf 1044916484390387732) (lf 79724123619464)) (node (lf 20401618960) (lf 131951596568600) (lf 9003056064037875679324) (lf 20401618960)) (node (lf 1794139) (lf 74773166686216) (lf 1794139) (lf 1794139)) (node (lf 9298289549712696230074) (lf 127558314950736) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 84122774184073) (lf 16107724968) (lf 990882085223497764) (lf 84122774184073)) (node (lf 12953526425) (lf 131953073651758) (lf 12953526425) (lf 12953526425)) (node (lf 1153045214564941984) (lf 81370236452884) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 9482761497348356702400) (lf 9002749773083725561864) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 7231862348606289805445) (lf 3391803) (lf 8560090967907697573900) (lf 7231862348606289805445)) (node (lf 1826967) (lf 1117015863829921888) (lf 909828284765143096) (lf 1826967)) (node (lf 1630405) (lf 8265123229802647207990) (lf 1630405) (lf 1630405)) (node (lf 24428519530) (lf 1044940128319766570) (lf 24428519530) (lf 24428519530))) (node (node (lf 1206980094371930122) (lf 3162467) (lf 9002776801278559600660) (lf 1206980094371930122)) (node (lf 128105521160359) (lf 1080987065535692816) (lf 1044942872669454404) (lf 128105521160359)) (node (lf 102158438002440724053245970) (lf 131956428505172) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7986667575) (lf 1004418178778546244) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013723795) (lf 927848735286345744) (lf 6789203550022498926628) (lf 12013723795)) (node (lf 12416606357) (lf 837761900137103388) (lf 12416606357) (lf 12416606357)) (node (lf 8191345281055680184474) (lf 1004384090159480844) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139105067245789) (lf 1044957723861254236) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 3959660571) (lf 131954482987054) (lf 8117450189224807006246) (lf 3959660571)) (node (lf 94905178124558541550600218) (lf 1135009371954053178) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990891) (lf 1004400584444756004) (lf 1990891) (lf 1990891)) (node (lf 3293449) (lf 7748461248061741924360) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13356032135) (lf 3227973) (lf 7453376395475658784780) (lf 13356032135)) (node (lf 10805813393) (lf 6862891436130552741904) (lf 1098979471933440056) (lf 10805813393)) (node (lf 12175328513094792527882) (lf 9298167921729048674362) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040911023) (lf 1004423675128807474) (lf 16040911023) (lf 16040911023))) (node (node (lf 5301739535) (lf 3309933) (lf 828743700665794580) (lf 5301739535)) (node (lf 12550791339) (lf 92369177968664) (lf 945864778902536262) (lf 12550791339)) (node (lf 64327135158293) (lf 1117024664016584800) (lf 64327135158293) (lf 64327135158293)) (node (lf 13872528070710259515448) (lf 122608834707526) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10182981046451145187332) (lf 107212584943640) (lf 1044925280483246116) (lf 10182981046451145187332)) (node (lf 31339772796967) (lf 8264979100320919928860) (lf 31339772796967) (lf 31339772796967)) (node (lf 12839366271999406669852) (lf 945832893937762316) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2105595) (lf 7231754255613330292744) (lf 2105595) (lf 2105595))) (node (node (lf 51129237069845) (lf 963877535123947578) (lf 1098971775351881770) (lf 51129237069845)) (node (lf 516155) (lf 138549740404820) (lf 516155) (lf 516155)) (node (lf 7047274535) (lf 122606553006116) (lf 7047274535) (lf 7047274535)) (node (lf 3408153) (lf 882780299124572168) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1204359) (lf 3162407) (lf 9003001974662858768392) (lf 1204359)) (node (lf 121506572181645) (lf 131955220398115) (lf 97863783120946) (lf 121506572181645)) (node (lf 680003) (lf 9150422825756193669166) (lf 680003) (lf 680003)) (node (lf 136904835915945) (lf 105014501015590) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 11342651529) (lf 3293521) (lf 9003056020057410568204) (lf 11342651529)) (node (lf 160531180961796) (lf 1080959577744588816) (lf 111057922768956) (lf 160531180961796)) (node (lf 61028331806791) (lf 1135039060378615872) (lf 61028331806791) (lf 61028331806791)) (node (lf 16577880243) (lf 107758515421244) (lf 16577880243) (lf 16577880243))) (node (node (lf 5435957263) (lf 3375485) (lf 8560172037099036901396) (lf 5435957263)) (node (lf 61026049777679) (lf 8043645190834743672856) (lf 990907372917112912) (lf 61026049777679)) (node (lf 9076798001593970114710) (lf 105012487749640) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8255332443) (lf 1044957722653294666) (lf 8255332443) (lf 8255332443))) (node (node (lf 14429905047) (lf 1135014318951071772) (lf 909817291930681380) (lf 14429905047)) (node (lf 1405158271937331224) (lf 1080987066340999196) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1827031) (lf 860288693830090772) (lf 1827031) (lf 1827031)) (node (lf 8658034753) (lf 666607518889443336) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 2483200005) (lf 3227955) (lf 738667308729532428) (lf 2483200005)) (node (lf 86441664369572614215221262) (lf 1008923975214694486) (lf 97863783284786) (lf 86441664369572614215221262)) (node (lf 56630687883271) (lf 864791189650931766) (lf 56630687883271) (lf 56630687883271)) (node (lf 7449960523) (lf 1004403883382341674) (lf 7449960523) (lf 7449960523))) (node (node (lf 11476787339) (lf 3490139) (lf 7231871355800711905300) (lf 11476787339)) (node (lf 100617059360903) (lf 8265069165716397735952) (lf 7748524331441874059332) (lf 100617059360903)) (node (lf 184723389923344) (lf 1080987069696442446) (lf 184723389923344) (lf 184723389923344)) (node (lf 16980582645) (lf 134153237332028) (lf 16980582645) (lf 16980582645))) (node (node (lf 1204243) (lf 13086916643) (lf 8560235087493820203028) (lf 1204243)) (node (lf 11289920815357025861650) (lf 8265105198911463276568) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 50033349713947) (lf 990866691188293640) (lf 50033349713947) (lf 50033349713947)) (node (lf 68727732084797) (lf 134148203995216) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 88520954912905) (lf 136352529449080) (lf 7231925408891845099558) (lf 88520954912905)) (node (lf 16711622809) (lf 864791195288076342) (lf 16711622809) (lf 16711622809)) (node (lf 942187) (lf 990873288258060308) (lf 942187) (lf 942187)) (node (lf 3227907) (lf 6789203534629336137736) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2617319431) (lf 3178813) (lf 7231952416195958210572) (lf 2617319431)) (node (lf 1318945) (lf 136355549569144) (lf 101162318004280) (lf 1318945)) (node (lf 1630345) (lf 1135039059707527222) (lf 1630345) (lf 1630345)) (node (lf 7449960527) (lf 122606955888682) (lf 7449960527) (lf 7449960527))) (node (node (lf 10537246859) (lf 3342691) (lf 7305712375291212873748) (lf 10537246859)) (node (lf 128104447385737) (lf 1135039057157390352) (lf 8560235113882099269700) (lf 128104447385737)) (node (lf 133605092909203) (lf 8265123247394833252438) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577880279) (lf 1044942872669577284) (lf 16577880279) (lf 16577880279))) (node (node (lf 14161436819) (lf 981891930814890000) (lf 9002812838871671652388) (lf 14161436819)) (node (lf 16443138197) (lf 981877088213221404) (lf 16443138197) (lf 16443138197)) (node (lf 1810525) (lf 860278797688422412) (lf 1810525) (lf 1810525)) (node (lf 1153060609606975708) (lf 127556167499880) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 10537361555) (lf 878307492667850806) (lf 891803992932794406) (lf 10537361555)) (node (lf 1126004372998078618) (lf 1008911880922333248) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1597603) (lf 122606552842276) (lf 1597603) (lf 1597603)) (node (lf 3195149) (lf 9002839845076273135624) (lf 3195149) (lf 3195149)))) (node (node (node (lf 9739988966106397196292) (lf 3162439) (lf 891789699281633292) (lf 9739988966106397196292)) (node (lf 15100813465) (lf 8043483056850111528976) (lf 9003002001051137835064) (lf 15100813465)) (node (lf 13893197963) (lf 8265069192104676802624) (lf 13893197963) (lf 13893197963)) (node (lf 140753663541480) (lf 1099000916571226162) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 5301985295) (lf 3482023) (lf 828743702544842772) (lf 5301985295)) (node (lf 15772115115) (lf 131952670867480) (lf 1098987168514834502) (lf 15772115115)) (node (lf 64327135043605) (lf 122608834625599) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905775554793) (lf 1004423676470984774) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10268876933) (lf 1008913529116033048) (lf 7453367401470543560740) (lf 10268876933)) (node (lf 93696104730988573316399126) (lf 864776895999770652) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 123709890977949) (lf 1044940126306500620) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105535) (lf 8117197971152999383048) (lf 2105535) (lf 2105535))) (node (node (lf 33537319477261) (lf 1116999922454822970) (lf 882798992701292586) (lf 33537319477261)) (node (lf 1564859) (lf 1117010366607327318) (lf 1564859) (lf 1564859)) (node (lf 15638257863) (lf 990896932388569124) (lf 15638257863) (lf 15638257863)) (node (lf 3391773) (lf 9002893888271801679880) (lf 3391773) (lf 3391773)))))) (node (node (node (node (node (lf 286725) (lf 3408159) (lf 8117477194329896861704) (lf 286725)) (node (lf 85837127537679366701088780) (lf 963877535526600768) (lf 9002956957358282653738) (lf 85837127537679366701088780)) (node (lf 8657575997) (lf 131956429095008) (lf 8657575997) (lf 8657575997)) (node (lf 15503777959) (lf 105014367191076) (lf 15503777959) (lf 15503777959))) (node (node (lf 92918464454791) (lf 3162443) (lf 9002920912068589207564) (lf 92918464454791)) (node (lf 303139) (lf 819747500822282256) (lf 945863679390810172) (lf 303139)) (node (lf 13624713357) (lf 1116998268757901376) (lf 13624713357) (lf 13624713357)) (node (lf 1990771) (lf 101161445752888) (lf 1990771) (lf 1990771))) (node (node (lf 11745222795) (lf 3309941) (lf 81369229656084) (lf 11745222795)) (node (lf 11476967565) (lf 7600878297068635340824) (lf 945866977925791818) (lf 11476967565)) (node (lf 1761367) (lf 666607518017028104) (lf 1761367) (lf 1761367)) (node (lf 16712114409) (lf 108858899685446) (lf 16712114409) (lf 16712114409))) (node (node (lf 5838675991) (lf 878297595318222876) (lf 882795694166409252) (lf 5838675991)) (node (lf 135801968320663) (lf 8265069172313467502620) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101304989) (lf 1098983321835044876) (lf 15101304989) (lf 15101304989)) (node (lf 2023663) (lf 6272559592575707807752) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1335443) (lf 3244331) (lf 6567707499954620760076) (lf 1335443)) (node (lf 990878240020267148) (lf 119852807913507) (lf 8560172053591711318066) (lf 990878240020267148)) (node (lf 1613893) (lf 131953072963630) (lf 1613893) (lf 1613893)) (node (lf 15638241449) (lf 1004413778718703654) (lf 15638241449) (lf 15638241449))) (node (node (lf 2885787659) (lf 3342675) (lf 7305649324896429572116) (lf 2885787659)) (node (lf 1351813) (lf 1080966174814453776) (lf 7248412732) (lf 1351813)) (node (lf 113813078204559) (lf 131955220447310) (lf 113813078204559) (lf 113813078204559)) (node (lf 2007157) (lf 6375997500) (lf 2007157) (lf 2007157))) (node (node (lf 2214731785) (lf 3539325) (lf 891794097328144404) (lf 2214731785)) (node (lf 855780147877691534) (lf 7896134288639582126104) (lf 1098999263142838352) (lf 855780147877691534)) (node (lf 1761433) (lf 891817738707189768) (lf 1761433) (lf 1761433)) (node (lf 16980599003) (lf 115455096930384) (lf 16980599003) (lf 16980599003))) (node (node (lf 31337759301641) (lf 113262785265742) (lf 90167201890340) (lf 31337759301641)) (node (lf 16711622839) (lf 819750800967778350) (lf 16711622839) (lf 16711622839)) (node (lf 12986944728738600452128) (lf 122605479100436) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 17249050817) (lf 7231862342004387381256) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 11074084997) (lf 3424567) (lf 7231871351402665394188) (lf 11074084997)) (node (lf 1826977) (lf 1135024766928781398) (lf 990889781804892210) (lf 1826977)) (node (lf 14430101703) (lf 8265069186607118663734) (lf 14430101703) (lf 14430101703)) (node (lf 16040943787) (lf 891817740988891178) (lf 16040943787) (lf 16040943787))) (node (node (lf 7453250302387237781643) (lf 3318163) (lf 6789167512429386874900) (lf 7453250302387237781643)) (node (lf 8486285992611741450374) (lf 131951059697680) (lf 7748542345840383574084) (lf 8486285992611741450374)) (node (lf 63228026200147) (lf 981902372551442516) (lf 63228026200147) (lf 63228026200147)) (node (lf 8121147507) (lf 909834883244310596) (lf 8121147507) (lf 8121147507))) (node (node (lf 3422740499) (lf 878285499884830736) (lf 1044916484659019796) (lf 3422740499)) (node (lf 12550824083) (lf 1080987066072563736) (lf 12550824083) (lf 12550824083)) (node (lf 138003542139091) (lf 105012488142856) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727329366109) (lf 1044957723190165586) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10805780617) (lf 927848737299611694) (lf 882796790993616934) (lf 10805780617)) (node (lf 1531963) (lf 131953610522678) (lf 1531963) (lf 1531963)) (node (lf 1990885) (lf 122605479493652) (lf 1990885) (lf 1990885)) (node (lf 3318163) (lf 801715507710803976) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9597689991) (lf 3408193) (lf 76973062193164) (lf 9597689991)) (node (lf 2214797329) (lf 6715299469142098378768) (lf 8117450199120411656248) (lf 2214797329)) (node (lf 127556637982856) (lf 1080977172749467706) (lf 127556637982856) (lf 127556637982856)) (node (lf 16175194347) (lf 882810542271004722) (lf 16175194347) (lf 16175194347))) (node (node (lf 1187981) (lf 3309929) (lf 8560090972305744085012) (lf 1187981)) (node (lf 8560118005452542083208) (lf 8043483061248158040088) (lf 9003002007648207601732) (lf 8560118005452542083208)) (node (lf 1089990970752647314) (lf 9150593984532266614870) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 9150697582724241866934) (lf 1098986074036666436) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 46731190542357) (lf 878287699444989976) (lf 7748461263454904713252) (lf 46731190542357)) (node (lf 101167016476820) (lf 6862972507520915324956) (lf 101167016476820) (lf 101167016476820)) (node (lf 51133398294557) (lf 882810539720867852) (lf 51133398294557) (lf 51133398294557)) (node (lf 1056887) (lf 134148204101727) (lf 1056887) (lf 1056887))) (node (node (lf 14698111123) (lf 1008913531129298998) (lf 9002812842170206535722) (lf 14698111123)) (node (lf 68723570860061) (lf 1008919577503727694) (lf 68723570860061) (lf 68723570860061)) (node (lf 16443547813) (lf 891802892548751396) (lf 16443547813) (lf 16443547813)) (node (lf 3178773) (lf 945830694041911304) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 548875) (lf 3522847) (lf 990866690986868744) (lf 548875)) (node (lf 85837127663781805736230924) (lf 1116999922857476160) (lf 1098971775352274986) (lf 85837127663781805736230924)) (node (lf 1153027620231119008) (lf 138554572603516) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 197920146923622) (lf 1098968476817285156) (lf 197920146923622) (lf 197920146923622))) (node (node (lf 11342520455) (lf 3293515) (lf 76973062357004) (lf 11342520455)) (node (lf 1351843) (lf 92368641097744) (lf 1098986069003108412) (lf 1351843)) (node (lf 120959836651660) (lf 1080981571198697536) (lf 120959836651660) (lf 120959836651660)) (node (lf 8255332403) (lf 1004423675531460664) (lf 8255332403) (lf 8255332403))) (node (node (lf 13892968591) (lf 3408249) (lf 81371108704276) (lf 13892968591)) (node (lf 1392780) (lf 7084387477402337886232) (lf 8117513259410799607882) (lf 1392780)) (node (lf 12618104422856248672326) (lf 1004392885984198664) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 17249018041) (lf 111057050402890) (lf 17249018041) (lf 17249018041))) (node (node (lf 10268893331) (lf 927848736091652124) (lf 7748524313849688014884) (lf 10268893331)) (node (lf 9076653869361651826838) (lf 131951865004060) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1826911) (lf 738671709124853780) (lf 1826911) (lf 1826911)) (node (lf 1958079) (lf 7231790284410349322248) (lf 1958079) (lf 1958079)))) (node (node (node (lf 872488965) (lf 3457327) (lf 7305577262904345001996) (lf 872488965)) (node (lf 270351) (lf 123158389325908) (lf 891810590002561074) (lf 270351)) (node (lf 1459212463387459588) (lf 1117024660661141550) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 16712016041) (lf 1044957720237375526) (lf 16712016041) (lf 16712016041))) (node (node (lf 5033385995) (lf 3408215) (lf 8117306064141126238228) (lf 5033385995)) (node (lf 10847144907794593103878) (lf 8265006115321614434320) (lf 120953527566396) (lf 10847144907794593103878)) (node (lf 999912930287337614) (lf 1080981572138221646) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 68727597867093) (lf 120959097602108) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 88520417976457) (lf 3441023) (lf 8117477200926966628372) (lf 88520417976457)) (node (lf 4362461201) (lf 963853888913047576) (lf 9003002015344788996178) (lf 4362461201)) (node (lf 16711950489) (lf 909801897895477256) (lf 16711950489) (lf 16711950489)) (node (lf 16846250203) (lf 122610311200848) (lf 16846250203) (lf 16846250203))) (node (node (lf 10330428900450345598996) (lf 123158389915744) (lf 945846088949710884) (lf 10330428900450345598996)) (node (lf 136901614297257) (lf 95668786593838) (lf 136901614297257) (lf 136901614297257)) (node (lf 17248821469) (lf 1004411578487455764) (lf 17248821469) (lf 17248821469)) (node (lf 17248952545) (lf 7748371176069194350600) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 11074183301) (lf 3211577) (lf 7453286323483111211020) (lf 11074183301)) (node (lf 1826971) (lf 1117012567442522202) (lf 1098976173398786098) (lf 1826971)) (node (lf 14430036103) (lf 1135007169977679926) (lf 14430036103) (lf 14430036103)) (node (lf 1126030764498567338) (lf 945860936517435434) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 9887580933094851559428) (lf 3490145) (lf 8117333085738890510356) (lf 9887580933094851559428)) (node (lf 92919941079177) (lf 8265123208911926280208) (lf 9002920942854914785348) (lf 92919941079177)) (node (lf 63228026183699) (lf 1008926169741606996) (lf 63228026183699) (lf 63228026183699)) (node (lf 7986896983) (lf 107758515519556) (lf 7986896983) (lf 7986896983))) (node (node (lf 10403094675) (lf 878301992559493136) (lf 747687703466000420) (lf 10403094675)) (node (lf 133603213598867) (lf 1135039057694261272) (lf 133603213598867) (lf 133603213598867)) (node (lf 120410684874907) (lf 1099000913752653832) (lf 120410684874907) (lf 120410684874907)) (node (lf 114852675792889672658419804) (lf 1098993770618060882) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1269787) (lf 1008913530592428078) (lf 7305793449980110340134) (lf 1269787)) (node (lf 67624059232299) (lf 1008908582387449914) (lf 67624059232299) (lf 67624059232299)) (node (lf 1990887) (lf 860280998322323492) (lf 1990887) (lf 1990887)) (node (lf 3211529) (lf 7305739390291907379208) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11208351879) (lf 3547567) (lf 8560172032700990390284) (lf 11208351879)) (node (lf 6509830161) (lf 1080947483116503056) (lf 945857082321141816) (lf 6509830161)) (node (lf 58829979607051) (lf 8265105217603160948794) (lf 58829979607051) (lf 58829979607051)) (node (lf 16040943823) (lf 97862910869554) (lf 16040943823) (lf 16040943823))) (node (node (lf 1286285) (lf 3195245) (lf 7231952420594004721684) (lf 1286285)) (node (lf 10994736881380318601250) (lf 783718704340123672) (lf 909835981749305414) (lf 10994736881380318601250)) (node (lf 51132995624981) (lf 9150593986731289870426) (lf 51132995624981) (lf 51132995624981)) (node (lf 66528306077753) (lf 909835982755938374) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10182981046451145187346) (lf 878304192119652376) (lf 90165322678308) (lf 10182981046451145187346)) (node (lf 134152365310100) (lf 1080963976596471836) (lf 134152365310100) (lf 134152365310100)) (node (lf 68725987057693) (lf 1004411577950584844) (lf 68725987057693) (lf 68725987057693)) (node (lf 1007711) (lf 6567671468958578475016) (lf 1007711) (lf 1007711))) (node (node (lf 8043618171440365453450) (lf 878307492936286266) (lf 882798990016872490) (lf 8043618171440365453450)) (node (lf 1423205656064114716) (lf 123156577386580) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 7449944167) (lf 1004413778584485924) (lf 7449944167) (lf 7449944167)) (node (lf 3293461) (lf 1098953083654209544) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1204357) (lf 3260709) (lf 9002956938666584981512) (lf 1204357)) (node (lf 88521223348365) (lf 963883583041880142) (lf 882803388063383602) (lf 88521223348365)) (node (lf 565315) (lf 7084387489496965791790) (lf 565315) (lf 565315)) (node (lf 136905372803303) (lf 1004400584578973734) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 11342520453) (lf 3178833) (lf 990868891083964428) (lf 11342520453)) (node (lf 1351717) (lf 131952670801936) (lf 111056043720764) (lf 1351717)) (node (lf 14765555852) (lf 9150593972437638709312) (lf 14765555852) (lf 14765555852)) (node (lf 16443662547) (lf 1098983324787834936) (lf 16443662547) (lf 16443662547))) (node (node (lf 1140973581) (lf 3539321) (lf 882786896194338836) (lf 1140973581)) (node (lf 3154468903) (lf 9297996766251510611992) (lf 1044946171472969802) (lf 3154468903)) (node (lf 16577650899) (lf 1004400582565707784) (lf 16577650899) (lf 16577650899)) (node (lf 8389615723) (lf 1004423676739420234) (lf 8389615723) (lf 8389615723))) (node (node (lf 14429642899) (lf 1008913529384468508) (lf 909817290051633188) (lf 14429642899)) (node (lf 66524816023607) (lf 8265105201110486532124) (lf 66524816023607) (lf 66524816023607)) (node (lf 778319) (lf 860280997248581652) (lf 778319) (lf 778319)) (node (lf 8658067553) (lf 7748299118475156291592) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1409392645) (lf 3326257) (lf 8559955859918876213260) (lf 1409392645)) (node (lf 778267) (lf 136352529055828) (lf 9002920932959310135346) (lf 778267)) (node (lf 1630279) (lf 1080966177364590646) (lf 1630279) (lf 1630279)) (node (lf 8255283307) (lf 1099000915765919782) (lf 8255283307) (lf 8255283307))) (node (node (lf 10403029131) (lf 3359067) (lf 6567788569145960087572) (lf 10403029131)) (node (lf 127005338443943) (lf 927820693713305616) (lf 134148204101692) (lf 127005338443943)) (node (lf 53331750412305) (lf 1080983771161509966) (lf 53331750412305) (lf 53331750412305)) (node (lf 1675407238955417684) (lf 7248273468) (lf 1675407238955417684) (lf 1675407238955417684))) (node (node (lf 87970662170764) (lf 107214061027363) (lf 81371108868116) (lf 87970662170764)) (node (lf 1466419) (lf 1116976278525345816) (lf 1098999263142969436) (lf 1466419)) (node (lf 51133398278219) (lf 122604673957896) (lf 51133398278219) (lf 51133398278219)) (node (lf 2072701) (lf 12818677840) (lf 2072701) (lf 2072701))) (node (node (lf 10268893333) (lf 136350717116451) (lf 9003001990056021557284) (lf 10268893333)) (node (lf 16711688377) (lf 1116988376374771758) (lf 16711688377) (lf 16711688377)) (node (lf 876647) (lf 122605479264276) (lf 876647) (lf 876647)) (node (lf 3162371) (lf 6789149491433807593480) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1105927) (lf 3440955) (lf 801717706734059532) (lf 1105927)) (node (lf 1564815) (lf 1117015865977405536) (lf 101160438956088) (lf 1564815)) (node (lf 15637995717) (lf 1080987068085829686) (lf 15637995717) (lf 15637995717)) (node (lf 200119438647402) (lf 1044957720505810986) (lf 200119438647402) (lf 200119438647402))) (node (node (lf 1206980094170578948) (lf 3195235) (lf 6789203541226405904404) (lf 1206980094170578948)) (node (lf 128104447402121) (lf 9150593946049359642640) (lf 107759387934788) (lf 128104447402121)) (node (lf 102158438020455122562727954) (lf 1135030259721961556) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16712130803) (lf 990899676537126980) (lf 16712130803) (lf 16712130803))) (node (node (lf 14161207443) (lf 107212048072720) (lf 7231925407792333471780) (lf 14161207443)) (node (lf 16443187379) (lf 864783497901375516) (lf 16443187379) (lf 16443187379)) (node (lf 9224371956933029675162) (lf 860277698176778252) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304224719069) (lf 120953527591004) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 6107144219) (lf 1116999921649516590) (lf 882796793678037030) (lf 6107144219)) (node (lf 102816351084699) (lf 927847087629516864) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925315) (lf 860288694903832612) (lf 1925315) (lf 1925315)) (node (lf 3326217) (lf 8117396129536604045320) (lf 3326217) (lf 3326217)))) (node (node (node (lf 7305658333200028598407) (lf 3260741) (lf 891789697402585100) (lf 7305658333200028598407)) (node (lf 12953329821) (lf 7084252365015470014480) (lf 8117513249515194957880) (lf 12953329821)) (node (lf 12175328519691862294538) (lf 1135039059975962682) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040714415) (lf 1044957721042681906) (lf 16040714415) (lf 16040714415))) (node (node (lf 3154239499) (lf 3342701) (lf 7748461254658811691028) (lf 3154239499)) (node (lf 11745452171) (lf 963862689435271192) (lf 990900775847329862) (lf 11745452171)) (node (lf 64327672045637) (lf 1135039062526099552) (lf 64327672045637) (lf 64327672045637)) (node (lf 13872496543863466164280) (lf 945864779774967878) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10268876947) (lf 963859940656201752) (lf 90167201726500) (lf 10268876947)) (node (lf 31339772698647) (lf 1080966175619760156) (lf 31339772698647) (lf 31339772698647)) (node (lf 12839492372788973043740) (lf 1004418175020449804) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2105591) (lf 7305541231908302716936) (lf 2105591) (lf 2105591))) (node (node (lf 51131384569883) (lf 981891933633462330) (lf 7453367404769078444074) (lf 51131384569883)) (node (lf 516151) (lf 981902377785966678) (lf 516151) (lf 516151)) (node (lf 6912794663) (lf 945860936114782244) (lf 6912794663) (lf 6912794663)) (node (lf 3424537) (lf 7748515291257270468616) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1335431) (lf 3227943) (lf 1044909887589253128) (lf 1335431)) (node (lf 720662262378037388) (lf 131955221356622) (lf 1098976173398392882) (lf 720662262378037388)) (node (lf 1614019) (lf 864786791604420654) (lf 1614019) (lf 1614019)) (node (lf 15638257833) (lf 122606687060006) (lf 15638257833) (lf 15638257833))) (node (node (lf 6198790635083801870468) (lf 3342673) (lf 1098955282677858316) (lf 6198790635083801870468)) (node (lf 1384613) (lf 7084369458605781860368) (lf 1098989367538040892) (lf 1384613)) (node (lf 61028197556295) (lf 9298276011418640646208) (lf 61028197556295) (lf 61028197556295)) (node (lf 16846315731) (lf 122608700391484) (lf 16846315731) (lf 16846315731))) (node (node (lf 18143082815497) (lf 3391869) (lf 882786898073387028) (lf 18143082815497)) (node (lf 91277957943849737030778894) (lf 8265006119719660945432) (lf 115455969345616) (lf 91277957943849737030778894)) (node (lf 1843415) (lf 122604673794056) (lf 1843415) (lf 1843415)) (node (lf 8255266907) (lf 111063493083210) (lf 8255266907) (lf 8255266907))) (node (node (lf 7896026202252887867526) (lf 107214062026798) (lf 9002920925262728740900) (lf 7896026202252887867526)) (node (lf 1405189058732695606) (lf 9298167905236374257692) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 1827023) (lf 1004403881905946644) (lf 1827023) (lf 1827023)) (node (lf 8657838145) (lf 9002677715489687502856) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 4630683653) (lf 3277107) (lf 7231862344203410636812) (lf 4630683653)) (node (lf 1319067) (lf 1008923977362178134) (lf 1098976173398556722) (lf 1319067)) (node (lf 12027736550504854511682) (lf 8265006136212335362102) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 8255266891) (lf 105014769451050) (lf 8255266891) (lf 8255266891))) (node (node (lf 13624270987) (lf 3539291) (lf 7748380189865518874644) (lf 13624270987)) (node (lf 127005875364007) (lf 1080977169930895376) (lf 8117459212916736180292) (lf 127005875364007)) (node (lf 184724396580880) (lf 9150593980134220103758) (lf 184724396580880) (lf 184724396580880)) (node (lf 16712114405) (lf 134155384815676) (lf 16712114405) (lf 16712114405))) (node (node (lf 1543675923) (lf 117660831105059) (lf 9002956945263654748180) (lf 1543675923)) (node (lf 92487031319406406267060242) (lf 1080981568514342936) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 104575551798932480008470554) (lf 1004423672310235144) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 68727732019261) (lf 134155384815696) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 10805780629) (lf 138551552704636) (lf 801732000385220646) (lf 10805780629)) (node (lf 106115288604825) (lf 927841590071377974) (lf 106115288604825) (lf 106115288604825)) (node (lf 876611) (lf 1004423673115541524) (lf 876611) (lf 876611)) (node (lf 3252619) (lf 801715504489578504) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4764803079) (lf 3277117) (lf 828739302619283468) (lf 4764803079)) (node (lf 2214830105) (lf 138554572824700) (lf 1098979471933276216) (lf 2214830105)) (node (lf 1908933) (lf 864793388674187322) (lf 1908933) (lf 1908933)) (node (lf 7449927759) (lf 1098983323848310826) (lf 7449927759) (lf 7449927759))) (node (node (lf 10537246859) (lf 3178857) (lf 7453286327881157722132) (lf 10537246859)) (node (lf 128105521160329) (lf 9298275985030361579536) (lf 945863681135755332) (lf 128105521160329)) (node (lf 133605361344659) (lf 1080983771698380886) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577880247) (lf 1044957722250641476) (lf 16577880247) (lf 16577880247))) (node (node (lf 7748434236364146507923) (lf 1008913528579162128) (lf 828752495416639524) (lf 7748434236364146507923)) (node (lf 12416491669) (lf 1008898685977493532) (lf 12416491669) (lf 12416491669)) (node (lf 53332555817045) (lf 1004393985764278284) (lf 53332555817045) (lf 53332555817045)) (node (lf 140754468946140) (lf 127550597431391) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 10537361547) (lf 927848737836482614) (lf 9002956955159259398182) (lf 10537361547)) (node (lf 1126004372998013082) (lf 131954281611328) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 8929278100447367282850) (lf 882810541331480612) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3244301) (lf 882780298319200264) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9739988966106397196292) (lf 3211591) (lf 9002902897670079692812) (lf 9739988966106397196292)) (node (lf 12953329809) (lf 8264843985735028801552) (lf 1098979471933669432) (lf 12953329809)) (node (lf 15772377291) (lf 1080977173152120896) (lf 15772377291) (lf 15772377291)) (node (lf 16175186152) (lf 105015708975160) (lf 16175186152) (lf 16175186152))) (node (node (lf 9731956875) (lf 3178869) (lf 9002839851673342902292) (lf 9731956875)) (node (lf 15771984011) (lf 1116985076766146584) (lf 9002956972751445442630) (lf 15771984011)) (node (lf 12544308438262509879364) (lf 115461539487826) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16712130793) (lf 1044943978019749958) (lf 16712130793) (lf 16712130793))) (node (node (lf 10537312389) (lf 131954482806808) (lf 882795692287361060) (lf 10537312389)) (node (lf 101717107957927) (lf 8265006121918684200988) (lf 101717107957927) (lf 101717107957927)) (node (lf 16980353243) (lf 1044912086343999500) (lf 16980353243) (lf 16980353243)) (node (lf 2056439) (lf 8559919828922833928200) (lf 2056439) (lf 2056439))) (node (node (lf 33537050976269) (lf 1135014320964337722) (lf 9002893906963499352106) (lf 33537050976269)) (node (lf 1564855) (lf 1135024765116842070) (lf 1564855) (lf 1564855)) (node (lf 15638257831) (lf 990882084351082532) (lf 15638257831) (lf 15638257831)) (node (lf 3440925) (lf 891787498379329544) (lf 3440925) (lf 3440925)))))))
set_option maxRecDepth 524288 in
private def p38303 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42f4a32549f8fde241aa4ec06f29320b1aa4dc0750c0e114aa4cc10b020e00aaa4bc5d100420b1aa4ac3ff0db6064c1c654938b221e7c2d451d38f3e15b40b3947727da524285fd4810cf5139621284e4a17b42f485f84fd23a542f627a84f12179524613183e3291f0754104548d89ea4b6aa45c79b0b2a521c26188b7117224ac49088c9115e16a41168510a9131e6c2b6947704ca234c104880390de200aa43c1db0e42130c2a054858e520f6aa41d43b2302429427791828b5b16442d654818cd2199c2ef547f87fe064c1c4547d84ca15b4a3dc5910f3616a43799479919a24464898910a8ef1644132856d0b5151d6a3a8af3072e2bc2a3ac39b07322ef2a39c96907362692649cc9319093e6e7f58f7f03fe3e6a649cc8f0986324aa37d46f28e6080c1028f6aa8e73e640ff8f7ca8e317fc318546f9f1a3dcc1008fe8a8db04ec438532fa28a4b9c279932ea8d7105c01f8171282610ba272c6a309c9515ea2b8afea8d3077c06e821ea8cf1e8c3ad5465a186477c27991d8a8c737247a884f31dd5444688892ab09e64a3a272c15d09c951860eb84c30a7d517e211864d0bbd51762e8802105910f761fe83dca8b708fc12481cca8b3011c035809e9057218c415545797c20e545e45455848e09540e6545382a6139aa28c0190042027aa27c0450302513600e809ea89716742cc8532a89301ac16454478b36167427054458c0a180c3c8544385ea0f6a19dc28d0675510613981cca87f10940a984e4a87b1ca41ee543ba87642b427590aea87713e427991aaa7bf1e8c9ef440f8f4e103aa1cc42509c950de2f9805f0c26020ca1ac8e70fab231c3ea5433a5864b3c24d92d8a8630a442ff82c4a85f0fec13d840ea85b09d42c5942887bf0ff41ef542b87fa1ca41ef542983c20892a13c27501c604da196c401065950961fd82770815508e31d864125995086194941f8cea19c42ef442b882e10aaa0ec28b014e0bcaa0dd3650fb55066092812b1ee14d6620d864126b2505a218c03b0861505e14580b105e5505631d84170516029c01d82f3104a10c243cc8c710f11fbe46387eea82721ec3f8c8630fe11cd62e685cf0e694d2e303934aa8230fec3d98283081d503e3d985b4a81b1e9c3af540b8f660a0c2085409820604daa03c7a7082150163cc8408a80709fc208442d882e10b2a00c03326914ffe05393c6a7fb04ec3f353fb8842167c2ce8452907302c4178413b923220e209ac13b048604d29fcc15d09d10de61fb8378a7ef00d4216807f27eb1f3c43953f3806a00bc83453f1806a10b2038c42100e2043c22953e78842167c9f38e28869b00ac0c8834d071920b6495882ca7df091412b8132a7db232c3fec9210ff94fae39287230bbd0b1e14882c6a6970a449a5441387f6104a9f4c1d70a8512c62cf810f09614f9e03a8452a7cb21ac467c8d1119d4f8e024937300554f8639081db07a54f7e33387908453166c1fe87330f21089e113823f04514efe2e093bf0cad4f7627e93db828605ca9ecc5f700ca11129ebd34927ab02049e9c8130f9f246c3e753d18cda1a029e7c1a101054f364788814a79716f435b53c98e8e195a9e3c02f0246034a9e2c7b910e14f0e32a93c18b824efe476891911a94ef63a384fb0d6d0a661438298a74f0a1c9d353bb8c7219529dcc63b0ca94ede3a48658a76b10b49d9c657276321d4478c90b11e14ebe3a486b6a75307c40c04825a75220923e1c7c3120a1ada9d6c6e5033a0e329d5c12101a5221e44393a9923221c29d3c03905394e96443891910210a6e01d828b05354e8e01f84fd08614e8627a814502e54e7e132823d0b52201449588c8a73b1074344814509ad4e6e0b99399902e1fb647d87eca72f150c9cac23d117224844035393910e24643ed46fd8dfa1c0c3c85391840203629c7c1870d964e360d886f927171fe44688914a71319ac3405387848609041968787071d4e16336832ca7070fdc0c286cd06f61be49c0c845125624329bfc7270aad1bfe37f870d0f211a162ff82d5070201cc164467f8cfe1de4342537d8c72195a9bdd11106c243b29bcc73107b51efe2ef86790d2a1e423ddc749066620cc41a87bb0f7e23bc47193778ca64dd62db8610a6e3001c0029370a6e7053c0a6825aa6cf20e448c88fe903b4d9c40e44b18cee12c2195c40106551d8e2cf867709691d863b087750ec54d6e004800326b54dc6345833aa6df064c1d281cc9047167c25847cb8f96208a9b6c8211107231c441488f911e209243ec919110d1ee63dc887ca6d7001c00085f5055d4da643e93679232237a8a9c63b0c72454a9b2c91910494d8e43f8888a6c3001c001863b05e14d7e3a48656914b1f0c452535d801200042f9844291c31eec470483f8f8620fa43fc7bb10fd4d6e31c8474a6b311d49abc7c710514d5632b9353910e223e48c88ec864f100419347c78f8e223a9a8c9191039209e41e890b104d4d3e2f185e920dd066e0cb819b005506460cc81950055063e0c8818f005510461fd8410a69b1c9c0f18556a69701d416440918b3611e42584087810e02440155349850e0a6a9a3c77d0eea07841ee5345941a4d0e4ea832f12c14d06037807304b54cfe1668312a67b4cf499f802f0066409299fd33d1f0a00e47b5533d806200dc01e8f6ca677176c2ec808f012e00aa99cc2710811) (ReplayFast.packedGroup 6 0x552e0c2837aaa931de4196554790d6551646785acaa8700ec06b554181de0c3aa9fc64b060954f639883deaa771c9c2bd875eaa731edc4089348a8570bd4a7e824b285554de0ea83e3041519861f38660aa6b15bc3cb85aaaa670bd43ba877907be092ca7e55318b0a1d7aa97d4fd0f020f7aa96c1d52a571c6c1ea55298f5e16d2a93c7af28e5549647c8866aa47236445885128b131e942c455218b0e09e4489551f81e208d4a67551d83c6536aa8dc5ad297206c2a8cc8e111dd545e03c82ab05c954563d28585298d53562c287a529a9544e02095118852543e9a4950d903621eaa85c2510399530e20494c3036154260c8838e894703f425155078e66156aa82c27b077e104a06dc0db0055540e36a818d0a25198638d81d507ea15bc3cb82650b22232446588530ffa23e41ea83d30412082c3a98751014e18ec34581430caa23b49b2813b101e0bc419d86d30cc2235aa80c193071953fe08194fd85ea0caaa7dc7fd100d53e6316867ea9ef120c24854f58ea653ce4018926a9e3076c2a154ef85da0c32a76c103284d53ae0c9838ea9d301ac16354e78cb61a02a72c5ff058d162613c85890b69538e2c285b4a9c3078c2ac54df849604caa6ec1d70ad21c642a154db88f21562a6cd3a729af4f3432b54d5850616d2a69c479096151ce13c9472a9a3059c10454cf87aa0bb419554cd820a04daa65d3ed041553269f285aaa98f0a042da54c58ffa1fd2a61c7f910d553060eb94bf8e32130c2a054ab8cda0caaa4ec6770655522e4528876a90f1c642a0547591f2232aa39c5870b695186216945790f2202a415c82b1019510e46b88c8a84309dc209540f80ce01a412d54058f8a202a9fbc23d11b54fc633584b2a7d3006c04f53e78cd619ea9efc71911a14f763cb93d78ade526a9dac85b11a50d361ff834ca73f16449cf5391882e4ed29c3c6cb29154e0e2009420a6b3105c9fb533980664f5a4dec291293924ce2c994608b531e6c2d44931806e4e42497c399270524b61fe94aa9257164ca43442f806a10ba494c72527bd24860589358923f51cc4de491b8802510a48cd47528ad244e2cc940e92170fcca0249058b3a4f9a47ec41727e120e6320883891f71ec434048d18b264fa2463c245270d0a7601e829c917b00fc9ee42ef85160bba179c28b05e50bc614582f08b5716442d5443f883210fa222c41908890dee1fb837a85630a2415842af85120aba23ac41b08e90df61fb837c863f0fe418f433f851a0cfa19ec28d06790ce6146833890df0fcc99c440987e61022214c4170851135620e84d48883106422044438832110a268c41d09a1134e20e84d28a7f164c29f45438b26150a250c59709412016437880490db21bc436485b90de216a425c86f109520c64378830847b234411e480191a22002431c8d111791fe646887f88023218c008486190c6218241bc863106d206e431881a8fcb218c3f247d790c61f5a421c86310851f1646387c4913b231c44e47e3918e1f8a059c8fd016520be47e882e9157244c45548b1922622c247cc921123d22e649088b89153248445448559242215246bc92b11ad1f2649587c8916f24ac45b48ad925622b2449c92b1125214e4958852908b24ac42248eb91f62412462c8fb1189217e47d885e90a323ec42848c39216230a44dc90b1135222e485888a906b242c41a47df92161f7a332c91b0cc9226648d8898909f246c4274833923620ca407c919101d1ede48c87b691432464450477392661dca46ec92d0ee5236e498877291b324bc3b948d792521dca332c8f90cc9190e47586428b8323642e048d591ae1702407c8d50b81203646e85c09017236c2e0423d901a08f2404c80b04792016407823c8fb3202411e47c9900a08f2059c7d9016500463e480108f8b1f1400847c18f8200423dec7bd00211ede3db801087a30fd41e843d387ea0f4a1eac3f507a915062c985408a1f165428745118b2a1442289c5950a25128e2cb84a288e7106c2394477883611da238c41b08e1135e20e84d6a93716442d445a58b2216922d3c5910b4d524e1389492a90b0ff4a42537f8b364dfaa2cc2cf28b1103e1fd840ea8930a44a24545f8526517aa1ec3fd287950b6072942ca8a71094a295495876a50baa0bc641282d502613f9408a7f31a8c9fc53a3882e4e8a9f0c3f527c14f6620c93d8a70b10049c2537987fa4de29a6c58326990ca62008328896b167c25a45538b36154a241c423090512be2cf84ae895b167c25644b38b3e12ca1c5c3ff07150e3e1ff838e87230ffc1c844e1884a13821f0c3fd07c10f6e1fe83da87b30ff41ec42c985220b22162c29105890b2e14882ca89d3109427444e3884a138a161c291058514762ce851c87130ffc1c4438d87fe0e321a8c29506a10c16149830488a7108422944e7884a139a206c3fb0819102e1fd840a812319ac048455b8b36156a2abc59b0aad15562cd85548ab3166c2ac45b58b3216d2a2ec42129350ec61d89494a88f1094a2345dd8bba5172a03c277280d4eb61ff93ac8d0b0a4434254bd80de0b1aa5dc1af297323343fbc9130fed52de193810b0206027a403c807047952d60b994b3a82610aaa58c14528d552be42488b391a222ca423c913108d52b6336867ca9570bd41ec54a983c2087aa53c6b5294b10aca51c879120d52860a1946aa8cb)) (q (ReplayFast.packedGroup 6 0x3b361ff8d5d080250c416b82d12d4a117c76696311a413b36b52803308be35741ff84010bfe0b2c02b934910321f5443c808111fa3b32b52cd5d07fe10042ff82cb00ae50c416b82d12d4a117c6ef56a5ad4a342ab53c74727215a96b4f842d10f61f5c040812b1be15a8e3a696549d9b04ac7665631ad3e58c2b50cdcf2cca37aab4fc041006a342ab4ec5d506093d3e0a283fd07fe384c1a886991e9d5a6e05380a91c8659947625699806a10ac9fa8080ad2f0684a3556959106202a415c6411056505ab49c03510f621cc3eb88e101060e643094825904a10b2b3bc02f2ced5a461679618ad1f211c3ec568d82961edab45c3fd07fe05441a85689830e570cb43d38b035d5a16b2b8de52d0717cc3085681843a0602b3fc54509c1528627e94a0acfb0104b3dd673269159e602f8082abfb00f40d595fcacef048404056758d2e50fab39c81311c2588ab2ec3fd07fe100416182c5003a5972b38c05f0356020ab37c0b9060959b605380d2acd7595c1ff84010bda17cc165806b1a4d59a62e682caaccf206443c88fcaccb0ff420096638c9a0314182554daa9a1842b30c63b101d597e3208474aa8b5514424565d8b9e0d42aa7d54f2691596e2cb80fd0479299e533839714d15966348880eacaf0ffc20093998c0e01d41654e31807a06ac9cc4d5d9aba38c2b2ad349279a4df2b29c81b2691594640a88f10ca9593e0209630ac7b02a4b1e564d8be610fab25c0b10c8211dab24c0a9278d591e05480d6ac8b20649a4564390f210aab20c8490ff206bab1ec8190fc6035ab1dc8172c7323ac35954ef838a0f1271ac6970d85384e1fe83ff1b97057435183509abb35746e58299102a23c470986549c4b0324a774e138c7638947094e1d91e2194a70ccc9b0732310270ac1ab286d35763c283fd0efa0a7c6ae83071c2638c470e96391c320d841a98e350eb638543a483c917a958e66ae8e1d053e0c1c70983fd07f61014b1c835b1c2a0f245e656399c3a101471887850efa0fecb1c8e349abb0a7cb1d963d1aba3872b1fc68b0286364c19d884102761fbc47f817107361ad26c9c397072a05c4a4f86b49abb38646c98d5d048a09341fd81ff080a087c5ab563dac76364c6ae8245049a0d8470e821f03fe0a7c71a8e1d0f0a1df4718875b0e922d92b1dce1d06be38642028e1d06ca38d414f87850efa0fec71896398eb61d245f15637814e035a712c3fd080218cc31c8305018a3892b1ac3c9283b18eca0e563387920cf2b18d349103258be43c842ca95f52bcaf2562d840205cab15c2992c53205440988f111c219542db860eac4f17cc02f8444ac4b00f49ccc17127324d22b11c5f30c25588628a943eac3f1a440a584d4ac3b1a2c35a561b8d2e514ab0cc3ff0802585e03582c2ac2b0fd438d88d6ac27090c12595acac232114432560f85260a44194560d89ba1472350c7b12a091a76350869c8ea71c6c3a9560b8696057c34b836cab2f00aca4c9596ac1300f49a4560786560cb417c82b70bbd555e07e9556ac0b1ddc3c3867c817f02fc05a8490ac07039413a8224ac0309ec20555ff806657f604195fba7a64d22afcc05d006a020cafbd3f5085557d621b95f38c16119aaf8c1ed0e66155aa3ac79728e9040607f8101005557be13e94e38f4a538aaf6c1d52bd71c6c1e955e98b0a57a2489c283122557a63d2875eabcf1b8c1c855e58daa06341bd55d987825762af1c56f041557860c386cb0a21577e40d880cabbb0cdc353836eabb715bc5fa55d98f5a104aa7ac3e729e9575eae695d59096234aae9c19100560d0c1c655d1868e0f72a04c0e728114f8e05c829327c5573e2b4856719ad532ea65949aab7f0e64adf55cd87320614366837aab9709942b686af28f508b636595c3122a233c45985ad045a1442ae4c19d0a39571e2b08aecab8b09ac0d855c38d961bd2adfc1852b7d57060ad815704b556fe3cd951b84d6546aadec3b5039955ce086866b2ae556ee0f1847f0ab156e63ba8680998733d456d84b7198556de33b810f096556d6ac3842cab671c84a7855b182160af419655af80ba0ac2ad3c6772b4d5676ace8208a85303bca1455ad81de087aa3ad49b28ea1d42ad5d499065956a621284230aa9569e087832cab4b12040f58558ab4311e4ad04895900a2252ad1c1e704b556863ba87790ab2567e1258822ab230ea420987770ef25642acec80110b153d60ea871b29ea082aacdc7f70fb15666a7d8208a9e753cc3a8559785ee0caaacac1d70a81564e1258558ab1f0acc19483270f0e563aac8c2b3065a563e128838e90531fbc414558d85ea5276087949cab17034c3f2887aab1321ec21655878c2656164708872ab0701e4155860b05d1560639882fd07bd55561fe9554aaff111c256557da81e027aabdd4752935536e39394daaaf3112c25741b384ca059c0d99476aaef078c2be8224aaeb07b41ee5573889612caab8c167040d55be45c88caaadb2004435556baa1a10aaab4c7af27a1559e3d193d0aacb182c03c8466aac754cc17a8411047e090ca9755618f0253f241fc7b128051f0641f87c0aa570754a9541df83ba077c015552b87ce54aaaafc185036106cea5c81b2aabb1ddc3bf875eaab71f9447b55598dba1e42aabc6630941555639683dd0d3b1a743c8555384ee55463d88410aa9f184caa6c8e11025) (q (ReplayFast.packedGroup 6 0xc5c5b34af18792375c1fe840102ce213c58183b91751213e18b89209077050c6ed892107fa100441d8dcf07920c5c60c483ba6c6381c3198d9c873f529435b4061851202ac030801084a7355c1298b6b1ba624841ba839307fa0ffc1fd8ddb06ce0da41cf8df7084a054c34b84e710762bc46e7483b80920e4c49082ab0f0a09341ff83fb0526599405c8559005608742028181177a022c170439f92420dd4348814b067620ec4278405073d2dae3748b6d1ba624841ba839306d2381c61e8df70d22052c275833b1bfa20f410e88f11b2e376c5b583c91bcb373c9b18c338b8a17543614b6b87fa0ffc1fd8c3318720fa45b54d978e6e35446e78d878c76195a6a8d363189f18cc32b4c3d9c0e1e143be824d02a61a5c2738c3d1bfa1564b328dcf0ebe0ff41ff8ddb0e9a0f2461c4c3d8d2e054c27383fd0f1e1df41ff8ddb0afe1b0c2e285e126c619ec6e783c9186d30d69b18dce96db0e4c1b34af18792101461942539ba624841ba83fd07fe0fec1298af1187a30d41cd8c4d16da1af46ed83e5189d2db61c9836895e33634490837507fa0ffc1fd8c3d161230d40bd8ddb07c62db2129cdd31aae039c6ab803f028624841ba8253008651ac5788d508f971f2c43d4d5183420e4c49082ab013e342e23282e295e3015c0368de50bee0ac4b21882084a724840b083930556094c12283ff1a16073417081ab15e1307e70996191aa2377c6ab8df71b0e38341ae83571b1a375c6ed8f4f09e6365c6e7892108020fec18b8405183d367601f83fd07f610ac43d88750fe223c40b9865707d2364a6cbc03f07fa0fec9b18e070c661014215887b10ea1fc447881730cae364e1f38c5e9b0f58646a88ddf1aae361cb458d8d1c2637dc7278e072ca6376a6c3ce070baa4d8c6e7863b1c2637dc27886891bb6360e3a486b7120623c49af4d73acae23d432b4d519b060d6470983531b0e35447408d9d1d16396473f4d519b0e360c1ad83591c2635446b38e9b060e5aac7214d519ae635446d183072d56365a6b9c77d0f0a1d6c6b98d931cb2358a6c9c3fb060e364c71f8749080a397e14f8be29b27051434484fd007e248420083fb062e397c6c996a09cbf0ffc200829f174d3966b298e4facae241a6b9cd731d520c1cb558e4e9b0f0d4c1ad8d871d7a3a5c18396ab1cbd360e6c183531d263ae41838e592d571014490840107f60c5cb5056a5a6a20abab50c29f17555a7e0d5946aac33593cb0c569188565a169d886549e9f04f47a7566b87320e6c61e565790f24e8ab0ccd672c32390c9b18ee10c663452b29c4f50d124ebab0cc29705da0c2aa8cc4f12a214d8e1fe84012cdd3bfe37786b49ddb13cc2154e47880a2f7a6aec63b279135066a088e89a4f017c6934d2d8a4a1b0a690c6552ca623da490cd2d12423574b2b8eff2692348440a88f10caa18ec31c8e472cca3bb278fd54d26913c1647086109dff3574b2b8f051a4334b44908d211d9b4d24725c8131be32384b414d47810250d430848b5900a22d4af04d4190360a62696c9210532204c4708d2112423574019966b0c21349e24d84429a4324847668f5d1a263456b2882989a2718ec31c8e552cca3c62490cecd1aba34844908d131c0635f4b48802f1a81344e6a38d5d1a265a4468a863b0c725a8268acd5d1a265a446a396571e563792689c9211a42344c685802f1aad344e490829f1a2924866a38d211d9a357478f8df1124200d46a0966b060e344c31d8ea492433c7c7668d5d2cae349c490848708cd349e12b824502723bfa490cdf11e3e3b346ae96570f1e095c3be82451a5a392c4908d269a5b3b343c782570efa091469689218cf6248409c8d33853e34ca725cd471be2348479b8921853e24841838e4a9e6f126c9ad936326b937c678f8d211d9a3574b2b83fd0f1e095c3be83fb1bca5a7c6ef8487096637c433d8deb093603bc6ed8c6718fe0f8c5c44f1f9a8e34840018ecd1aba595c1ff840100d65a441658e031bca17b478f8ddf090e37c46f586390936184423a888b11c53c7e6ae96911a8e3b3470183ff080201ac16585ed0b9e595c6f28d2100120004003803f1b1a184446f88e711c21ee443c84450852141ca1f8df7098a13ac46a8dfd0c7212246f54d479a42381c6ae96911e3e360c0178d469e3f000c7668d5d2cae54642438f371e3e3d74782849b26ba220444584750c820c1c72c55199aba5a44b524d219a42546414f8e06aa33348414f8ecd2c325a146ae96571c0637946ef84872a313bfe7668edb1dfe121c78c4eff8f1e3574b2b825708d212d43be8ecd0cfa3bfc6a08f31093604ac55f56199a420a7cb0c565dad52034ab0cce07061a3b347018d5d2cae3794b3295199bd618e4795c5f31d4b1844a8c86549cdb1a0c09b8125157d3486b4283fd080235741ff82c50b9a0b0c00d83052c323b343c7877d1a42344c68a80e70cfa392c699c12b152d34864908d159aba10041ff83fd058a1734161801b060a0c3a490cd5d2cba586476696570f1e1df4073867d1cda349c6908d151a3a121c1e48d331a5a126c4904e6d9d4a2a5c0958e6c9d4b0ff47528e9b07922f42752c78507fa1df4245875f152e04ac79b8ea51e560f243a68c76ad531f743e78080ad0b3b346ae96a92d22380c216887311c25a44b4256a99aba109cb52cecd2cae119ab18c6972871) (ReplayFast.packedGroup 6 0x115479a867b1e06142c284849b00be5b0c44888890fae21fc03f8443022604a408d85bb1986004437b80af12221f62b61cf35163a3c7422a8f0309363d8431c84711c0e14dc6c0848b1ea95b062308d4508aa3c0cb5e96aead7f38743e856bd80665a86afd96788f871f0c43b568186ea39daa58c12309362aea5a2cb451e69504eb2b8dc2963b16742cd8b1d1e8e167ca0984830046138aa09cb1d1e8e1754a234b1d963a360424484871eaa3b7c27594132962370aa09cb1d1b02121c2448f551dbe13ac3bd87e70f061d7c7b0817b19ae1d3475a4cd78b32166c5c98cd30ac6335a58ec7e72826370c0bd8f612d023d5458e8caf0b363ad43a682051726130c5cd4b1d963a5a063f394131b865a04b5087830ef60d943ad5681ad023812b50c5990b365a82b40c0392d76395cb4096458fc65912b5dc59b0b3e5ae6062864d09055a0601c94131b8659b4b408d4502463cd2b40c1c30fcd504eb4094131dbe05840648259048e093c2308d45090a3d541108f35026613bcb5bc12314f1504e01b8145083a13cca098430ad0307fc75a4b438e6e16323f3ccaf0fce3d1c3c6877b0b3619ec59a8b3989862d0a573c49b1e6929ae091849b14d51f9e57396571b861f9c6c0848b2d6e5acc76f47e78b36511c2ea859f0b3a138c01184831e3a106c2e7801d27f63c0cb2b8dc30d2e3d942728e77051a04f42cc8ae716721cdc2c681f1006e02a40b587e70fda1edc43b805f27465a046a256b78f1a1dec33d8b34ad6b595c7a34b3995ce1e343bd859f1672370c79a867b166a5acc76f84851e3a2cac5a2c49b08aa3c0a07dc459026503e607c80fb0f6d2ce6657859b2cae3d1cb5a8b4509862ce2b5ad44b0d7a1e0c3bd875aa93f1c4c2994b1389e20e7a573d49f1eaa16642cd8b1d15ce2c4c123824f06c6088aa4fd49f1b863d947aa8b1d2cae3ad47a3874b09da2ce2a4fcf550b32166c58e8ae7048e093c0b08222969716742cd96189667527c35b4b1d8f061dec3af4b138f061dec58987591eaa16645998f550b32166cb5b4b139eaa16642cd8b13163a2b9e5738b4b168215bc5a24b4b8ac615a45a54b1d8b32167458e4b139eaa1e0c3bd85990b3a091c1278eb50826088c1ae83dd16262c7635e85329627166cb5a8b1d16260f945a256b796822d142b58b30ad6b1664599d6b51696159459956b58ac2157c59c568188c23b7a657ccaf2d015abe1b28e04ad5b00ecb174caf8f1a1dec33d8caead4305ec2c64caf9e6a16642ce8caf2d423392657c59d0b3e5abc65796ad096e2b32a09d41302d95ace27e84f31eca5ac6b218f46ad5b096412396acad5f16642ce8ce4ad5b026409956a19e6a5a847aa848b09123b7c78e859d0b3e32bc25b849b159a3c0c04c945d1a8a38bcb55c05d26b15a86b50859d0abe332ab50c59d0b36337ab45c78d0ef61a0ab40c78d0ef61a0c59fc59d167d59960a984e8acb723ac47256578b3a166cb1956438d2e511ab19c15309c5586621293f8ab9335bca2e8d5eab8f2e4c5c5c5611715561639981ed07bd2c3e1f483e7161d537e31c96908d1f1a3c38d833c878709ec1e18412a9af0a4414782e2a83b16442b586af0b5251e437a4ae795ce571c57443ad875a0e3a9fec1430d1605c49fe833ca73710a49b1d5850c213d3eae094389db708fca6f4ebd80ca0aba75cc33d104e5072757c6392ca13aa60b987ed0fc13a8e0ff93a09d2f07fc9cd93489d27068429947c18f820cf2745c12301b139fe05480d29cb307240dd825a9c27078c2ad4e078152381a706c5f300be110a703c63908e9349e2f98d269bfb594c0ff89070fde4e826fbc37f059137ae394875a9bcb17d4ad748a7914e1fc40b84ddb8efe1ddc6ebc6c10eb5374e37295c89b9f02a431c935508e9368e17d81e907b1207e1578333106a207a6cec54528a5365e020842a9b1b0cf445e83e70d6d360e3ce8d638812209437a4d5782762042427c84f1c853546a6b93489833052c60c4c3d80824d2260cc69109ad1c261298c1f0e123a6c6b180412692206443c842b1d7201046d19349102a23c427984fd1d523af434b8c3d1c7e4d8c31985c518320d9a61ecda300824d24408936512420a2461e8ea318e70c5c41c4c5facb6236a61ec4f909123aba384c2530e12593c6b3470984a6307cb278da9007a399c490836706de30f477093491022204c9b288e118be390c9b185c50baa1b0c37487091db6183e2fa860e98bf24841e4863b062e0bba61ecda90e6e3b8401e9349102a23c46c38d511c8530d6006833c9833195c39b870b0d852dee020842c904b21b448b4253983e377c6ab825310492bc66398c750ac62dea41dc61311ce21e421448259bb6375c6e988251b1a0d8c706868b15e220ec6e793631c0e18cc6c14b6d91d623ca41dcdd706c63834578868b1bb60f2441d8005073e0ff41fd874b1bfa08745b983e918bd20ee1e4868b067a04ec47f883a95e3012427884f71bee37f40a981c52d0120ee35b87491c0d20966ed8dd71ba60914126816106de20ec412822290871a44b1948258e162bc439b8de5007e0f242448deb104a505a406c33d10862032578caf11c0d2dae09d885c95e32bc4319863b18692bc601f9390907700fc6ed8dd7107613cc6fb86970e162bc46e793631c0e18cc2e286c316cf1cdc9c84af192420ff420083c915e2)))) (q (q (ReplayFast.packedGroup 6 0x512c6db8d090342048cb554ab79b5e02a422e8d09005e2adc6d5842d10e221f45738476968b16742cf85f50be6365458ed45d1b5d2b9e31c8dc6956f36dc0648259048e166c2cf845508c236bc6848133296129f62ce859f0bea17cc713945d1de1225644a84a094f7133421d87b694570d641af8e64944f16742cf85f50be622ee710945d1d851a362ce859f1c6e517478645a38b3a166cb3245398b3a167c2fa85f3093b38b4a2e8efc887b00ec06b81638fca562207dc0c9092502be470860c815b0d746ea406392222362030c06100c63b7cb218f4704b2091c2cf846108aa351479a8f03015a3d5424584851b0204cc78e8123093610f455b40ad80c63b7c03084551e063cd475a96431e8e1e0c3bd855d015a121c7b0875f1e3a1d3424d8162815b15740318edf1e6a01842308d451d6a590c7a382590b3a091c127859b1b0208940998123040a29ec53e84c314f1018e031964f1c09018e03080632d662d12031c06100c600fc02096af1b85018e03096431e8e018c0a2814b1b860d7473b4063885621c45158e2f1e0601842cc859d01f60684299870b1142590c7a3841d0b36167c0318ca3144e331c26b80f908761a343db8539093a02b405788ba893b0184b218f470b361674663850901f6061c2cf8ca304d634042c788051e6a12742d187728a7303ec2cd859d198e061c1358d010ef6091c2c78f550a72201446994930826320a29cc0a5015e36042448f1c80c710ac4388a2b1c5e3c0c03096431e8e32a429c80fb145616642ce81a10a662b9c07d826b11421ee403096431e8e1074680858f1e3a5aec72b828b01f22c7426a85b9088a33343468063272d3336030859d0ac21af46664b1d883a132c58e4ca98f1a1dec2cf867b194d14e629c8ca91ea922ee45d8f1c9d2301942fb84429c5f01842cc859d01f60684299870b1d2209543c4859f28ba1174717838f1a8a3cd40d5805d2d32370c25b835d2d023112515c0610b32167407d81a10a661c2c74896431e8e10742cd859f199e33246528a2b099a132c58e8f0328ba11746a28bef03560b9c5a2c3651b852c762cd859f087610e43db880f014211b431984831e3905a63448b332741058e2cd859f197614dc2438f1c80c3018476f816909163d540b18f650f1a1e0c3bd8f610eb219ec3a38cda82d3018476f84611b02018476f81631eca1e0c12c877b048e35140b48f1d1e6a04cc24281231eaa3d843ac8747159105a60b48061168a3b7a55dc59d0b36138ca23801d0b9e4fea0b4c0611dbe058c6a28d8104b2091c2cf8f350266048c55b4163883e3d9407d859d0b362aec6e1816909ea13ec0b18f471eaa4fe473b848b08aa11847b0828d090a360479a8f031a8a3c7420c805f0152126c3de888b1c0d2aee7b28259048e595c7a384ed1eaa122c22a84611b023cd40998f031a8a048c21e849b090a3c7221ec59d0b36167c55c84c3157501867b2843d00c200fc0208dc31c0a2c741af8e90995314f40ed8f1d2d76122472b8f61282a360245dd6bb1cad1f9e0d081f48d1f09ac3cd949b28f21be2030c0fb034201840fac6e9289501867b280610d12529a030c1f51eca10ac43b88eb10e204ec43d80fb1a0216742c7859b1e8e10949fc8e7728261a2c3f88417117a050c35b86b504be075c347833d067615a42a083e7030a22ec45f884710b62014ae680612a5907d67b2842b10ee23ac43d87f110e204ec20b80fb1a0216742cd87e71e8e10949fc8e77051a1a2c6548f552cae370c45e81430d6a097c0fa833b2d6215bc35b56b18b3216742c7859b0b3e337465a818d2bc203e4657c8b10fb132a67b2887711d621ec3f88ca90e6e16742cd842527f239dc2cc96570b1a370c0f888bc99533d942ce859b084a4fe473b868b0d6d1f9e7b2842b10e222843448c1909ae39dc0a287e7163b03ec0d0877b0f120e4c446c71328951f9e6e183551d21142e03693fa81f703ec76f878d0ef616742cd8f350cf6142c44687e7163a3d1cb2b84e31b8604f4a354b1d81f63b7c65784cd099632a46a28b1d277b21c42144b1d9ec22c7478e8639083616742cf887d08ea126c781945d00da38bc9fd82890bda203a654cf6101f63b7c58e8f1d0c72106c2ce859f006a23f4438887d08ea126c781945d1c5e0a2402e87b68fcf142c58e8f1d0b3e11b4653450b9ec203ec76f8b1d1e3a18e43f38caf2d66370cb2b8f470986070c6a2803511fa21c443d887d0fae11dc0058082887b13f427896b51b8503ee285848b0f1a1dec33d843d1e8e32bc65484c30b3233543c6877b0cf63cd421e8f47195e32a42618b1d1e3a096412393bd093612dc78180fb158d4ef62cf8ca699532c7478e878d0ef6166c2cf84551e063cd433d849b196d22362cd878d0ef619ec668450b887a3d1c2858f651ec22c7478e87830ef6166c7aa875909da16ee29b874719a510f6b2b8dc3163a3c742ce859b09c6511c00e85cf27f63c0c21e8ae70a163d947b08b1d1e3a1e0c3bd859f1c0e36042458f550eb213ec3a38ca8887b166c2ce84e3003a511c2e793fb1e06142c7b296571b86107c9fc8e7702861a2c1468f61163a3c7431c841b195e22343e3888b11d6202c9de843d1eaa122c6c080a9006e1ef2285d6b10d4e2c7478e841b0fce32bc680878d0ef616642c7859f08c23514b608dc328aa051401883930e16) (q (ReplayFast.packedGroup 6 0x36fc2438db30a6e19ec6db8cb7093611546d740af80c228ac53e8d5d168a02bcb218dbb1b8e12246d98639083a0d6c6d38d9b051a1a440a5880d07920c1c6cc40af9aba37246ae8d6500c22d1453e8a2b0f1a1dec244848b1b6636ac6e3867b1b6e106c31c8b1d11aa38140574b1d8b3a167c1448a1d1b2a126c58e4e058b82202c47888790ca21abc2144d658b3a166c344868b1b7658646cd4d5d86ca29f4515821d19271e0c3bd85990b36399260cc5f3277d2bc612c8247027129f60038d5506be29f2549c1c3289529f66b0878d0ef6091c209867d2cae35dc2ce859b192610146b24a7b85165982515c7830ef61d7c53d8a2b06ca29f47b48f5b0e9a3afa53eca7d0e8e1d2c75d4a7d9eb21d247584a2b94f6001c3c687830ef6091c127867d152629f46bc830708223ac472983df193a31dc20283c914552a4e2cd8cf294fb166467b855f19b529ee6df8dc7000e35543c6878304b21dec123830701ce369c3af832b0cfa10443a686b1993a30c41978adc81f7052c348880c800f001c71780fb0d625aec6cc8485152636aa358c0fb000e5aec6cc8e2f1b7e1ac46e48edf1aba36ac47a84610fc636dc9ff8d088d6338bc07d80072d7636646df80c90f1a09643bd82472c8636ec3588dab08c219ec6db8d090266223609187bc8d6318ec01d93910e9a369a07dce2f111a001c07d96bb1ba21ac47008a7d1bc618ec6fa865511ea1f8c9ff8a7a94fb18ec053841700763b7c70896571bf613ac218887110f621d445087e511e20d7406b86571baa15a460c46b1ad76374431d84851bc600ec6c040fb80c2001c7178af101f6595cb5d86b114fa38145498e509c0b5aec34483651526398a53ed65714fa3b52358d6572d761ac47228a271daa0a2c31d841d27851ac6b5d8a930d621ba4a2581c51c7a1bbc73e4a93807610b431d80a700763812358ce7d2cae394420b84f1086221dc47586b10e92390207dcaf12d763a5407d8e531c8a105cb2b8e5109d610c443b88eb1d6a1a245494eb5ad7639f61b28e6295271d1c35840fb85162bc403096bb2cae3bfc75c8e7d1daa107454988ed01f539f60308af12cae3bfc75c8eb51e060d947a8869106b239f275cceb900c13c0e01d84170c760a2c2e0880f277e1f7c43896370ae210c277fc63b05163bfc20b8edf0a723d0c278868928ae10c277fc63b05163b545138eff1db13a5657880612d76595c1b28e951c8a3b545138ed91dd60a2c31d8eff883a1d1c34493be9d2b5aec77f8e630dde3a5277fc03b1cd93b7e20b84f71aba4ec42184eb586ca3d6a74ac35f1c7939b631d8d81ad0a10b2578c3652cae5aec06480610f1a1e0c3bd8599048e093c2cd84850eb219ec1ac83df044a360474a828b0c7639b47568f431ce61d241e48af09cdb10743448e6d26be1d2447993bf11d614e427686b69cdb39b47584d819cc63d4475f8e7d0d22052c6c04e959ca2394c736c74709da336a717c0072d7622347058dc7019238bc01d8e6c903f0c5c40f4e2f80c2001c6e3888d1c165aec0648e2f085a39b677284851eb239743c1877b0b32091c127859b06ca3da43ac835907be3aec1128e7b07921d2c5784e2f9b8e382cb2b8f4b10ee23ac71784851eb20d941af8f691d2a1a242768efe9c5f371c7058ee52cae3d2c1b28f690d1213c41af94a70dde3a52654c59d0b3e17d42f98ca89a03017499c4a938c76203c53ec6910d1239a41ae8eea911b001cb5d829701920c3207dcee527723912003c0fb000e00e49d388190fc6223479180a901a6049479d488d80c200e49d3881311c2223453e8610911b18e40548e2e899f10ac43d84cd90364e9a003c4cf099a00bc01d80071dca11846a54007acae00ec01780610f1a1dec33e8009111a001a53dc4611a1d223601780c904b2091c2308137111a34da004ced508c234ea003c03b0012000c003859d1d92289c31c865511da21f440784770996131c665488d824a1ef62ce859b1a01133626784cd0f7a1a9c7058f230152595c7a580c9111a29ec230849094f7032412c859d048e166c6a5813102422a4454984c3151d22364468d4b02423334b2e488d8ef61e2416c81c31119290624d8e908f7b133c2668e0b06ca3da2266c4cf01f601843c6877b0cfa39b4b2b8eb5099a37ec1b28f50899b032418986390152106c2cc859d0b36195447688f511e221f43f18e0708ee39fc06b812503e2163439b8a411462332c26584cd14f64efc3de85ed00ae4fec77a4a418b3a130c2638a41277e3ae62fa85f306ca1a3275acdef06ca3c92736c78d0ef619f407d84cf2cae39b478a80c904b21674123859b1e2204dc0928d009cdb1a9c31c8e6d1cef1f9447b86549cdb02a43bd87830b32166c06b81f11ccb1d6c2c64e058b32166c43d88750fca381272bc49b11da21f47034e2f8b32166c40c88150fc6381647880d70cae370e0f88b429b030f2475c4d458bea01741574d01958e2b442618acc999b16742cf805f00ba32a6784945d1c65320e2fa85f315cf3734a2e8de8956f0714a2544cf9b66133c6db849b1b6e03243c682590ef6091c2cf8e6c899f36cc0308daf156e2b9c6d58dc70b3e1674a2e8d9508b2342402e802f157636ec14480a908362d1431c84cf11be1842267c7b7099e203a573cdaf00c200ec216887311c22d142cf859d28ba365430986e908ba) (ReplayFast.packedGroup 6 0x142c6d9803119f6163c20e8e2f0dd21baca2581a108aa22ec217887110f622843f887d709aa135c0b681d7010938be2858db30a72184c4738879085e381622a88ba95cf16742cf8ae69b8f142c6d985391b4f00cc78f4c738c6618e458e8e26917716742cf88ba89d305140a184e91b921a8c482490383421cf2285c45d1c46142c3c6877b048e182c3418ea10822240c6f482cf06c2391c6cc49038a72168eaa6829889d316742cd813d028a13a46e4450b8a16174434685d308ba168a2e9c59d0b361a243458dc927f224122d1c9031bd20a1c711806b0a16174c2e885cf0b9a14e43058c731b4e001c2e08d95008a168c58e8dc91de2107440786411c9202e401581511b8e24126d3c903195237a2639c8112692010470249038d1a14e430580af120636641a989050d16050c2308ea11d86105c01f84fd144e21c42154a27851a04ec407833d07923924b5d8da71de117a62f483c91c91240e30580af02c21a341c986ef06d62d2c6e4841d0d1213d435a88ff120623c429c8ea10bd2392453d8f088bd35aec7788f090c724d7a285c60b0a16388c148806b18e624145a58a271b9236647178de9015e0b3c023944929d20c541ad868d0dde1a241a183451cd613d435a8ec311fe107c2f493650056177c05082f70c660bc47244e6b8d1200fc27994a69c5f142cb278e0588c23b0a695c4f50d6931ce2858e2300d614e43c6825904aa1e2419b8c73071a0b2416582cf1bd20cac695868d2c8637243488dc7851a5aec778841b053220444078da78c723c22695ce23059e1a9c1b44c738a16388c1698c7329d132a601e85391e3d31ce29c878d04b20cacb5d86111e123bc44718b4591e24eea513c50b1b8d24162ce859f1a550216042808304c2016c02c8caf0a251cf62cc859d0e1614ca29cc5f30bea16642ce860b168a1cf451384611b6614e405785c118e6071401985330dd2369a29cc5f30bea381434685ed0e7a289c22a8e23168a33ec2f885ef0b7216742c7859b006214e463993491022206440b8815027622843f788eb106a24146548dc909c6007416583151dea04ac1994ca9828a13d426a817109ae1ad435b81870dda1c64a9145398be617d4702868d0bda1cf451384551c462d147508e631b9213d47178ca90a7223d424587ef1d463652731c2cd0b3216742cd84e3003a394616483a51c830e9c2994ca99c0a32a2717c2030e9605a2654c73d144e17cc2fa868d0b6e1154750935f1951381639e8a270be617d45a2870b2c861184a258dc91b6606840a280311c0a05c43f6881726920d846394e058e7a289c2308e2e8e7b17cc2fa8e050e7a13f4279868d2c86372239ece050be617d45a2859d0b3e1cf4346870b1ca2517472083571c2d39467028b450be617d439e868d0e1639041ab8e6a9c8316642ce81431d2651aa482c37306fe39ac0a1833a8e7b381401f951118e617cc2fa8b450be217bc2dc85ed294e1bb439e8e2327f6117448280571b6638c609596988e7b00fc215887711d61adca538cfb0b3a163c2cf945d0e7a23644238cfd06a639aa67ec03f085621c409d814306765734a35473d8b3e1674a2e873d1d4133ee2ce859f19fa517467d4e058be617d45a2860b015e17046399657145601046e495190d19371e71182d300d637da6ddc6bd0b1934ae735945d1c2d2d162fa85f31b3234ac5a58b451b6636ec6e38dc9028a38145138e2f1c620d6c6394e2f88aa38ba702c14509e65a7a6e4c59d0b3e38aca2e8ef89b8f36ec695860b06ba17026ddc5f50be636645a28db30c161a343778dbb015e31cc0198da69b771dec3c4860b0e262d146d7c5990b3a0584a2a8532968b34ac5a585f50be636642dc845d1df236bc5a28dc71b76372434686ef08c2529c5134dc99a562d2c2f9845d1df236bc5a28dbb1b8e1184513956b1b8e0d6c9a48c729b7713cc6dd4daf838636ba6e3c03f1b7711845134d2b8bea17cc6cc85ed04aa1e241c68dbb168a38147118dc7007a00c46398e3d1a55371e2fa85f31b3236ec5a28e051c4609543c4838d0bda37246398dc71c7b0b3ca244dc78bea17cc6cc8dbb168a36cc0d58dc918e6371c702877b0f12182ca2587131c5e0a7c57a4e2f8be6590c77c85f51b661e3412c877b048e182c27984ef144e14e42458ef51ade2236099867b111938162fa85ed0b3a166c2cf945d27f6117470b8d1108aa00740a181ab144e51ac27984e31c5537269a4881311c236ec6e3944b0dd218526e3c2550f120e342f985f50bda515422e8e23013a51226ddc2550f120e342fa85f30bda182c0b08d5d18e636bc0d081c31b6600cc9a488190faa36ec711808300ae0bac1644dbba7f6015c0414db38b3a167c695945d1a2136be2f9860b02c23574639944b0dd2369c0208033144e11542308d2a9b4f4d2440988e10c29366e3bd85990b3a1e24a4f4d998b3a167c742945d1c3536562ce859f2b913596169944899074d443e64c738b3a167c6414a7d851631ca515c70b156d17066e380af1b22001c6aa8a7d145637242e08db3090e12246d58dbf00825a9a2e0c0af1b220a1c5158061000e355453e8b451b92359420d85c111e22354470860d0ca238143a38dab091636fa58ec59b0b3e02ec2414a7d8c7218ec6d996bb1b3128ae51596431b7528ae0578d91000e35543c6877b0b36167cb278dab0916))) (q (ReplayFast.packedGroup 6 0x7fc9ed40ad810a02b42658009007e088421544cb8b32167430580af0b82595c6fd8041269259f4b3386e91a76070c29940ad899602b404285bb0b32167430585c11c1601049a4967d10321ba43ea85330342070cb3c8d4a8b77002401f842b10f6206c9a48e0a899702b430580af001200fc0a2842b10e204ec1ad83071cf63aec4218e5c898b329c66a84b7158d02b629c860b015a02bc004803f08df4d8c21540ad810a02b421482219be221ca056c0850c16002427585c1015a16642cd80350082343c7008a93043a36ea056c4190a72088417387b908de203c143828d015911be29c84c50d22111402f835d1a2e375454986e92cf90b9e438842c844318cc31c8b1d1bde59f49a486e92cce2a4c69841f5810a106429c860b0442001c05785c11abe3734b2b82871c5607d4237835d1c2e1a441738e21120a4d24719881118e6203a173c60b044202bc2e080071abe595c71581f508de28ac3c6877b0b36121c24584611c4e19ec71682e70a6e300a237ce3709e213b44818e2083eb182c11085c1000e357cb2b8e2b099638dc2378689034216ec710890503ea529a2ddce372cae38ac3c1877b0b36121c2458e271c5a38cc3ac85ba8997182c11080af1b9a132c71089052a21132e3058221015e1704515878d0ef6118433d82e717e111be30582210b82001c6af80af1b9a0a1c04284190a721dec3c48e3708de1c4c70d86ef2cfa388423082e717e511beb2b8e2b1c6e1a243c1859d049e166c2cf8393038a2cbca258b31164a1ba41aa83a70d6a387c70b83dd161223fc58895e5101e1c841e4884708d631cc32e86428443132c71b8009044238843058905085621ec3f889070b32166ca358173034207c4237944b1b7638b2265c009044238843058905085621dc4758a031c56241c344946b0fce1ad2237c009010a0884710860b120a10ac43888a110fa280c715890708de389c29b84d70b7a1774238446f801208843058e21120a10ac43d87f108de21d44788b1d1c6618cc328874d1c3d11be483962d1abd08865018e2b120e002404284611a2238a4018822108de389a110ce291a22058412c8247049e12142438e2d0442357c09982012d6d11be02f84190a7216742cd859f0936284c6508ca31c1a132c442887f002211bc46a4a038012058404282550b3a1e242cd859f0c16109426093f90722280c71084611c52590ca2384e302da175401183930906389c24d8ca1188a1b540c694af0a21280e2ce89070012166430589052c86511c71b8687294e51ac3748e92920f16742cd8145028638acb0c8e16920b00fc02080af1b99240e2458e2c8bbb126c7144009995200222e9c5990b3a1c2c0e585328013002430585dd0ba6240c6f184fd1c21240e0b085990b3a166c481890709fa518c4828e36920f16642ce859b1c423b54482c2cd09c6511c00e85cf1ca1240e0b082550b3a1e242cd89051c42240c76a490582c209542ce87890b3613f4a318e37120710949fc944702da0e342e78e3c8ba717740048161010a1e3412a824f0f12590c76a8dfb1c5600fc14783610ba60a76023806b059e0a722e9ce8d02c234eca2a85d28bbb00240b0808509e613d46f18e211dd613a4afa45d3a89606ac374943689d30a3c260878d04aa093c3c4804700d60b3c1b0829d86b60e340af85dd2b2e0b0a004c46102c2021412c82470b3e182c00484e90916121499e968b02660a744818d5b1bde174c6fa429d9a1e34c46a582871d5e0a72481c68d2d411cf640993488d1b14e40d085e9a692204c47081f50c2513a6274868d0bd213bc6fd8d3b0066017c45d8083034206ac39e8e8c8bd31a347008d3f006617a445dc7d711d25a0a2f4cd3f00be17a448180828d1b1a347ad84f51e851a3627d84ef1ea113a62ce859b0b3e590c271944700461754241868d09f638446a78f2509d23cfa346ce011a7e3cbc78b84e98936500470688831031002604284e92c86109c0b085990b3a0d84a2a85330d7a1a342cc859d02c2515429986e90a72184c47387d5001213bc2f4468d8b32091c127859b0916087c2c645e99d1e142c69f400980123a34285c0312ce113a604281610c16142c2f484f50d1a3d0c716944709d205b2346c1610f061dec2cc8247049e166c245821f1cc905b63bd85990b3a1e240b645e98f1a09643bd82470b3e182c6a78f5b091612146c581331e4a19ec79f85d38246126c55f450b82c21dec2cc859d0f1213ec2778e371ea2511c2e78e6302db5154a4f40858c16371c573850b010a05b40578e2302c236cc3bd85990b3a1e242cd968b0ba63664a2a81ab0a662cfc3899643167237222e9c3610d1a13d46e4944709d3173c731416d810a182c6e38ae7015e13a42858db30062058429c816d2d16174c0d094551d420d841a981710d1a24143f593fd11e217a22e9c41f09d200c42cc859d0a661ba459a81ab1b323a8439e868d0ba60d4c1db86b5120a23fc483813b144e1fbc19e8a0307c605ca0b6c8bb082e142c6d9842f10e6238429c85990b3a05b467d853282db182c6e38ae7015e13a4b4b40859b8e2b9c30580af010a1a340b68abb1b9210742858db302c2115445d842f10e62384702944b06c25152702c53919f71ba4309416d957637242798e04810b2aec6e4860b1b8e2b9c05784f51576372421085d30c16371c57380af09d2) (q (ReplayFast.packedGroup 6 0x58463578750ac1b027417556078222096aafdc26514ed20ae415831eabef156c124851cabeb09ac0c295c6abdb0aac171557baaf61d4aaf4c3e91ed15796310867eabc7130c99054e182ce0832776c3bb1dd9160e2c194e0921f243c37a55cfad0e1bd2ae4c79b0b59571ea5d85a6ab870d049d655bd831a1442a8bd5172b7d56ee03c82e4ab7306140c38bc2ab470acc171559b84d6099c54a53eda7da526aacbd08d0dde4242ac4c06d095d220e4418ebcaaef1e5c2b5949aaad70e6c1ca8c5aaa9b15bc1f48ebaaa8f0e8c1715545830a546aa9bc341287954d60c28b30aa5b15642a981e7287153263cf94c910dd243e47c890eaa3309aca8c5523830a06baa8ec57b0ab15466aa295cca95f52bcb414eb59d6a5a0aa88d373033d53a636683990df1536eacd81aea99f1d343a4927c8f7b172c2e487bca98707b40f284e6a7ab00cca00805f27a953063cd94b183624e2c37a54af91be527e9a88ebca92b06741c75463ad4a2042a1ac48925a5345631c8d14a83b23b447b936510364d849a44ebd8bee3af239ec8330e79505613183e91215504e45c8866a7fb1ab4407422b80725914b36420f891212ba106c20d0456083a9fdc23304114fe62ae8494a7eb15bc6af93ed041d4f9627e9512a7b751740388326a72f3364642839718954d8e5ef8397178d4d3642295e49ed31e747aa42a5854a0baa7b2c07305913d8657e8bdf072a2f1a7aac26929853d4603a82c6870301cc1c04f4f904a102240ec5f51a8a20743084ef98f3a09a477c4c7f98fe12dc64a4f4b84d23d1e20488250df13cd60c3818518a53c961358f238d9a388278ec6cd030a4fda78ac06b00d20e42788d04302423eb2786c79b04d616b2781d3b10855220e410888327b10e061c082c89dff00d49c84eb984e23ae277cd5cd2c221022776c7790f0e1afc31287129dbf00c47d34ebfa97616b2098c25102613aeea4993e510dd3ae63cf954710dd3ad6a1a80809d5b017c74b4ea38e42510a1d6c2b307593a863f18e7e81b31b3437c40d581b2000c06a4e97806a020474ad3f511f93a3e0f083dc9d17018c37c4e7d82060c9a73dc3230cf1320e01a805d1a8a320c040427584ea087a735c5f50c22237c473935110f24dac2164e638d16050c19e4e5d807639469b1842c8f971f2c2164e498bea1842723d6ad11e938f60a1829c9c6f4d8c47e4dd78f021de46eb4df78b8e170c1bf8df7003a0d42515c033145503ee20e80fa82d313d40b44e33ac863d3a415c41b105538beb0795969c5b507cb034e2b8f0256e21a6c5d9069938a601f8eec9c4f00ec2164e2380723a5a710c7952839387e0178e8a9c370994af1497984ca25e270bc5632b9d381613d95bc9bbb159ca6049338ace24ca2d4c5910b5137363cd892e9b931ec42094abb83322aea1d6c1930759371e36e960c9b770f9caf64db38e5257a26c5c5812b7535de13c95769abf0994a9a4d5d8afe536a68fc5812a3910c620b8430885f105c2174839851620e2437c79f10dd34460b08d5c99f704149f84cb78f4e5252654c59b269931ce11f824b026d3116053863b05e12d262af9492967f11f408484ae967317e42fd879096631b341bc4b2f85ea5612592c1e30aad2c763c387810d4a5202588c72b03c613642c0855695cf19142414abf8b02139a55dc2b9071d0abe2fa82ae945757ec03e4a2784d206ba4bcc563293525de4bb89790bbd284e131826d04d2298a451c8c31145280e2c8859519cd241e33785de920b15e423c95a10b6a08fc12185590f02208a481c6990d8523562cd95a287871eb41e14843850204da3f3c72906820f7412483888f7b063c0e64759839e092ca6746b584ca08222eec265041516ee131953689d30e5c1ca8b48899f1e6cae1429d8d160cea0fad587085502b6056829d1dca02b414e8ed1015a07d414e8de3010a182c26780071ad63b3479b8ec9163a18cc79544cf815a07d414e8de3010a11be01e8ecc853b07d4042878d0ef616642cf860b053a017c2378009006219ec267968311ce329c66a87d5096e0202267c539099d11be3058007053a07d429c846f099f369c6fa446f810a5a0c46f88e90f72206c706849b08de50046ad446f8a72121c6d38dee853b1184b2180850b36167c3058d3b053a001c682848b090e5a2c69f8d311a6e126c29b8cb6853b118404280090c165a2c69b82590b32091c2cf8ca719aa126c25b8d31158e121c09941f5ac8609642cc82470b3e182c0578161001207d4230836128aa5a2c59a829d1a7634dc09c87bd194e12dc66a429d8c1602bc0d58e8d1d120964123813902561ef20fac60b015e00240b080ad2c8607d40428ed5028a13a4692803106c23a0c0d596710fa61fb40b84221ab8e2e32056c46f07260884056964303ea0a443c68255049e1e2430584cf015e0584004803f028a1774215887b0fe20a7468f85bb1a09133e11080ad010a1ad4004803f028a10ac43d87f110364d2426746b58c16001c6ad864380823b322eec035010a0024afb9670899f356c2dd8ddc88df02b4305846f008217746b080070012133a2eec46f0082182c51585c100125442237c0ad08de356c1b08d608b7707fc0b9446f8a72182c0038037001211ba110c0ad2c8608846bb44cb915a2432110c60b000e00dc004842b10f6206c3f88037269237ec1ad8ead1ce6) (ReplayFast.packedGroup 6 0x2ac2a8bd6672e81535e0c08366a98309c42d64acd813a5c320fbc7bf03ed2ace176831e83ef1cec0fb80d9159a1de4a828ab2959b0ee40fbc7792cce07da551caa315994d36a6b8787053e2aec56641f783ee1cec06c8ab38f0e2acc14f8acd85d60b8c035970483ef03bc1d194c10cb61cec06c8acd03ee0e4c9a2973f269a3106ba58c40a9830e8c32d873b01b22b340fb83932e7e4d14550934d8d9a061414f826b2dd25b9c6eb86a72d6a01e4a6041f7ae7e545c1d183930b420a7cb94934d025607daa8bc3932e8d4d363cd95172a3130a613585a72de6571a566c7792cce1cecba087bf81b219fa2fcc7812e2a375ca40420f82ba139a06cc7792cce0364296829f041e036404e82e10e7618b49a286270bf2182c3c38ad515460aac9a2971f0a4e5d143df97410f362b341378c292de22e043658c9d0ade526c46689110de61abc6424acd8f362b34365934d156a2ab4ae58a76ae8b05eca20534d95420e5c9a69660adff163424656f1865e09b460a8c312e8a2da206cc20f0e761e1c316934515460362abac7810f0e2a7e1a096ff07b9036639d862d2e7e5d049a28627053e17e43df9575153e5bc470c85f90f7e32743ca8267188203645c056f1865e0e6c60a8c3116d25bc46134a9f8bf20a7c313862d268a55d43df973f153e3c94316973f053e189cba755758f0255d2ba7d3450bf2182c3c087bf15ba55d4ba1c269153e2a84ba18a80ae8b0fa4b8cc6cd072e3d1aa98c7810ef254c2abad7192e892ace9a28aa3ad8603840768aba94e31abc9934a6794e2299c54fc39b07322a7a538cab314e20e54551420f8c5a083a792ca9f156a2ab4b788a768cf308fc2da420f81de189c16d873b07720e8c1d99741268a116c1c985f90f7e3c9428f85f9268a083cb8c8678841f1de4aba8357061602e4b90823f0496083c2da574d8f3a2ac2abac66f0f021e1c18582932cde241caba83490d4a58cc1b74f25ae7e2b54ba39723065e3c923dfc78f0f021e343bc878706161d6c14986bb120e191c3df5747ae8e2ac2ba5c32f18295d266108b6918622094613574795ba5534540574586160a4cb378e8f0bbd03660c2860b01b224543fc81af02ce3212ba1c6cd07d23d1a647cc2915992b56ba18ad4985330a41978c8eae8732541978c2cae832b6c64d832f185d5cfe5908a6f065e2c12b9ec20515055cee0bc821eabef1e043c395f6ae730fa47aa55e981fa0c7aaa3d6e1072e25b23ecca0f072a27aa39dc09b2e150c6614f954683ef5c94b94818503ee32545ce95e919ed07de0c286cd07ee164413595c529821fcc3fb884511ae2334ae6949b0e7632745d18c311ed20c640fb87d8aaf715bcabd57378682368ab9ac29f0625533614094ccae670e341698390ae630304b8d4c998f3a1022630cb7f18c20f9c64c572f82a60602b96d54d169d5cae28a8466ad6b1e3c3c0878d0ef20b9418582912d6918063008452ae53310462e8b6f2a9a315ab93c105095d5c963cd879d19295c8e64e8b8118825bc46424f478f3a3d1ab90c78107ba5c6aab5cb0d072e2c8270cd56b1c313d2e3ce8f4aadd70d2cb75571f80e65c12629c6cb0d9a314ab8ec27104ca09ac5724abb9576574ab8dc647060904c61208130ae0f170cb8357198c8e0c2ab8bcc9d17020f9c63157158d76519ab89cabb06995c4658f825f16fd0a8615085eaae1f0a4c147830cae1b0a7c1dc82eaae17039c09a5709861e0f7418253f584ca4fd2b83c5c50cf15c163c787810f1a1de4b8240b7816e02d412d5705a88a0b2ab6ec18f2dba00aab81c18d2de95c061a0943d2dff09241c656fd80460602b7dc3992de15ade0b385710f2e5adaae4c2412b915be6232867eadef0e6cb6956d7adae1fca751c5911d4625e2b7ac56303ae4e7a9f6c4252be2294270dc56f27da386a792cc2d1862309c7928c14ade7232c11987fd040d5a1eb4386f8ade31e5412f81672ddf1abcb6856ed88c21232b75c241047e1e043c386a506c6057ab74c6bb2dcf1e043bc875a9d1f0d2474756e58d761a92b71c1672911560e1cc9582adc325c41cc89dc96632cc44248845119e1fe448685a9035e13ec37a56df80f206b2b6ec177039959161d29644adb7136435256d984de12dc2d6482584c60fa448588252d415b5e0eb87c8adab173c2ea8678a7f7097c9fd8408ada7059c13483e90ae2242c9fdc86910d61fdc40093faada3061436695ce87df2dac1f75575869255d2b67c38d0716066416355c984a204daac1c26b2b9251e43cd9582ad9b09ac71056cb82ce573ab64c1e12d8f0d041ee56c581360ba2b61c291052a0e2ab60d4790ded5ade12f949b119a232c3fb87fd27f74fec0d756b5a88a191c2ef56b3ac2a1c6c1f396b1923a1d42b57c5951bba1c64b56c8b911b95aae2fc8630ad4f36ec1f381d52b39241e3398906ad4b0d241ee56a18f2a1abc37a569f8b0e531a9c5c2832bb1289e9c58a26ace30e8cb38569787665042b45c2b500ed59c61599670a69b4d34486568180920602b38c345071559b63bc878707761ae43895591852a109435185de87530ea4ac888c78566231aac1d5192b7e560c06c566787661032b32c345071959861cb80d8acbb15e42a95645868a5402b16c26b02ce52eca3b4e7d8e42076c2a046fb85260a4473e46f78df61d9c37b42a587720a92b0cc3e50e36))))) (q (q (q (ReplayFast.packedGroup 6 0x164c2ca868909a104be2f18e08825b165c2c884bb2f3210a206dc03f007600b42e585c90b1e340c6bf8dc1025e04b49b980da8ae7164c2ca868909da15cc45184d08ae7164c2c8874709da15cabdec0b900555ede2c9859509e21a24bdb842a9b5b171c61e95131d5e13dc27e8eef1df636746d657bb8e8e15cabdcc1c32e3d5edea4584d0af6b165c2c9863908e15ece440889b025612eab26c5970b2a5932bd8c0a908e53d8ea4584d38b2616540a284d29e1721f44604ee982a600aa6c4cd891dd2165c2ca859108be3d8c23084550972353478588970f72589abcfc39b2b9d32ae28f8caa9ecf017c2204e0f8b2e16445bd9799097536266c4964f1c1d39862cb85912f3d3626bd88d890b2e16441838e611ece18ec32a8ab509715ec6092803b0b2e164425d889910e610b2bd7c69106755eb62c58760af571e9c20657a98c7211dab49c02f010156be2fa805d10e25a4c9a895aea99309c4a6456258cda5892bd3c7af0cd616d412184b2a6834d04165559d83aa5674a9557a58036041c16493848d371a7c34d8790a30313b48c051ab89e246aabd1d3a72f43205441a8330af3f2decbced79909711cf639e8330af3717fc1645799913621d2bcbc6950d261e42bcac7190aca1d3abc9c17902fe5262bc8c7a927a15e3e1ee815f0e661cb427046d78db21b5c2ef578d853e0dc2bc5c62f07760a7c17554218f5a0edca104281876a0a02bc4c6cb0df10a0614087b308254e4e73f93931c0d5e1e30d862327d55e1622395b6af071964aad80d49187137c2ad457789f64e8c4618576af032ed454b832f17bd5dfe1bc8ac6aefb583c015949900d60cb2b05c5d90bb6582c015573b8d2e1382080c2430496038c13a973b02fe0402bbdc3b708195de63c087750cf95dde30c862127d55dd60778226aee70a5c189577186c20c2abb7c0ad00c1589631587a90d0505d627981452c4905be0ba800502dd5db602f8eb496ab0f945aa55d1818a598cae8802aaed72d5c5f183e7179931861f28ba296eb2dd4630576186465d82bb4c797193937f601b8dfca70f157c9c34e7b8c8e39eab8fc21d2e3d03ee13380faaa3b1c9ca8e56718f4e599ab32c6df2cc9591636f9670aa6b0e64a9a44a38cc6128aa4ac6df2c893a3e3968e8e8b071c9c2c14f518dca52526e3c6071ea1065e0cb8dc69b171cbc6c548958b2e2252406c28d10195d9e21193b4ae974ec42144ab5913223ba37dd70b08c22ad4ba580e7061e31cca1e93b508461becb315765948629342618a34a6774ceca0f57638fbe20f2bb0c06b2e715d7e2b988c3918621d2baec0c30a9e07babadc4f520d55c8e5d48b5107c62eaa856d0ad2e4642d2856c4f109fa42b2bacc03f008242aababc89911de1962baac7e511ee19625e0c3971781180e30182c4aea70bd41ef575186825212ba7d70717bd39ee3018e7aa7f7059c9fd574d8bc65aaaba5c7810ef20d6c3ad541ba7fe506c6224bc597ba2f141cb8c08acbf02c4b2f550daa1a30f2a02c0652809320e18b8c82ae875d0c1e250f7a1de43fc27890f6a8d70514279946aae930dc4a8c8368ae8f0dc4ba1c37f06dd310627894a68df71bec62057398c060b1ab98c0412a9d5ca601a94a6a4f35ca427e84f324f15ca693684f524c93e5eb948f8f1f2e13c47cf5729ae5213f42799016ae533ff427a8ff6ae4713cc8d8571f80925cbab8ec6890d6d5c568c090a509ea4622b88c4c302ce44cab83cbd107c62d82b82c05d14554d8e9b18c0cade72f745af83e3179d2c1e1cb8b06a3bb017c02e91dcade300fc27e94a6841f1a8c10756e9807a3e3ab72c0352a1f543c47e55478d8217aa574cae92a8d5b8614782a3005530ee1cc8c3aad6b0e64b685547ae3a5c425bcd5c109c52c2e134839b0d963d1a274c4e916f20e6c58547d9aa8e1f6289dd13b09e2446aae5c1d70ac61ad2ae3c7810f0e5b92aa3d54707365b821bec6d5108e0df2a98cc57072a2d1aa8cc1510301545e35e8712a9a311e425753d78ed60f5263ac6cb0a1d2ba6b8e826904c62ba25bacc7507ca0fa45ba4c7598ea0f8c5cf53b581ce12429a6c2f503c20f7a99dc2f506925212792c0e7108531e617a830a98b3054c3524c418f021de43ad8dd70d76507a5d2cd5f276a54aa5bcc4e918b12ad607383128fb31f644c04aa5954a0f941f48b78954b2e941f18c78954707dc55a4a778f1e1e3432383052e6202f412d4a758d5e15aca3a495b8b0a125a422d05f02423f4a158c06505611efe2b894d08e771e549eb41f783ee29dc1f38aa481b30364b9a471798822a82289c95f139e0cbc50541f787ca0fa453a40d98f7e036439d87792a0a07dc2968ad481b303bc0fb873b01b21de4b33953115a90de62898c8481f709a412f8a7681b31de439d951701b203ec3bc9667268a5cfc07080ed269a0e4c1d183788a270cbc613437998821b34b91832f2e9103ee3bc96670ef21cec0fb951701b22b549a28787053e2a8cb9f80fb2daa5c1c1d18aa1030a0e4c14f8add268a5d34b5a80792a3103ee14f830b120a19bc07680e107462a841c9829f15ba4d143bc865b052659bc1e38f252e8603ec48383492e4208fc0f285b500564cec245844b08cd03ee0c286cd07ee5d3421985eb0a3e1a9c64786f50b2a245448688d71166211438c87172bc2144c1bc895b0be603eaa8cca812e72) (ReplayFast.packedGroup 6 0x146c6484cb38b2a16442cb852b1959328e2ca85910b2e32b435784fb196657bc5938c918736289a524ca4909a211e42cb85910a3e31c62928cbe9493134423c81311b12147c2cb8591194a1abc3b08cc08a3713f427d8ed689a304c4268851f0a35289e3b8823104761da4b43451b8b26164466785930b22146c67781311b121abc3b08cf08ff30414259451b82621494268c5950b26164466e89131916228c6c484d119c237842c985910b2a33743b8823b0ed21abc67195ef0b122cec5ca81670736289c37c44d18b2616442ca852b19b904c66c485930b2a164409884d119ba16146638ce30d5e14ac67044d18b2e16542c8857908f232b225dcca119621abc659444188aa117422d8d431dba3d1401a97b6826304c445185970b2a164424284891dba35a422d84651d82348c091805f0976370422041318a3e149c686851b0262122445185970b2616542c88b410ff201e447e8edb10e22b3c6d887b900f6110426847f98b2616446868b410a3604c412488a31b1208c411d87691492056c66784e709fa06b43fc89150a4a33bc63894e90726599462a4a499a1a328c28d81310186120c12582491491146e68685970b26164412082430b6232d428d8a49949236c42594c718ee208c411d8769271929263c384a50a39146e68685970b2616442d88cb5048614542598d890a4a1e043bc85930b2216c46678cef0d5e1d6c67841319a1a04c4107855d114636242c982310476164428f8ccf09fa149c2928b4119de1abc678858b287a2e64638851b035e0e4c3fac399275a315228dc7710b261da42c887f50ff21ff448a94910df232441c9840e89a33c046b68465024634a2098c4d11a1a328c21188a3014236242cb85930b1e16442448d3d09e23d1467f8d750a3e292465a8cb908fa146c28e819b008a04c469c8123159d146e28d84a704b534f62c985911afd13466c484891a7a13c426888a510ee4e8c215803b1aa534f66868d890b2616446dc84fd1afd34366c48d0d0a8a165c2c885790afe11e46528cc109e23d243a48eaa9a1b36242cb8591090a15e42bf84791dc633043a48e9c99770054b7e4cb98bf61b742ef4ca388fe36242cb85930b2211ec65a85210b0a328c65c86af1975228e45185970b223562681c7470cb1228e6c48d491dc6343427b84fd09e23d5c6e28f491a7a1454783964d0f72340c4388f21085a00ec4514d3d82a616542c884e30a8a15e42bf849119d25c7c29886af19cd343677185950b2210a443887b9114259342688f071e9214546f08d0d1a7937862c98595198d340e2cb85931a0515d646285749a93165c2c884611a92115478397b32c99370644d8880914711a44514dbd90fe59326d8c5970b2616542c88cdd088e32d26d6c63926aa5ed26ced7b51e160a6a6c2c8991111227e00e8180814310cc050412f827a0602050c12f0142165c2c88ee3113e361444b84b89b0b21f4bda84891d8d227e0508d69113e3b742cb85911dc6356625c889d11ce22644778d2fa6ea195244fc5e31bc204942cb85910976133444f412f814236247718ed70e8e165c2c89757097102866c480a1025e356401f8d2f09ee36b2697c5c71b7a34bc44b88990f7221ccb2684291df613c4b108f409ab310b443988991a5d34f62cb8595091a11e46504d2f8b2e164425c412f8b2e1644097803b1a0f5e74216412f9b1204bc27884d1114a21dc2144d0391021ee4445887108e6000c216412f9b12028409785970b22341cb268d851a0534362bc8cc89a0f165c2c88881113612e2681c5970b2212e42e385970b26225c44c887d10e610b400184731b62122478996211ddd04be2e385970b2212e444b88990f7221ccb2693a3085213c46ce412d8b2e164cbd840a19b12171c0508d030bc634f4438887b025a21f440d812f1a923434bda80412f6e34bc69c854528a65824683412f90e62264438887d0b2e164409797b50976048ca868d59091237b26d8c4891b6136766ba8d532c4235b269ec8fd16f63432096c877118a04b46a48d3d09ee0a6a096c8710f72171c2cb8595006a5edc09684f709fa3d046de96211ece3bea097c12f0256383a681cd431a063d4c27b812d825604b2681c0352f6e3d142e380db28a6370427e8d9c81b7151478d88fd10e221f4bda8f5e814336242e3858f01b6028468185eb008e36b427b84fd09e23d4c6e08f450386514cb97854905420864abe4dad8b2e1644bce84289b3b164c2ca85911b1f331c6bfc51f199d028605085c70b2e1654704805700da35fc214887110ee1ee443e88a1118a1104bda84d105363bdc7778efb1b3a379a6bfce0900da015c2f180a10b2e165427b84fd09e2363c43887b9088235fc6d68ef69b1f2dec2168dff1b1e37e401d81c32e3e3562704c0db1bce01140e18627013d379e2f185970b2239846c78d85af3a4e8a14dc5930b225eea050c12f00825edc5bd887110f621f440d87b91e92379c05096091b8902862e585c90b2e164c0228153005602842398f21017603146c2829b1cb5379e2cb859500ae01b42208f06825f04bc7af40db8226036c02b806d0b2e16542c88e0f0976225c3dc84411aff3c042f18de681b7044c2e385970b2a16446bf84fd09e2383c25d889711321ee4439842d0002036c22085e31bce363cb108df89aff044c09648a39eae36142448f2089a3)) (q (ReplayFast.packedGroup 6 0x2ca425496ca83d707ac51344ab8b2a16442cb8cad0d4e1dc4118823b0ed214942938ca50d8632fc59481672b9e0e6c5f3967118f912a61c98399275a311a114c0270b2e164c2c88cb50b02028401385970b26164465a8595195a036c1148771046208ec3b484ab0a4e2ca425486a70a4a1b0c65f8727044e50340b0979f18f912a625584870b0634b2114c0ef092d036e01380a10bc2165c2c8867f197902463d487a30d85009e25480910452009c3bc877501421dc42ca85910e0a568423c8d1f0eae12b441180db0d86090c12881090a2a58846648b970a66339c674943908ba005c3de8e0507262094646445188a214ca254c9050123009c04887b30b1e12a428f852d1679111e13f840a8123009c254858f0b2616442ca8cdd07261de43bb84470a4e02445a0820f0fe9163e25480270ef2028435387710b2608c411d87690b2a16442c78cdd088e149c2598b41020a52c40958ace8b1f165401387af0b26147c66f44a9804e12a42c985950b2233743d58ce08953147c01380a10b2616443828cee8453009c3bc877701421a9c34c8697045212a43d587a50f6611443bb87710b2608c43b4859519c6322c670858f1ac616542c98c8b07262cf41cb950118a1163e2c9859507d20f945ca934718d915563a89525193112a611480a10d2e009c3bc87770b2616542c88cdd08a3111c048422981421a5c01387790eea11e406dc4ad1146208a048c0db0965009e050822908a21a5c01384470881009e04880270b26164423c8cce88a308a404880270b2212a42aa8a2d0b1e241c23c84508b1f16440488027014217849f38cd48aab109421184210e5d12a60488593004e16446674229812216542c880271991024628f8027120a3782013c4a901221dbc2c48555095208a4048876f01421a9c2c7878114b216d4489823f04fa2cecad485570d2e50e401389070bca17845654b3b8ee2164c118823b0ed2165459e96cb16752cf62c9859519160e6c59d4acb8142179caa3458f8b1e1dbc05085e70bc21794aa3458f8ede0244a6a80a1095202442c7859514b216d4a638243048a208c259844908b61a0c647979728be527252cc76f0b0a024251ec39710491dbe0489473012212a42aa8091120a08a404884a90b261654671876f191614b459d96fb18a2280e1d094108edf5bdc2968b3a8aab164c2ca8905172912ae34a86971649024625485950b22028404885e127ce3392048c2290dd2028425584a90b2a16442c98cdd0d861a5434b84790ab6092c0488ce48957164c2c8859509523374050857f0b2616442ca8cdd0e4e11e4a9686970aa908de0f6873307b908a625585950952164452c8b9704522cf450180a10d7a0ef4674823707d250bc6464237895212ac50185910b2a29645cb80a10d7a33a42b88a3f0d7228f435f89070b263374353876f046e08c43b48751124a200423c820b104604140928aca94b312ac2c884a90b2a280c51e8a3f0b26337452c80a0845312a42558a03014216542c88229172e28f451f859319ba296635f86b9120e28f451f84791a3e12b4224851a845316542c88a3d147e164c66e86a70ede08dc11887690d7e1af435c8ce9120e32cc1f38c6f04525612255c4a9095508a617e86d7045112ae2c985950a56241467044a9895212ac28f85930b22149467744ab8b22164c52c84a90a3e111c0828acf0a4e028435387710b2608c411d87690b222d042558c55073204aca5844ab9ba6083c9d683a3180112a625484792afd12a6292878714b20944255851d09b6028434b842509520434084824b1aba172c361802b0bca1784248804308cd296652c844729a1172e2e585db0d8532ce2b894f30f7d328e2f086c294b3164c2c8851f0a4a111cadb84b301b23002098c423026129563148682944f079c01548a38496129c2ad44bbaada1022141c4490ce612ca098c47b0bbd02862cb85930b2a164409882830142337465a84bb0a2a12b43358cec897704c414185970b2616440508cb50b2a33746d88441895a12bc3c380db84a21472050c1311146362451380a1088212b425787810496156a050ca270262036c2568131144e036c638857f0141036e25d88a31b12116c22a845d1dba350c27b80db1ea5028651384bb050602846c4859114aa19ac2ca859119c9295621284d90a4a241c52a86af14b131c625684af0f02564a2aac5530aaa1e04acf4a2789760a0c6c485970b2a16446568a2719821abc6384c919d5e4e9a524c1ed2a0d289e14184bb0262228c2bf85910b2e160c5c387270b2a32b42ac823f0a4e16542c88597195a2ca40b38525197e289c1c9839b081e31f22bdc57f0aa512ee1418131014215ec25d4679a9d24e04a9a457b8b2e164c2c88ca5145a333c517844708a257dc26c890689770a0c2ca859119910a0e295851f114636242c985950a5a12ec6708de116761abc67185890f4a2e540b38a2707260e6c6458283082512ee28f81311b1215ec48285970b2a12ea2bdc7a50af619e4a8e4451895a208c28a84510496146c2ad472fabee12b228dc72b0e5e177a268c4ed0e965c72098c5970b2a16442688479149232b4098852b196104c609888a30a363d4c26884790b2a29242cb8591195a244c63d8d891946328228dc4d108f21654524859702621644656891318f6228c6c48cb3196214b422f8ca1164e) (q (ReplayFast.packedGroup 6 0x5ec1114ec186821eca758c41f0846123a757c9e11ba628923b1ca150ec6272230bc5c30b9e185c85f4eab8e3237743ca86af116e5ac20eec1dd02f2088a750c69f09c1132e365839b2bc2132c37a4e9d84d61cecaea95349d370e846284e81a696569a3acc3e50e361d6273bc27b0f620eac2094e75a916135a733c3e514e93986bcc84bc9cbf1a6c27340a18ada028272dd13909e64c82729c0c30905390e1a883669c4755345394e0f816e581a704cbe117a60f946084e01971e321466a954d19b537fe3ba86a49bf315142c64ded8d7e17aa63bd71718c22ddc1f48c7698c30f8c6304deb97d212dc6034de795020cbc5b44de184861de41954ddf8afe4dfa6ebc2f90615371634b84e69b831ddcb334dbf8b1a125a6dcc7a71bd536c60208da98bea3c7a6c4c29300da108402197bc855f0c5c31d82af00160bc26bfc4310076562a229c4530b9a120a6bcc5bd0679359e3a4868b1ace1ada6bac8f10cb135b6ba586589acf2db432c4d63824a07fc06a4d5d91da19520b1c03b02c535661da960099df17546774d5784860cb26a9c90306cd352601f842c9a87011c14f809e9a7f1a2c19e4d3d8bea394269cc0dd197534be5458397150d07ce18980b90615058e0928162828307cc0a0817297cf0a7c1b44b1b97ce2c6a61ac3c9186a0bca696c299102a204c47888e11a5d34a66e3934b293a4eb4a2e4d23807e13e4a5a4b2b896e2caa68fc1931ec905bea59816e9a1b561c47e4cff8a8a083a677c2f927051dbe017876e99db0b24a18806f065533a695884fd2511179ea4a83a507620d9c1b585e70d85339e1a083b099cb0614b479534877f0efcb00488f8cae223ca0b4ce383aa0f9c1054ce1872a557a112c0ef0449337e27b843099bb58d49b28811274d33261838708998f17542734cc18b3a55625a6cb4d29f22bfa65fc0ef2e6932f61768cb981920c3a34ec69d06a132d63d786809963040c7924cad9bae4cea1e8c1d507a132ae14f8c78994b03242dd4ca19c322d32646c0451dd1322e1fb8185100931f612483dc9153526c28288a9119531ee36f8345072131be1db8c5087831eb41e0840c98db1eb4bbd4c558f365c0a5f3cbe715e931463d8840c988f12dc6af4c018e5a5a925f3d6670f622cd25d4c3a108152e5e1d9840a8ebb1a9c3ae4b958d160f2419c4b878a8e13825c2d27921ed2d061078dd2967b130caf04b3b82965eba594c14b1aae5eba593c62b0cfd2b3e30e86250bbd2b2e3bf83dc94db544412d4a2d841e586c1b44a278076058e0b180d4914717342e28630909f10043d7866d0f211ece36d838c8f0b0d0c1c442ad92420ff41ff8401055a390c4278785183e399c3d988a31d360f246098ba906ea0b6c74048a3855a0c2a3d9c785183e399c156884f1c860ff43c7877d080219f460d83c91d351e161568e431dc2213c622936511da4ee2156cee10f0a1df420088a3055a1ecc6ef8e9b144e0d94773875b0e920a7c5dc4a2787fa0914126840107f6087c14f9722855b10041fe96631d8a3b844518d672d3618e43c2877d07f60ab41978a271bbe3a6c51688f50fc629646d483651dce1d6c3a48e5e94b300dc0ff80d6945b3b8420083fd2cc64eec7624a27aca24e9a156c8a31ace10041fe96631d8a0ab46ef88afa74e00e47508818855b3b844518d671d3622bc1568e66915f0ff41ff8dcb06b60d647698ee71bfa36a2156ce9b08020ff4b318ec51dc218e420d892105121e143be83ff115e0d94773875b0d161d249df829f055a2f2a457c40107fa598c7628ee11146359c31c8da9006e39dc73f48a3860e377c3d9cee108020ff4b318d151d8912769b59348845709a41368a6c801308ac3c6877b0d0600247008d110f06091c127849d060e3ac43af83df0822088cb8b829f2e0d127624e8d3f08c2125a24ec0091c0208ac0578031093a018429c8f2f0256351a115cf59114635e43d9887511e20024700830704551ece22f8ed90f6610a2451c45f0192125a3d9c0091c021ecc7ad83652c8636fc2798f428feb0a24a02476f82425db2004d64f1db21dbc77e84591a7e500440a88f10012121c78b93bb1eb11dbe3b780610012593c76c84871e2e3d647978f371d991dbeb27845f1db100266bc80091e2e3d649d3881511e25aec115d3b91ca500266bc80a9045634fc3fa8ed908b23bf420c8039050e4d2440c88a30ede1f1403288af0012118c03048af8ede388c75848a388c6001a3fac22b1a7e35e401c9349103221e421587b31eb6590c7a184f308ca001a3d9c4fd09e236fcb2b8f428ee3562c47e422b9af200e4090822b1e2e02a4069849d2d5108aeb5d822b1ca512762ce859f00ba017c24e476f828a050c73a8b4b1e851d9e0a284f50d12135a397c72f21d613c4871472f89fa13cc9214705ace650022c7d4632691160e2b7826528e915f62af8b492ade24aa255c1e304f215f411144a98ace565211dc241082508c63b38765098614442a08229917222ba06dd6d7035d028613294ca804f165c05080270b26036c2ca8caa82030404a1340a181b6009c05086a70ee2165c118823b0ed216542bc89130a3e14ac2968ca118f632c4593839b2d96573c5c2816104f2078c11140db804e165c2c88595195a14942ca85910b2e009c6568229170e036c0508771046208ec3b48cbf194a12ac35386990a4e) (ReplayFast.packedGroup 6 0x4f9e4cb89f904e605eca5453b59ab20ec29d8c52d03014e3676c8a5ea7030cbc4eb537f93ea292451d5375849e1e4248fc39328fe247c9b5c6db07154d161d489c8a67700dcb1f50f787920cf441394168f871f0c21450bd87ee0fcc1ce4f2f850e00e405495389e2f0a1c31c95df26913c2e2029601076110ee0a5842b10e221f445087b708ea10ecb0f4e958c72195447688f510fa21e49ad842c9c3700cc6904ca59dc64d1263ec7971c3531d63d6840c94230b441644a0ba6ca505a504c34107160e243bf8c7c940f32941d84a058caa4ec447e4a019d2a020a158c5f7056127be3bf875a93bb182c33e49c59ba629124d2c9ed1ba6291a4c6c58b091925c61fb83f9138122b6350899e87633c5c5058591134a0ec450883a9138a0fe420f84231e42280407e89ef1412283c4c68265115a124450380c90a4e2774502933b12e1283e20f858b01ca125a456ca09115a23245074a09876228444d2857b14123c5c505841f0aba158c7858496941f3c5c5058a0f12e2061c4f783b1142215ec504949b04622812507c3b1142215ec5048f17141614c45028a0f0abe16a2456c9a51e4227bc1d489c5140203f478b8a0b0b220fe445687c9030e25c24f7c3b1142215ec50489a5039e075c4c6858b2c0522b645b88ad076228444d28f210af628241d489c5140203f478b8a0b02260fe40d080990a622814507879b09864e1c2af8c7513de50b44c696f5083e1094119818b0a7e126c806935925a13c8621084232e4d277621084251ba6149c4ee4f17934a0ec4a8a8a10934b0ea49a294f913490ec61d88ef713193c2e072898c9dd303942484ee782f6087a4a9c41f0846161c78b43b1883e108c1d88261276a254a1d8c3a9138a0fe41d88a0f1e161e547738f2f217a282c9ba877326d607547908805217a282c87b8a07030e3ba29bac5930b2e28244828a00a6d742f4505937504be25c49b58523140d4dae1d88a0f0f2a3cbc1d489c507f23c2c212842313de29249b58a08a6eb3b9c212842313de292450481d70762283c3ca8f0b075227141fc8f2f0b261dcc85e8a0b1e42201487b8a0726d75abc50250f7884210946e9852313bb27740c289709dcf108c212871b1dcd42f679783b1141e1e5478583a9138a0fe421184250b2209942b7949b1192233c46d96151dcd3cbe1d489c50842108c32d8663095a2802790c3a9138a108421180f301fa254cb938a00876314ac505856f04ca1e5c1d48021083e17442118425140a3c8452489ef03aa0f9c38d949b28ea232446588530ffa36ec3df86b5066e25c40b084f509fa0ec41de9265059627741ba90bc9e4328142958a0b14123bbc2928a069ddf15bc13287971bba55bca4d4ed98842108c76c4309853e039c1844d579e423cbc4ce4c6f8136119a1d4c3a9141b107cbb346fb8df653fa1d4ca0d075231bcaa989850f62599a637c999284a0ecc4da4c47876625a2614c3b528490ea65068f0121ee15746148c47075227b474d8a5e87533b8c63789df0752269a637cc6f2816355c4f383a9135d355e13084b71abe2e9446582ed0ffa0c3c65ec0c919c531beab189db0752268a623cc472ac643dc1308ee300421744211842506e60fdc0c2940b18de32f44f889f90b2e03d425b8d5f11921f240e781d713ee156c3ba87812cce10441648d56997b06141fb82610aba3b8c0ea83e7197a286c3cb939f022e386a65ec1d5030a0fdc130859701ea1f2411e87fb10b2338c65e952a98df098451189ff14b6165c07a81d5096e322c4698f0d14be31bc5304c47a1ee3b8c62380f51ab225ca623d0f7188e35644b68e9b12fd311e7718dc12ac6311c0ea8d5912dd37062c885950b2e286c4b98523142d311e7718dc111a635644b989832816311c4be4dc187ee0dccab182610bb200842e485d70ba21084212885b100a060c0c68dc105923bbc6ac896f12ee54ac28e82ed0f0e0ca2777c9830a4e291a6e0c5d90b92175c2e88421084a35644bb8dc10a39372613d83b51b9125ee4bd8a4912dd30a65068f49141a5eac1c98cb72ac63c042c290f70aba3b8c77780c926aa3d144bf8a3502ce30a29aac261143627e44be8a2f0b2e03d41fa81d525624ceea7d9570a56310842128185030e490e4f38dd3147d43de7a48960a1c7253c6e98958a17f08fc2094f658f36169213bc27717513d7e42395cc9eb729743cd8a529eb303bc1894f5784ee103a5cbc277172d3d4e2ec85c918da1b0a797cf2f14b53d263d893d09e8b12dc50f4f439312374c4c94f418eea1042797c56314a13c963308d5e9e433c842b4856f14953c864cb856113293c6e78d85710ade28ba78dc9910ad6265a78bc0ef09293c4e17a830e9e17108421286cd0d9627746e98a06941b107c2118a0d09193c1e1a083689df703242484a0d9dee15747718a0112a62834ab48a0b096e09bc4c693d12ace1e4c50885ab11961ff477d89a49e03107c211848c9dfb4b4cb2791a29df715bc20f8423092203246718cab13dd3bde0778eef883e108c248475387ce1d4a774c52d12e115ee21184250e4e15ea769c5811da53b8e33b8ee29dcf27bc38c8a4914113b8e2108423021e12d2111c2490482088a770c62908cd3b7621084230cd612d276cc66b09593b4e0f195a89d6303bc75847638842108c07980f50ec53b1e2108425030a061c7574ec584e6)))) (q (q (ReplayFast.packedGroup 6 0x24ac5238dd30a4627b44c1825f19150a0621184250aba159c2b68a510502296a09fc1f10846109409f855d1e3615a42b88a29050356a42a9823f02e31dd42da413f930e26644ba813f04ca098c1308a2f07620a044ab413f933227f46e08987142a250c1f385a70f2a1c6c0ea83f5140e27241d48a210cb6197432f817110b604fca8f880482e3261c49e83e70b4e1e5438d8415124e1d443a986a9278504fe1f381d51006216c105948f2a56029c01b813f05e220a40b84a2187ce1e5438d81d507ea1dccb59880310da216c105948f282a4cec6dd4a0787ce1c6c0ea83f5083e108c331877310063bec10549fd930e277676c8a349333261c4a183e70b4e1e5438d81d507ea097c76389991392266c50a89051e4203cc4ab49058842108c212939f145e241422084ad1476196c9fb499b8b2e317a4cccec704be169c77183a9142a0e6c75d95470b2e28bc435823d1962505a4c6ca151e42255a4c3c3e70b4e07c42ec85c909921b0c014841f003210943578987030244424c3c5d90b92132436185a7130e107c1f386af084a44424c3c71b0b4e1e541f386af0ea22494400816129224ed2264c57b0991251e3ce839b27f5250e2d38421084a266a41fd0692b164222264c4c90b4b107c2118585091913262d284c9104f53e44d644c98b4a169c26492430e42164c3d183c707ea107c211848d092215742c580c9104e1e74a6387fb29ce235a413c3b1083e108c24880c9091a50142ae8ed901ce37249aa895e89930f1c2d380250bae107c21184c9130226444bc856311961ff424880c90b760ea41d888fb2dce314418297708993107c211898d0abe169c9c3879b1db21c842c987a307ea108421284c91e86263c4c98dd31312209c1d489870cc6235c46485a904d6149c4b348278f36524c46688c91222235cb30865b13b913262af81db0e42169c20f842312f223244658853116e1ff4a7885410992131c41f831507520f8ca4885bb27c23aec1ea84f301520e5ca1182f1104e0cea41fc55f0b4e25e446587fd270e3b6420f8423128609942d3879b03b61c842c983f5133220fc4a349998b4e25e4469826503b6164c4cc89c7139603d46458cb712d526662d3879b07ea108421280f32dea060c4cc951d0cc63a8c362851d196e14ca4ccc97911a609943cd81db0b260fd43668c8b1d46198c65b8972928f25544a690e3196e03f43318f1d128d16962d38421084610947ad8a3514a629349c3855f1486374c4f489fd140e1694466891113320ea44ea86630882287a4ccc6cd072e3aec37a83e30d4e5eb44cc4a078842108c2128441143e3d14331896113aa149c50783a912fe474c4cc49fd884210949c38a431ba627a436687210b22157c1fa8ea311ae266446485a904de283c4b049d7a80a3c024e2c4c32b79266e36586cd1d5d26062c58eb092c7107c2108c6e9287281c24846ad8cc627522d3ca5d2b2a295c51b8943082a108c21285a7149215ec4fe8a610f2e3c042c0899b0cc251da2d3c41f08461234aca8a57146e293c2af8ed91442164421084250d5a162c4cd826503ae169c46488d312c60ea41d889d7196e0fe407e8981138a1f224b1ca0d12c6559c9c045a7ab2a169c52b559f8936567a2d3d4930b4e0ec425b883f12c5291620f84231df6081a356d59514ae28dc5278ed9144217642e486c314c21634ae789630d5a12dc52284c313d614cc0bd9122ab9f107c2118ee893d7107c21292d109fa4c82356c421084a374caca8a57146e157c76c8a2112c612dcae789eb2642565452b8ed91442258c25b8a370d5a107c21291332de24b424f5d59514ae27ac0b0817b130257d4aa987d8ab9f3b64510959514ae12dc20f84232b9e575610e8490ab9f3b645108a37083e108421195cf09ea13cca1955cf946e107cad0d13909e2445aacacf010af2293c28f95951489567e20f8421225213c4889559594ba549c4cd8a371db2288426195952246059c2968980a24710842118425225a44cc24d9122ab2b2974a93802900324ec2841c4fd2106087489655938a460602ac5c4f12121561e3d18680aa0b1e9ca824ebf84d63afaa2bc5f328ad55fe06c84ac9eaf3d5c1d841058842108c08249798f3625e2ab8c3932f5555bea5c85a8aadb233442388c9129255b4ab787c901ea03cc4c78ee3130d55be0e781db131650f4a9b83372a6a2622ab6c3f307f20ea44c3556584be099c4a454fb8842109436594faa917108c21288d72c2a1c64a4555638bb217242eb85d10842109436586cd12ee374c4b6555f86820d9a4e1c423084a235cb0a8719138629244e652438842109436586cd248528ee2ca859314755566ab28f68aa8f0e6ca0a546381ea03cca31497b884610944bd552d87420d041b5552587260e644d689e517cf0d045f3548f87ce523aa8ec421084a277c6e98a16a1c7108421290e2aa2312bc4aa49c59916061c4e289eaaa1b57cc37c5507884210940c38185134953fe3cd8421084a1bd426794fb8d9a269224ac0e70929272e21084251382374c4e54f438842109436586cd1e8553ce1ec83db047e1dd42094c5f8cc6317aa68c421084a5a24b688a3b1ba62792a3ac58328ea09ac4b354cb8f3e1e6452d54c7932e16ec4fc4105820a12d2a58c3f307f20ea44e7548b949629244fc546394363b8c4e7541781ea255aa02c58b132d) (q (ReplayFast.packedGroup 6 0x169c357899d084a108c01289ff149229440eb8f010b1a1cbc27e84f10052006443793b1224521be4ce80270842108c3a98a23148e3b8cb9384af13b2259407883f904c214b44c195071169216e012942913e11da6758872f0b4e15742c387690d5e13c427e8a5b10b6260c0bd91230aa5216ea7d8421084a09aca8385a9119a1fdc45881af0a220e644d247698b0e1cbc38a85d90b921b0c2d38421084610943b492ff0936216c43785330a0e1104a8e8a231436131c4b9486f82c2109420f81a110de405c0e58b85084a3c2c955486f8842109497f805f02564d6242dc5d90b921b0c2128769083e108caea913e8ed316042c3872f0e2a17642e486c30b4e13cc3b4886f0986216a3b4c41f0842108c24d95d522511cbe39787690b021da439787150bb2172436185a7083e108421289270d5e29444a292bd0936154a4a2c6af0aba1084211842509ea130c52384410462567c51149278bb21724361841f084a4b84397876908461084a19886f0986169c2c3885b90b63b64493485b8b4e216c493ca232a3a285c50d84c70a4e25ca42dc4210846109442d486f8842108c2128a191db2216e22097648ed33ac4397c7150bb2172436185a7083e108421184250e5e1da442d886f0d5e26749f6856725b64afc261849b148e1104511486f883e109497392e10a6e26542b893ec90b717642e486c3004a169c20f89ff13ee1abc2b292e68ed317642e486c3004a169c20f8421084610945248c7113fe27c435794328e5f17642e486c3004a169c014841f0032108c212872f25c21abc4ff899d1492163429681811306059c88c472f8bb217243618025083e108421184250e5e50cc3b488298b1a29244f888039db227ea3b4c41f0bb21724361872f08461084a1980250b4e00a400c85790ea6200c26189950a5a06043b4897a9007107c2ec80290b92175c2e88019132614b40c089770ed3059c89047538842108c21285070882148ca8e8a23131e5bec4b9472f8e2a17642e486c3004a169c01480190842108c21286af09ea27fc5248a510b1a130c52384410a46288c0c0959e8e2b17642e486c3004a169c014841f0032108c212872f258e4b3c35784ed09ea27fc38a9115149229442618a470462564c2c64231884210946e989ed0b0e05ec52d8983046209aca83839929751cbe2ec85c90d86108c3978753084a4c44275871509e644c410e841f0921131e36684c68e5f1d4c2ec85c90d86169c2108423084a1abc27b84f109fa1c54978912d0b0e1cbc0bd8a5b1c4e260c29988710a0e374c11887b913da23349ec8f5e8ea717642e486c30052006421184250ea6200c27b84f109fa1c543b4912c90071d4c2ec85c90d8600a400c8423084a4c4427584f30e2a44c43b4d3b10b191d4e2ec85c90d8600942d38029083e00642108423084a29244ff898b0d5e15c498a93110af213cc4fc913104ca06040e1852708ce27d430586cb28f51cbe211842509e2420a38ac41f08461094964930f09e24c5232dc41f0846109496284f1260d18f6394946689931b341cb86f48413108421289f51ba6276a09fd30d0e924a5a012c02512a600942d382090f2a04fc4c88f4309920ec41f2852d12ce0e6c1348f4f2d4113260148019276214b409f89910bb2172426486c30b4e107c2128967140626241cc8b8507662612012cef7027e169c104899713220bc41d48025078e175c18283b10d5e17642e484c90d8600a420f8019084a18f490391ff09e643546ac81808c7b04fc2d38209132e264417883b10d5e3c6c38d85d90b92132436183c70052107c00c8421084a35640c0853328ea374c1e483510e5e48aa263c3992d990f3e3568a1e85e31c6c1388e66841304fc26485a70842109451c899d0412374c523895314b64e1c7698a508413132409f899d04120a0652d952714bd082626489ed027e267410485a729f628e41fa85910f360bc452881db0abe4e1c5238231119222dc46b94f10a820f3c5118ee305010f3e263863d0abe4e1c5238231119a24444a28415083e1084331865f093e27641d4839729fe13c49df92c085e3132409f8ed313390a0617889d8846316a413585271305082621184250e2a1c847098a50827f17642e484c90d860f1c2d38029004a175c211842503aa04fc51c82810462296c3cd82652936232446588d30ffa21b432d87150e4229442ad82490ed20ea41d8830510060d441e782092dc605844c187531c090f3e20f8425079e0f348f191e709e24792401c13f09921da41d885a70462296c132879b14720a04a4d88c911a621b432d8715084610943908a510ab608fc5d447698b4e132409f823114b609943cd8a390502526c46488d310da196c38a8423084a1c84528855b11961ff41f191d310de52444c1839302c2516c3a9c09d137d196e429879b0b2253ec0ea83f511ae0bc44ec83a907c621bc1cb83d5072627b4176958f137d0bc633185528463169c1fa84c9027e28e414081d50842109432d82f10ed21e7452f83a907623b6478089d9144615e407e8a510462291c6e9852313da260c1cc950704be059ca6d423184620634a8389ed1cee260a32dc423084a1c54390965d14a10bc6264813f05e2154e9c68a2285e3169c264813f14720a04a7d8a5f1e0215e452882f12ad22762178c59703aa0fd421084250cc603f43b988db10c6) (ReplayFast.packedGroup 6 0x169c357879503b211042cb84950bb2172436180250842108c21289f92962490c5248a4b2f2a4bf448e948b093e4c32118c423083e08c42ae848c846308c41ce843888db108c212937e88731cbc2d386af0f2a07642208597004a108c21289f92962490c5248a4b0e321d44491891d1222522cb5086630726273c1d483970736279c4be89af06820acca3f42318e5e169c357879503b211042cb84950bb21724361842108461cfc118839d2962490c4f3843912fa0e64b50890d261a4bf424f948a88730764012843907620fa44cb80ef27cd10e60ec8425084600944fc8a491496169c92194b10f2a11042cb872f08060ea44e7866311b622cc4e283cf8a4e28fa1cec51f10dd08c621084251ba621bc21084251ba61cbc2d386af03b212542ec85c90d86009421189f9147e2924af18a4a83b3108421285a103b2374c11883cf074a14ca118c39d0752108421285a7092a1cbc21c856b1eca233448882310f3617642e486c3004a107c37996a10c160e6c236871912f64b64990846709e6070c89c446d8b4e0e741d48439092a1cbc2b58f65119a24443cd82310de60fcc46588f9119211042cb874f11ae197432f8ea4873b169c3cd84950e5e10e42b58f65119a244411885d90b921b0c2d081d908da0e4c1e786f30c160e741cd8403004a128c5f38acd12dd128ea4b89a30682247a236c421084a07646e985a7092a1cbc21c856b1eca233448882310b425a8426783cf074626aa1cec1d90b4e125439784390ad63d9446689110b420ec41ce96a107420f3a1cec1d9004a0e4c1ce94971412268a1cec5a103b20e4c1e783b1084210946e9839d0d4214ca1e7c421084a374c01285a70d8a1b2c4fa83412a0214ca1cec421084a07646e983730b420f3c749839c879f169c3cd84950e5e10e42b58f650462110424c83cf03b20dcc4648893105a233c2cb85d90b921b0c2118425109a4d4443e846d149214ec4e188db01fa555c25187192c960ac418f453b884a0fe47a689cd0986272a236c02513f507662d384950e5e10e42b58f65119a244401281d913b61b3426396a112de0e5c9da41d98b4e125439784390ad63d944668911119e1e6c2208597004a07641fb86cd098e5a841c9839707520ec423688db0e3258044bd446d8cc61ab4456896a83b310942118a490b4e125439784390ad63d9446588f904621e6c4f287190ea207641d483e9131211ae0778f1283b317642e486c30462169c3cd84390e5e12542b58f650e32232444988cd1156233c46984410b2e008420a85d1084210944b882cb1382198c07e95570946236c236846b0d8a1b2c36386c913c6149c28e896d030609ac402853d03b213fc28191df007e1fd221cc2310b4e12543978425084600944ff8a4914a2157c7b288cd122253fc2ec85c90d86108421c89ed1ba6578c523443987320e5c4c183b1077e26fa118c5a70f36168422085970e5e1254012841f0842108c21286af0d5627fca7d8a4914a2157c7b288cd119e22c432d846b087227b41fb89c5148e08c4278853b2576127c46d4231884a108c01289ff1492110439784950bb2172436185a7263a27ac2c68231224510e6212842313fe292452884150842374c1a08a4709864bd428892390872062440644418ea61cbc24a85d90b921b0c012841f084610942a992d9264213ac27993272b4211044f88a492baa1632220c4210846109425784ad0882092c12887810a66156c0e181c52e8a16322a9c72f0b4e1abc2a947538e5e169c2108423084a21bc220875304f2161c42d486f8a5a1cbc24a80250b4e00a400c8423084a21bc35789ff148e260c524895314a20604b88899c90df1cbc24a85d90b921b0c014841f0032109496c932109e613acad093270b0e0602397c72f1007277450a472f94721094211802513e6292451485930e5e108c24a841f10064b1440184950b4e28e42128423004a27cc5248a29145e15847b288c90e32164c3ca89430e2a235c32f865d127a105443784950bb2172436184232619200e51785a7092a28e42128423004a27cc5248a290ac23d942c9879511921c644a1871511ae197c32e85d90b921b0c210849f10064bf42d3893d082a21be3548829901e4ef2401c41f08424aea38ac3f307f24d1224ac025083e108c212871513e629244018a2f13ba285425b882912ae163424a48298846107c25b8ee912ad200e38a8a39004e1cbe4a98991084a108c01289f3149228a40eb85690e32169c3ca8943083e108429689751d8e097c3978a150ed227241d483e9073655647a3476987f2317a397c25f1d8e10842118ee3095e272407883f912091c562ec85c90d86169c38a872f0ed23c04437882909e6200c2bc88b509361d4c29689270f2a154a493c5d90b921b0c01285a70842108c4938a1913ee25ecb9395652a4a5342493c029003206042ec85c90d8600942d385d70ba2130c52389f5132625dcb7b96fb076254b44f148b589e600a400c8421276244a2401c72f105213cc4378f010ed21c542ec85c90d8600942d38029083e00642108423084a1634524898b13f2200c4f8849b225206040e1852708ce27d430586cb28f920a64378f010ed21c542ec85c90d8600942108423084a4bfc24d88290e5e21bc2ec85c90d861c543b4852d084a00a400c8181227e00fc2d0842125fe126c683486f8ed2))) (q (ReplayFast.packedGroup 6 0x14ac50d427b929a03f44aa4239aaea12d2082c9d912ca03f40828a228463088c1c9934313aa03f450f8105aaea0412111c9c101e603f44a78f2113bd076636d838e831b1e5ca4d418b872606261d8816598ea00962d38165004a0e6c11c4025884a108c0128a49031205940c6826b0b4e1e6c2c881a104620764210822313223d0c4ca818b0b52233448886f90c1614cc6e98989030a55b44b18984844726040ec420984d61e6c3668185166100960c48165031a09ac2d3879b034208c40ec8025084210944f9898b04f615ec2c589f70abe16a446687f7122209fc0d781610a66141c11182090a3a1b343bb877f0eba1bd213fc16503b2169c1c9839b1ead06262d3818d0f3605940ec8025031227cca3b857b119a27dc458827b2c5a0e6459e820884f705940128185030e08220c4c425084629242d3816504fe0e6c13d85a702ca0e6c1f981f1031a1e6c5148ec703125bd446682810fee255cae2831f80f25c2a13fc425084629242d3818d0f3605941d4823904f61c545148ec713925bd407980fd131909ee2d3818d0f3605940d08231083e10842129477119a2444b1681b3030601e4299851d0d8a543211cc1d92ae20ec20c6c1650462076401285a7145e27e4a5892b10af6292c0c6895f04ce518c11c83b10f4e09ec06d83930732104c4f3823f2a6d09ee11889d703b108e6118818d12be518c0b2826703b215ec52592b10b4e52c4517839b13ae036e2c980da831b08c40ec857b1496164c0b292b1296200944fc8a2f0b4e3c84a168a1b132e097c0b381d7031a0e6ca6d80fd0df6273a0c6c23103b215ec525802513f250b44cb81d702ca28bc0b3825f1e42286c2c992b129620ea41d889cf0f4e09fc07e84130726536a0b2ca0d03b226040ec857b046205940c58a291322158c517418b8316157c2b689948317265c2b38a4a82cb07642bd82310b4e05940c4818b2962490c4be895f132e292ca31831f03ae09842c9823913ce27140c68cae84730e9411889af0462076401289f90fce09ec159851283171e6c2d4947704de25220c4c2310b4e28a44c88979145d05960ec857b0462169c0b28189031608e438a8a2912ae26444ba8a2f050231544f0827b076226a41d287e705660cbc4e4427b84f60eac207428181e21d8a11cc18b02ca0624466891103b215ec11880250b4e130c525897b0f3608e43538cb7076226b404e83b917ce2794b30860b2e1908e62d3823103b215ec525879b0d96233448886f30c1607642bd802512f6107c2108280831705940c488cd1222009411c852708da062c51242398b4e08c418f879b03b2176401485c90bae174400c8421084a0cfa0c5c5a704620c7c3cd81650312232c3fe88cd1222076429389591326075c0c5823902c232dc1d889ab013a0ee4a2d95370992278a11cc231063e09bc46587fd1489062e13784f5148906260ec857b004a27cc4fb896f0986149c4fa416591961ff446488b7119a22c40ec857b04621cdc01285a7082a10940b289f3127627e44c589f712a225bc3cd826503ae12a4293853f0ed61c7438f89f50a1e14440c4818b047210e427e8207019a4e4479789a3053e46ba11cc9111156169c20a839c82cb2334488823103b2169c2ec80290b92175c2e880190842109411c831f0f36059419fc9772ac606046e9833f0dea0e4cbd587d8867f25d4353833f188e0f14a7c897e867f0764394841f084a2e143ec87a70eb505962d3823104720c7c3cd88cb0ffa232445b88cd03b2009420f84250a4e2564512846d132609bc0eb84a90ed61c7438f81650d4e32dc1d889ab07722f9c4f1839724f229120b2c93f144a244445581d9004a169c20a8421084a1bcc37a850309fe059401f842d196e21c41d8813b101e0e5c19f85f313c60d04916431f879e25f211cc8c9116e233448888ab116207642bd82310b4e1054365850f0a22063411c8a2f128225f44cb8a4b13ce24cc254863f0eca1c7418f839d8de6140c27f85f3007e518218fc1d90e521a9c1d297010eee1d6a11cc1d90af608e44138a4c8503119c04e89ac847308e414088cd1162169c36585110466232445b853f087213f43cd818b031a143c28389110462107c2108533073a1be4305831f0386119a1cec5a70dde08c42128533073a11940e1913c873b1094b27839d201a00d4500439d884a126c1ce935912960a7c7d7439d83b21084211839d1db212bc4f4824b2a6d10e635385a70f3622c436585110306143c2838911115608c420f842108461094280853302c227ac24d831f0df24b741c98465039a090c2578955073b3d14a7c89a6863f1a9c20f8421084a182c377846703962e12140c8c9116e233445885a70d96144411985410e3a107c212895705024b4425b88028503076439b87c28473232445b88cd1162169c36585110466150438e853f0c7e1e6c2878911082a1bcc2f98239127a20a40ec8737082a107c21293bf25bd08e62d386cb119a24443cd86f5072622c428786f30be6232445b85110466150438e876d0a7e18fc0c68239105a22ac0ec84150a0613fc01f842d10e2203c144828b12720c7c49b87e7056624d206dc16701b508c62d281d984620a040ec886f14b50a061188281133a076452d84410e5e12542ec85c90d8600a420f80190a46260c0c081672b42448a140c1d9050208c61ce82310e5e) (q (ReplayFast.packedGroup 6 0x4ac75a485bad2a110a427c6632bd12136af88489149120be3c387790e2520b6143953890574db475e44cb8986132a114c229075120a604e978a80330064ae846178032185a413c0192b55207e00c8cee901b0064646480780322b3a28dc0190a3507ae00c81ea90070064bbe41df8032077a3fac0192f0d1b5e00c86d68fcf0064bc947d9803254223e5c0192eed1efe00c96e08bf300642fc47ad80322aea3c2c0192db91da600c89068ecb006458e4763803238ba3aec0191c591d4e00c95d28e9f00649f1473b8032507a397c01913791c7e00c94808e3b00649c1471580324faa0c8c0190321063e00c818e833700640cd40878032021a015c0190055177e00c85de8df724c43a387e10fca23ac47b86b70b7a4f22368c29505220e9c9b546cf82861a2c406443988721242126c24d26e9140613285008d93099463e46c781725c8225ac5db09690d362ed834c8d5b1e7ca6046a18d3e2e1a115c27104551a0e2cc884e8cbf06543c2465d83ce230a32dc79f2ed118fe0138db48bb3009c76745d7804e34d22e8c0271e6517260138f2c8b4f009c73745a5804e3a1a2bec0271c9915ee0138df28aa7009c6b8453f804e3ce229ec0271e1d14ee0138f268a27009c79e4511804e3bca287c019081e5262281c3f71e3914063cb957a89ff097c3df44cf87363d2a25ac6df2e2512a63cc961889470e6c7b4449f8d2e38ca116c79b04590d3636f834c892b097c39d446d872a3be2220d49d27b510e624b858109051096786842387320c2446644218f4a54ea20fc0271d4d076e366818507f2164c0ed823d1e3a212418d837a845308a4495441581de35da207c28f05260c2a1e7c3d9047e3d041ed43b1852a0a4ca4243ab8efe1ddc85f83dc867f0064656410180320402184c6cd030a1fdc4238911035e54d437a81612bb90a0601a83750f960ac213fc5ff05ae512211cc05f0bee207a0ecc5b7276506263d48a5482cb159c2b8856d19e1036e132826304c22aba014cbef16b22f64aa68bf4804b1ea4a564021a9fa092c4964019805253e401285310a5600a4529897f003208e44b080db13d200a4010802526861e7c7718f452a8a01e4bc540198052026c00c402984fe009200cc28112fe00942958a5304d6059406d8f35146a0084014841f0032108421284670e0e1c4493c8b85035e06043fb8a0f119a55dc52f40db804a0e9c06d833f1369036e19f8309004a108420f80db28a23b8206dc0250f520cfc0c483f3061200842108423084a33ecbc88629292e1a0c0ec878103060924128855b12d2269c4cf89a9135a09a4a1380fd01b6261219fc025067e026cbc5433f861253e44bf8421084a374c52181870312100c012802112c20cfc03c852b14a61e7ca8d8ca51e890ea636a89c4873b09cc7734319860e0baa010c319004a14c4010433faf160092010c0250c5e008433f897e863300844b483098a620092010ca0d00410a06012841f08423b8213fc9b504f718a433f42318936466a0b2c525004904163d0951680430084082839302ca0ec4012852b0a4a5e2c4d189ab135226bc8e9857d130a3b4c4d64021804a06841c9945108ca008436d822304620ec43d697ab1ea61c4a118d4f92685008623281a128a200941c9827b0462008213dc1a128a200941ca823987820ec2010d451004217441658d4305c5088e159831883170a7c170410583160e5408289a10446253c11c832f138108e60128231ac4a27a2111c18b072a04141c989a10462268401280210ba20b2c4f4862b2d89041611180250db604140c58269072a0fcc212842314920e4c2108ec12e02060c128823904f6532caba84b512aa509c50c8a1b2dea263a13dc39304fe3c8413d8a1484ff009476082510842108ca88427b804a0e4c36d87ab1d82060cb808425084629242108dd314760fcc7908a192a3a288cb4f898f1bba075c9ca4239804a0e4c0c58105044608e42958025084a108c524827f04f6257213fc02506824dac15982ab1d82092436d970104fe25944a6895f0ac2198ca4988c9105a2acc1ec427f804a1b6cb8094cb06824dac15982ab1d8209440c18425084629242108dd3147609a41f983c704fe28fc4e7894114b6198c38c9427132e355c0eb880710121da445c882f0d9e1b4441593de84ff009436d9701299609a42128423149209fca4d855d1d62355a13fc02506823b040c18269119a1fdc14f955f06d21c1c0b096df05d508e6012839306823b041248403078e24b42514223804a0e4c1118ec10682092449642238446062c1ca8403078e0e4c2518239065e272a11cc02506821b6cb8084250846292411c94cb04fe5b6446688ab065e27344ec8561053e557c1b481610d4e2724261850284ff044c2018512847314ac012422383160e4c11180250842108c760825104720cbc4e34223804a3b8c13f410583160e541c98025020a3b8c11180f513be09fe4d382b306824daa111c18b072a009411189a1129e09ee317896284630bd4184422383160e540828393004a5e44012834126d60acc4da41058726009411186db04625c04082423181e2108421180f301ea08e44e34105804a088c212823501e2108c5248393020a08c476e827b04fe0a0407e89a70c56258a140c9cd13961584a4988c9116e52fc4e4427f804a09fc593899e84ff03c476e802501fa) (ReplayFast.packedGroup 6 0x13c4b94416d8106343c0b6806108b637a402f824f1b22512c22f81a11bc637d401a8225001216642cd85e91ab608742c68e0b0e6e24fc9c8424f810a0e4c6d7416d810a0e4c12a85990b3a091c12780ad8106343c04285390c1608940048161000e356c2458de31a1a24d43778e10810b020c056816d1bc6117c03084551bd202146ad876f1a1d05b60428083015a356c687816d0df21ba4388870b000e384449d84fd2e511be604180ad02da2adc6c884270b3216747498956815b1be4b7280ac8bd3048c9ac40ad8df200cc0b680ad12aa01842e08539038a17a24aac71108be2adc6d540ad8df202140b680ad1ad6117c22a80611ade104e7259400815b02b477284551e12104c79d40ad806616642ce93a710321fbc3f1895503e2035c006816b034214cc3748711015925569d3881311c2255422f895f80c214e43084955844a00242cc859b168625524aed6bb1c8a4ffc7684955a74e20544788d8729b2391431c96bb1d911be604282250012341437c8d25090a34c46488d4a8df31be44aa95128df30214682816d1a12001c0e287112895021637c80851a6d255627e84f31a9e590c69d40858df20894004848b02da020c4aa80610a7202147688df500825004aa788190dd21f549e7944a92af378ca358dfb2c862d2c70894a11ba92556112800909163b443888ab71b6e253c0d0944a929f51ac794964316963cfca508e708df31be448a80831bde0894004848b122a593c7644915844a122400446f9844a002424586f900c22454b278904922b14e40418d0f1c6e378a482c5391b4e349237cc2250012122c041845b0df234946f189431d851be604186f92c9e343a37cc08302da2bc4095871108b6182c11285990b3a167cb278de900be126c55c8abd15821b2c3cd86f9122a4d64467826b293522360418d0f1a4a01044ae48518d220cf2378c5c70c610dde6fd96571b2107d6019954e82db0ddc68c80831bb21bc4741816d0de23a0c0b0893127ca3a620b6c16100c207d40b646f1844a002422a848b1d0a3a246b0841382464f521bbc0831bb2346401985990b3a367c1bb853303421bc474184131d321f4c22d8e852cf21f3c4098c3c8fa75dbc3c1c95728011bc6112800908be2552209c2250012595c7468689006616642cd84f108562414afc887b0e6e36643eb858d00be08744a7807e86ef367cb2b8e8d00661ba41bb870708be3a64741868918810dde01980ad80c214e4aa7408392be09542cc859d048e02b4041824f839a14ca041c0ad0106089400487830ef616642cd944b02f63992056c0ad0ef6257c11280090f12020c3c1871308be16642cd875b0b1a087424896bb061d03de6a78d3b09e23492056c0830ef61e0c3ad822500121664123824f0b3602b2041c08300c2257c1b28930815b56b42c6408392be182c0578d1103ea089400496430f1a09643bd824712c2020c7468e83091635844468e888107091c12a895f0c1634440e680af015a258404280312c8606ac04187cd26a237941ba80f706b639ca07bc60b015e051420e81ab015a021401882890a7208943bd8599048e020c3e687d30fae4d443db87ed10a223a46f28d4501ee05ac85e861306ee0e5c0e986f1273e104c58f496192be182c0578d1103ea02b41448539044a0024b218d251a76121420e8d311a9618e4308835b11be596468b41f5848e09540e685392c8616642ce803f12c234ec27981f50a65258601f824704aa073429c85990b3a021429986e90c26239c3ea8879010610bc0d584f31d19257e1b0822500121e0c3bd85990b36257c3ad80ef0b19257e123835f049e087c1b08225192600224aecd25294e353a4acc41708323b0a4abd3d312ad07d637481f492af00cc02e808292ab001c2458d6092a70dd41ad8e6892a304ec59d494f9ac2048c744494d8bfe28424a5d3d1058d250e02f8942926714e4499416f807e05ba4a4c03f2969251638894ee928704ac99c49419d925aec722493b8d121a2c49d8dfa927f18e431d8def2d76374249ec6b70b7a4d7a49dcb4b1ba924e640d8c3c926f187c2ef42258f0608943bd855d0ebd24d6030976f2b5e23f2112c225126e24d466b49378b32166c0b289370abe15945cf49378b3616640b28b9b0ad62e6249ac2250b32166c49a8b8b171924d62cc859b0ade15a46674933807a553a498c255048e1c1ca258465039924b634386890d16511c73942258aba091c127822492570584003408580ba017c04249278d121a2c76a8b4b1cd1128e134846d2e320614155860b2b76128a491cb0f15c60f9457243ab8e76209a11dc3a107562a7c1c687750475247e35f86b90bbd24763d185f90d0124361978bb2920f1a2c3a4863b0d6e23fc9b2813b186913560a284f309a924160208b12873f13dc3a3839e8f571eaca3948ad8ad222b2311cd8726a6592a247c58101be1204247461b8c46186c2ef473383da1cccb6341838ada15ac5ad8bff0b16060cbba458984e6516c10f4183af5a060c2c48bf883071af40bd8bfd15ee0d8ca038bdb04e21e7c0b086a72d6a2f0c1cd967519522fdc48386f50d8a24143fb81af03060d741c64905a80e2f6c4668904920f501c5ed8915119e24165a48bec91af043401548c384de29d245ac2fd1bb6177a1f0c3e104b60c84a5e48b3a98650f2456c1d7290e504ca0a486f80be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27763968731100d160e377839918ae31745b78583186d11f623e882293b71b3451e495985ca256417549d9931e03da003c341000d275e1d3891f0e25275603782c892db006c4b649cf881e100407b832d131e181416449cd874a5402387c70f266d272e27c868c93931a3427e932e938f057c015496d802625b2370ccc10dc2177a4e2c18f2c15270e53c8aad158a553456448c384de230c3b58e2084af30fc12b8c9689bb137429949c184d629a24dfc44108cd26f639885de936b4cb43779328935f146cb6d49ad8baa1bf24d5c5452d7126a6b5c857f092d269e27984fd2125269625d89a384b250e24d0d02d207613c481a499fae5614ca4ced45f091926666fc8490932f321459a8395189526564ca84f909f649b24cad26709fa49f24c9c4f721f1264687c927d09ea49da4c7c6e30dbe177a2acc51b03d615624c6c64901ed0c0e18185de8e1f13f427d92e48e031c0438780f684af0e6458f41cd8486094437f81cc848b103c38a89708273091412b8138931702f4088498984e6087a4c3ce3f19063aca4c2cb3302e51b5e36b8712930706dc0df80ae9303565c82f497f88161034121954892fb470c7e5925724a201740958e9684eb3b6c13a497b83aa1b224bac97520c504164b8877f020925de2fa89648f97103c3d187cb0eb525d609281211fc925ce6e58e3506d525c635e896f8f421d6a4b6c01d100525ae73088fc84371dfc3ba8712842b086c10a80ae92d304ac7d34967a32245ec275918e92cb00fc728419f833e02ba4b1c5f523910d3e1a785de92c30d241b4495f8be639424aec3171cd525664aa846692af45b424d916a92ab0e8c9cc495380ba17d46a341b98372071c057494f9c560f7a4a0c91f105d24fe24d935d085924ee0ef80ae926b0544015493380ce5622498c3fd068e02dc015492d83d6155a09bc24504ae04da495c7770f0e1a02494c155033d249e70c956b194124566408395189124163a6874b265922f61f8885f0fc122be2de863309ae14d4241488f824a22ba446c6670d01216e3c8970890430cbc5d8480b806e3aa406a45518c92120a126c55104991f4e3a686588f8f18ec44747c5a4e2495c3a692728f5b469c8d1874d22dd1e461a983128f1b07a43c4c1e500551e0e01793aa8ef706540af474f8486542a37fc17702fa143a11dc34104751bf6a2f849086030c040f4952e815b15c405646f980e601bc057469d8d12135234dc4fd296622f2346c68d0d3644fc27b91188d3713ac27691208d1b44ec8a2467b821e4fc2307c0c1015d160e38d83e70b050f861d187ac800f001c1f045e9800e55f22e9c0071c1d17060038e5e8b3f001c536459d800e1bfa2cdc0071cb11666003869c8a73001c5bc40b7800e02da25dc0070d3511d6003979686ef001c9a04289800e2ce212dc0070e9d096600395c084ab001caaa424f800e503a123c00712510896003944482db001c37e4133800e4dca07bc0070f2102be003825a815b1e54b08408382ce5ad2032c26307c612eca484061801a001406940098b6e11d2003c16d001202b4003400982da019404180091aaa2a4c05686e900c202bc29c97311ab50026056891502da04cc03284170106089400485c1015e0874123968102a2093c6f783771c163754348845d01ee37a2127d64f00c9091e0b685c10386020a0b6c065007e10b4056887311c2257a099c06502da1ba41238f292c86595c5a58f3f026636da123c16d0dd2020c23280610a72117477a80652cfa184c6fa88e7015e21e4714416d80ca020c2cc859d152636dc749894e814f01ac16b94e4810b0fa4a644065810a3b440328eeb124e020c22e89591d86029c7648ee501ef18e424d80830f1a1dec2cf846500c219ec29c8a1d1016216c3e3800b08e9029e041845d12b2019477589272d763914772863b08ca018429c8a7b1ab9019605680850106029c22e8ec300ca35ac48a8ec90f1a1dec2cf809d1da219ec24d8be8814f02140328d6b122a3b24041944b08ba02b43748ec300c25dbc29c8ed10c264da45204065810a029c0568007006e0192053c0a9014e2502032d643010a3b540a2808308ba3b0c056976f00ca174c7418289083a1edc3e288111042582415889531bc502b62328082810b1184041c0ad010a3494b278082810b03dc056808507260894004848b2896341422f892b28a903de04186e901ee1c1c030976f1a82183a07bc6e9015a02141c9877b0f12353c389845f1a4a03dcb2b8b4b1a1204ce49696f081ef02b46a78d3b01ee1a2444640ad8106593c0998033015a3bac9a4881511e220643f18ee502da2454764863926be3a7a0b6cd6b12ba1242099c0ad010a0894004848b090a115409983930342117c6cd4133810600cc9a488190faa57fc3c19679199a36546488ef0815b020c04280ad0266089400485990b3605b448a821d0b1a1cdc1238061126a2412123c0330b32167422d87070a660684b278ee51d923b0c31c96bf2cf105b604180ad02660d7424896bb2c9e391474f8ee51ad6337473441338066117c030868d0fa502b61238255010a0e4c0e680831262512c03085c10dd224ca041c0831a1e02141c982250012096412a82470b3e02b40b081ab039a255c22a848b090a37a46ad81331bde29ac6fa40ad82da1ba40418d0f1b220ddc05680610e0e117c7088de31276) (ReplayFast.packedGroup 6 0x29324c6d6d508e91916322898c947b331c24146fb89f61bea271c54509c527662bc84e2939f12bc25695b70486094453b497f813e01ac034840f078a31ec5e6477b80822ec236bc7a10dad19261ff89d8888f2efc42d42bf9d0256da044c4610ef602242238313008e1174232877b01122c3ca2c809f00ce1034187897f0eee1de4324419f87ae0406b4e835081270be415f40898ef65be4230840f0626011c0cf8089012612445d48f6081270c4c0cf8089008e5be4207846108ca024c292852b0ef601e40808ae9020a38045ce84970922196c620855d1752526ca5c8bc0935b1b6c3a946498922193430484b3142a210a09bc5cd0b8a26b207fc85b1819024e5c381370112024c230840f0ef60c4c24b8491139e533428f80ff0b5e17342ea86450c9203dc5d486e6939f118424883130ef611945c38c730112024cb7c840f08ba0aa45d4830f139e0064421877f1479273e248864d092e5724adb81032d7226ac2a5857f0a661ed428e8787139d2ea6154830f018a19344c78752971b2ea42994b878626067e23096f90922125c22e97812b6e2c3c207877b008e2e34a2c8d4305522f0c32689ab13d201a45c387870a3a067a5d4d3ad19fe374a5bec74d040a5e0a4f8cafd17522f7a421c2a914b903fe24b884301fe27c23fcd45f061d1e461ac8b13061d1dee2308c472df21dec1878791076e103c1d3852b0a4a1fe40cf8093011231ccae4849709222df406289c6833f191c3c78b0f16f25e041928677142a067c21c82848ff30c3c22e83b70ff25e0420095b718911fe609b87f918931c0424b84910a965ae2623c35f06253106575972d164130fe79a81b31eaa2e02511c03b14452ec601c803d20592df6b87852b0a4a1a8408089711331296e0f08a5a962730fcb31477b88c21dea50bc28d277d216e5e38c072b7e2bf2401c8032f011dee189835f0552011c187879108ba103c3bd849110b60224a048c7328061dd400c485b861e124432680c506260d841548791081e51646a18067142e598c11b848309661de43c08411047e216a50bc0672b6e25b45d889ab0f0e2df23bdc45d078a011c24880c50c9a285c589898f011231cc50c802b2ec21dec3fc89aa987f08dcb5c4bff958a0c324d5c4911356125a401cb79161e027c40187871e292ff64f884968de3173c3784bcf87ca2f3a5fbcbd917ea0fa45ac4be789ca0d9a5ead16f2c9e4a125e6d7810e762f0e5878b7910065e0251ec78114792e7664a8b9d168e5b4c67b4b8d808e2e34bc04b7d8f021a925b9cb7317260f945be4b8997122a0425b8b9c97833cd4ae24bbf9bd62a5a5ddc76909652ec639d832c97530e6c6064b9bab621d8a5c6d459296d2e2eb2790ac857f0afc2ef4b87931e13a25bcc01728992db66e3860708812d5641c93572c95020e12f80829697017471844cb8f3a132a104c39904112d0e3ca8b428d3700fc34d44c98f3a132219fc3b1067d209eb078826903f171440f475d881e1d7238ec40f0e392ab63968aac860309949ee4107820e0c02395c79b28ed1976395865c8e43025c047840f00550896155822483b71c840ed4b4984be32ca3b8c0350ee1266e20d8f2e87f30fe44cd4b4387325bba59ec3f719c92ce60f2978e9667159c7554b3187ce56723a9d6c30ea52c9e20785f8963b12c46e346cf87921b3a589c40f078a263c1e28b0f081e011ca2c8a1714312c3e00a93e895e302e4b37802b069f07941a74aed8c7628fa571cdcb05fa56424f2c40f13c92b3e3d8942e958b598c2484abd957a2f62560d2a9250a13f48834abd951e0cbc5d74abba4c643d427e9274942b28542484a558d32295255cc38d2d8606424fec9fd05220e22329cb6d0ca5272e27789cb25c11f668b2951324c515563ca855489d35b0c3ec425789d2095a55bcbf317822f621a7c40f069e0f7a559c159015d2ab61a483da95275be4b854a6d9cfe556c9dd4a6b94da29aa53acbcd17760e5c5e94a6daed60fa41f18bd494d72d945aa8b5694c30d1c1ec4a5f98162bec5f78bdd2da62d7a1a7c2fd069e0f7252ed6631802517a4f2c71f13c9296e060830493934cbc4e4948d0d1917060cd851500ed096612c85c08dc31b8407b450187ce140252bc7a30ebd295634b815e94a719b43014a518c42177a527c7492029293639380f6949705e40bf802a94933e94523d64f1fbd291627e84f5250d290e0be8177005529067fb8b3b1f8128feba58654947b585c22e86088cd3199c3348940844b24841124a3b88363c5a51cd5db16b128dea938532818f09240638190946b0f147214a2f908e552a514c1330301067e127819e939b0d044e64a258ada15ac5b24a23807e4092510cbbf072e2f5a50fc3430ef528765b18b53072e2d5a50dc55f173528661c783530721285e0c8818f0789170e2e185cf0d852856241854d092d284606181eb0905283e24d84bd1b0a597a506d46d16751ea624d8e071b0a12f230bc7a90c2e581433e87130cce247a503d2b7251a443ca50921c94032f2c5f18397182127fe4918aec93fb263c1c649fb830a5904ae649f988ca1d3a4fbc2510d0a0cb24fac2692e3127ce4cc849693e315e4a7b49ed89b22b9a4f5c491092e27a62bc96b893cf263c1c849e58c9e177a4f0c9e105c1278e3cd879519ed27862ff83768f0b05f43c249df86460b82372c6e507c1)) (q (ReplayFast.packedGroup 6 0x3f2c090905a8de71e6c379460f8c1e16224a7c03f006a3e32421c7150eb50f7e31683de8f23048480a478592ea04940958f728d1f1e8c593868087bf05541ef85890d1e0a9c3c2817716461e423c2c15507be1244715840f0d1e516c3a793850f0a0c3a3c8c30f06b2103c48e8e2b0922125c062864d2cc61e44b8481ed27121ebc2c64785854e210c06280190bfa063c03b43df8d1e0554567840f01920c1c48e87851c560f7c307894f14d628745008a7503aa1b242968bc48c1f05ec30743df87be0f6c1ac945a929f05545678a6b12f91e1649594ea8d1f0c4c0aa89c5037e103c070878502aa27140bd82e1036e0584549840f123a2b3c29686190c42116c03b824b129e2654347964f1f4604ac8b249c58626103c076815501c2063c3a7945b123a116c03b89c519460dc22c4c17b0b112ace78186588c1f03a406e818f288102f605e860e94f3095455946fd8cb24f3414c4175a20e45bc9428175254115a624b8b170921065e53c8ac30ad22b220aac67f0c5205540cb87af271227ac18746c796162fb20aac62d02aa1b1c2f186fd032e1ebc2078ae91231055631686c70bc61bf40cb87af081e1a0448e871f02aa25f40cb952714d52ba64958bcd0d011b1e31081970f5e1a049e8952701da2ba4b409519029e1b1c1854ae9832e549c3d780ed15d21a02624cc4d072a321a620d5131f451bf6a088197832e1bf4207861692c717cc4b14ae7a99e49fc3a5927a94af2a6c54583e515111bf63148196871f0c3cb31834916250e2eb1c88f285ff09bc0c641978cfe18b46288197081e246430c86211c5624ac1c583450e3e177c48c838b068a0bfc37e830e85ff24641c7819905fe03b43a9442584d610924f6c12b1509065e0cb867e932b2a2c54a8e2315351a3e931812b1f991366366868e832f136418985e3061e186422d892b092e1244062945f13da14cc0cb899493db1e8cac3857f27122b9a4cac4910c9a031424b840f132a55ccbc293f108f200ac18282430b1a013ca5449958922031420789ab0a3a0a9c0cd482b90563a4226cc4d924c63f4c93988fd2c9e21d48b288f1060e4ee48f644d988b603b407080ef1256103c26c8fcd1f6e3f3c299850703364f6428e87b92e5e21c450c842c89b3116c3108619025614cc07680e101de24ac7158c511526103c0cd851d2e5e13642448a57138638d44c9c99521de264c87f4973881e27b438f44d981da24ac07084e901de38ac207848d09b21c7c2ef89e52b0e0bf44b944d98d2e1364a33858c987f18ecb4840c784a2031a5a9cb6307322d4a5edc44d0a652f361c583450e3d076621681d91ca1298e137826514c52f0e01a80411f452f061258076976b2a2ca648a94904320845ed4bb1897613825d4c66d1735253e5678a93125653ac50e8bc51402036c2b7830111961ff4a478a75081e30044a782fd0bbd193e5f0832f176d0bfe05d82ff0c9d01560768054964719b44134b1788f21632552d2512c9e457a4ffc1110265248e49189ff16460f8c58b4601954a18025cec01d14692e2e6978a98970f1984180424d849a02ba5b9c4b3021a5392422d41910892cae149816c963b0a242ef4b0f94ca2a641cd8a8a95d32c9c6a99748956754f42ef4a778bfe33b22a8c0bb0aa128d600d81ef0df1263e4c7838a82db1c0c35c8a3502da0a24323891e946b0a4c325861a94375b3ca184a19806a00fc7c549cb8c8e192c0b649c982665a024d4cb1d28b925fe02f969892e31da4256493382ca15ac50d46018c0231941f38c9e915b5cdc3c483d88a97125c248854b0aa1200e4018b731b263222261c4c31159216e21c89f2905f13f48d4480396e60fa41f18c6a8d1b1d1c947467597165c52240c481005519c68d084f1235117a62f4906d040640b2300caa5170517a610281ff2235111e4d4849084bb19dc3004131889204c20edc4b128b905561838aac80cf1194033409f91e24eda044c1eb0ab501a65958a6e80cf05540348c6d00d2019cb7c840f0112010c5e19781105e19d4338891e80cf0224021809f00d2076c295852513920e9c1c996f900ce01e45f88bc32f022bf43c0832705ea25c45ce8c770cb630fa0edc089008601ac073809e82ab039c044406988c201a208ecadd19ee12dc66240698112039c03440ff805601b60aa8ab280d317a40448043013e019c035806900da01e4a0596f901fe103460687770ef20e3c259844681ff0224021809f00d6019c2f496f9281601b403c8393074203fc1b08353060e0f3c1938c0d0d1a5bb440184b308f21de4208825d10b61d844f18a9715fa2f1c5da8c0317a204740ed480380f2111a346c0890086027cb7c893281ff0224021809f0bd20e845878b7900ce5be4a05806d00f225fc18596ed01fe1a3411f8803177d25fe0448043013e24ce03c848912662efc07f496d891a12cc7294803ab6e12cc33986c710062972346c3fb00ce01a403680af08221de44b684b3033e2c4a2f4c68d01125be4bc08401289e010c10882170bd1200e1ab85ea8d1b0224021809f00ce01ac0348b790d1a200c1c796f92f020c9c18382f506e20d9c34c8a348d1b0224021809f00d601a41e288030d1a2864b7c83570bd625fa4e4c0ef0111200e04480430f0e58145e1468d8112010c33f880284b3272434684fb1395093612682588e271e843894a4d8f4e) (q (ReplayFast.packedGroup 6 0x2f445a88a630e9a5a9a6cac3071b220dac14f8d991b2a3f226ccc28f28b201ac0708a429b2b487c90a84051b2a04ac91f4d9595165094bd594f30da936464eb8fc91b223654915921f20b2493c22a9231247e048c3d48b7d246e12149244d9586be43ac90f8d9120b207fc4eb8fc911fa21ec3f28e1f247d364691f924f060e479c31d89d71f920d7c87580311b0248ac4eb8fc902563644926830723ce115c9188a0f1b27121c91b4d9193ae3f24305923f0cfe3616095829f1ae32b2454b4d6f9c6e16dc6c049d785b2325a161c2d913ae0b0a6b5c2d92e15343621688fd1a19358601f803b20753576054937d2ab6550a6adc1f30e41355e14f80668c4b0c84185461d881e1e8430e862510850d4601582b906a127be3bb89ee8feb103c3fa4b1d8eae1d5435e82890c61162e7ac80ef2f5a0d942c54a1f8eae1d5423a8b1c8dcf1b9c2708a1e9a6b0b6c69a4d558a3202ba6a9c2e300cd353e01c963d274d352eb1b955b1b0d351e7e38fbf0e923f226a1c689001a000c2788e750855272610e89c893bb025428746d193ba1b424c2c68b028626124b7c26b2ade06ba3fac7f512dd0bce31d82f294471dec511459f850a167a51cce1d107928065008a389a831e8c715875a9a772a4c1c9840518a22a2a69bc6af2d8255da69ac2d105ba05522c5c58b044d2b5e1258ad6884b1e6c21246cfa5da4b3488f922923fa106c32086ce938f1ddc6ff427589161d82072c0e504e908c611891928ed71dacb5049a38d5e132a083c1070055113e2338533133e113c4e345198a32268a698c1ff20e134be29b86229a4b1ca43d2875a8ac7158c5b14b99973213e427d928e96730d1c59c4d1981525ea25a0cb41275927864f082ea9a2f152424648a7914e4e7258fd25924be13c49284afb852201d40154769acda3bb43b4478b8f161472556d379155a177a4e0c0af00da067a115c22b13812abe1158b1f04ce2aba56bc25102be04224f1c9e315ad298e531959b15f52f062ad8bc10111344617e830a963f08ac4e08b1e8b5b1e5c2d64d0fa11e44dc0ff92a69a1b00ec7b54c7fa5464c9c992923b120e480258cc2b32b4d2b9663f8ab0938309bc4e04329952a15ac54d41c1a956275419441118382019a05ac0b50221284e5098ae4960f2c1c58c4a25aefe1ac43579740940328945008c0a9a170894165434f80460d3c1824d098d72186a683cc6d2f01341622a80769a0338d40af4cfb8b8638d41ef478987b2368c3c44cf7865e2e9a644cc890b19197632e858c93170c844c54cf19aa60dc261dc449177530166a0861293ff32ec4ff818092634bdc80791a30e0a4c8a368c6d11261245661d891496bf1cb41ee419f8182067a4d6c3a713592bc6086957891af168446b4a4d87f6293240fc40f103d2b2604d970a93af0e8c5644935852a24d221dc419087524ce1498af0800f0ffc003430987320c222e0c0130b810066149801892631b6c4eb48b5852a24c21d8c3b111690886110893316bd158e6028563181133be33b8ced99ca11f2675c61f08ce181c1724ce981de5a0261dc39b187533962258c8c99bb10346f0840a96a72d4c5704c6fa8e231ba66bcfb11f6a13dc7d34ccd9a160b82663c14d0a3933161598f509983173c36f96ce85f70bec1754a218fb2288493a4cb3ab620af43c384e88f171ddc3c54cb1a8e21bc438e4bb795de2edc1cd8baa995f09bcafd4cad81e62cf25e7c351020e0b2a551cbcf0655298eacd8a6283ef2a8c0fb8aab07c62a0a654cb4f15d60fa45904ca5889219cc25648ad86465392160caad115a0b042ef4c538962371c6294ca18ed2208a64fc46105c91e463c8909098b70ad462d48a98ad622a23b1c2b50ec5325e0e58066849b146428b824c992b35640334c93849612cc5084ae987762ba2646c109096532260f583de990f0bdc62f447d8056042423e42fb85f60d1c3904c83ac760a6204dc09b013302640334c818256340263ec2430b6931ee09581251ee931ce1f18c6898df5aac1949780939f598c4e74c6b95aa5d04b9f87172e4a1092633d64f2169319625b8c66944b289451c4c5f8a1e0c9a62dc3230ec51bd63cd86f4988709e42c3942883b7076c233433f867e50aa61cc035007e3e123b8c00b0ee12dc661c8c4307c62dc262cc32312a903fe155892105260c8415a82f701fd25564aa8dc698a712bc256810d2e712db65b68c5298af1454a2e4c5589f213dc9bd4c538e3a173c2204b0b85660b9210fc24b0486087a56fc3290e3a0c9c3c387810a1e054462c49e38ade2b7a46bc9e30f2e33e2084c10911ad166603685988dab2c2c539421998a6316c36a8cea8427086410980ae979f571c39d4391a33213c48cf419183220e425d8c51517612f360ff909496232f345888bce989b12eca1f4beda2e6544c9444bcfa30246225e6d1b72356460a5cfd1732c9e4a2251cca3917dd1a7e6058bcf17b90f6eac2820f07b60f6434f94c2973333a48854b5f973e15945cc489f8026227a593c15b2eb92c5eb27922a962313dc27591b096172a6c1f38a8895d30ef40334acf8076410a3c5c77f0f0e1e2c3704ac9874a019a561c341139a1dfc1ed4a758c7234821efc51b0ab505561ef853102a926864d089a7934e5d6c8394a21a4c613c49374a018ae22d7a1efc3df0cfd27165108bea92fb362c58885de92eb) (ReplayFast.packedGroup 6 0x2022e6c789224211942e691490c8642d23d4c5352f511e2622f878908c23e7a3c4c97b0fa21ea43c48a9727aa0a7c85a47d18fa2039c81d47d1a2921dbc3d4c45522511e2633f878920765be47cf81210f5244843b8c7711d2d1ea622b91392df23e7c894805f0f1240ec090802f22961ea48988485228a02043e8889b0fbe23c425f8e1f0ade19623c4d6f91f3e263c85a8789226244e409589af2252283c18390d4935f19fc22b914b0f1244c431c96f91f3e28148904789a2965be47cf84870f1244824c7d6f91f3e00cc9a4881511e2452c4c793bb2261263eb278487224125ee09591388f1300d46c0863b21aa0c1c63345cd8b9a118489045cda29611948a485cd207635847138d8110e61b762db8f048b9b119433f9149060e435431d93b91b0223b49b2935126c20abc18a90c3059e019c6ac87e68ab71b744d7400990fa1ee402f849b0012110a1c6c251071a275221dc19b0f15076e146968c836b06641c44133853e01de0da8307081e01241b2807700ce0d7c15483590ab6173407782c10f12076c0998a6b12f634a421d497b8266303a3c4c04906be0d642ad80ef00ee1e2436d8cbb15711e26183835f05520d642ad80770b9a06d44f8469fa8e2228c4c742c1a6f20b0450445cd946a102c2e6824113f9156e1ac835f00ee0d940da83070f125094a058c6d2f560f3c205840d047e1dd40648c0f12f61a7c244971f0ab616324bdc97b16a627be1f38bd092f72d4c5e8897b180d1e261ac835f00ee019c1b281b5060e103c02480ef03b604cc4f7934b0f1229ac6078f61087748448f4869f24ba18ec1468fcb24a6122c244971f24a2495492c8b1f006a02c421d4a35881a33741ac87772d9d265601a8d6e80ef0d7cb0081b5060e01dc4f785e30a6232c203bc99500ed1e263c4810b03792656070840f011a290a0dac67f29f226541af8359060e01240bb81b50bfe1cbca5594e5003628d20dac99506be117c0da8154932b0a7c1af8359060e012407089950cfe28d64958ab914ee19b4a18499580ce0554129c45f0cfd04e60648d2b132a28d4129813908022b7e1fd89ee946b2654b2782ac93df0a7cbc04995959234ac20083fb2f0226541af845f12420aac64f499588c22484155845f05d125d633e978092370554bc047e795925e023c0cd131eb91a7e573925f24b61d1c92e465bacd20c1230dc2031a45182696f92ed09ea447a2fed5131f4625fc8b14139813604e22e0cd31223d167e31d93c127710ca6939905f24ae49d487a8dfd24dd0c961a28cc083b70c940ed978105520d940278adf05ea0bdc183813306be0d64147881f131e2bf4033816117e2167c0bc87e7104e0eac01587870f021a9419497812b4e2efc34f865b1d7e1704adc4329af02569c4ba8329177e2ed22cfc06714d625d44ca4325af020aa41af8359051e207c4c78f6083b75e04154835f06b20a3c40f898f03b614ac48c41dbaf020aa41b2804f15be0bd417b83070266019c1ac835f051e2fc40ed882702f2054c5358b1f08be364a0edc7870f021cec19286a502a65cbc0158d770b8258ca099c3650ec216141b2858b03b627bcbc0828f009e0d64154891b0266209c0a6972f05f228d42ef859f0bfa147430d85328b3f0a3cbc0835f0b16076c17c82a906ca013c1ac891b2e5e28d42ef89ef0ec204cc08286090b0a2f6a099c1db009e0d7c1b297811976227cb9789ef0ea61d840c0814f029a10049a583210a3a04cc2d8859e83b7013c1af83652f020a3c1ac82a9123632ec44f80672e5e27bc3a987610302053456f830f14ee4d2c13a84890a3a076a51ac723138e1d6a48dc73b2e5e571a0ded561123501de1af836502f605dc0be8ac91ab2103c29681b7037e14c40de84550cfe5e0420086ff19de2cf45218077057a28d413a848b26c62efc5009270946b19fcbc08401061e0bd451a8d9314d615fc3b04d938cfe1e1454b41bd837e06dc29382a915923564207867f2f02100437f8b3d015e290c233807516da112c40f8307142906d620781bd036a02345218b3d1a571df43c78680967b02dc05e830e8feb1a24695461d8d7a1fd408243f98c3a041207ec597030a1b341fc80fd079a2cf206bd3a710321f8c408887d007218e4054847729b2035c29a8dc2962f0b4c0334a63a49e368c6c8924d162e47042fa861111c623c4531915d00724164020922b2776364a6d1cb172382364492685f514c63c7c8ae4d9b808a070cb974b17a49e366c531915d1b22493458b8da3246248fc0928ecd20b23cdc6c94da3962e48fc6cd812b08b23f2258bca63162e45726cdca6322ba2c5c531915d1b22366c2308fc905d650049ea8815246220d46cfc333062a25526cdcd9b1b3e3f2404d8a969b3f298c8ae940127aa205491888351b32371a6cdcd910cfd366618a83329b2b017cb494d9188ca3f24531915d08b648fc4a1923094c736449158d99246236547e48a6320b21dbc22f924c9b23364453190591b2a3f240908e969b3336547e48d9114c6416491f81231d2e11549154d919b2a3f2414f8a6320b2493c6c8805700be017491891c12696371c18a923f2836479c049c28f05520a9c17b834d012536566c8836b053e070c0334a6381ce012c9278d91242a0a7c154830723ce487c1b5840502c236548e08adf062e2eac628940b284a3564bd583cf181e)))) (q (q (ReplayFast.packedGroup 6 0x44dc0a489d71f3a003433f812b09160d7c002910f06c217348a187610e962b746b58c0e82930d7c002800d13ae3e7481c81210cfe04d40a3c29f152d04563a584f714d100361af8005001a117c88f400d86be00141b085cd08b61c4423285e30c160d4c147800d022a2a4c30c8f9d21d2443c8939137207223f402f830710e221cc55690d30276226409583c9172a4d6411c84bf1b9a2aa208ac71108ca178c16d9471022a3e7489b903921820c1c65890d3062e27b208ac71105b6178ca38845b08ca044c7ce91dd1d2d003623280c91a1a21ec3eb8f9d224e44dc0918d94800b0d841af85cd001a1d24002814906be04541b085cd001a00143a4865911ea21e447e89d71ed500161af8147022a40b41b085cd001a00143a484850ec240cc230845f1ed604d433f812b15b9051e0028147090a118422a845f0586048416183610ec204541af82270b9a00343a481352e7a07620a3c14706c20d7c2e6800d0e920d4c86d8477223a445c32c88ed11ea23dc479813b0fc623ac3598657222611747c7802f0246387c102895300c207f44d7829c8caf19646f888ee88ef0d7c2328f8f08b60d842e6800d0e92444c02f9117024600bc32c88f50faa0202161c35f001a00147ca8125090a2df47cc4205824600bc3eb87e500fe002c9e341d9a24a1dbc8a041478b7a0d841af85cd001a1d241a981150d16409c32b88f50fc600140ec90db090a439487082051c3e051a0ecc5bd06c20d7c2e6800d0e920d4c08a868b204e391c32b400586be04541b085cd001a1d240ec8005206205267138d7510e900160ec835f06c217340068749022a05249fc937d11ea21e4686836106be173400687490c7218fc08a814908ca1f1c9c88005007640da0ecc35f06c217340068749022a05248169115222e373c9be849b11ea444c3f1964908ba3e3a0a4c11506c20d7c2e6800d0e92275c0a481d90c72195c47a87e3206602a43c18f9483b34df447a889d03b23dac09584bd0936115481741d9a6fa23d43f18dcf2c92126c22a8f9082930d841af85cd001a275c08a874920623e4c01781210cb223d43ea87e30f06002c040414788c23e2208ac115091605241b0835f0b9a00343a48353028e0c1c0ec90df21b643149be88ed11ea4d9443c883914fa0c5485b82c311fa3e220ecc7490ca64334865937d11ea21e423288fd1f0d051e0a4836106be173400687c70ca6051c1b0835f0b9a00340a487c70ca6076418390ca83b30d841af85cd001a052408a87c70ca618fc2ae8005060e4332002c4170d160a343a4863926fa28e49df88ed11e617bc2f8887d11d61adc35984f10dda0764001800526e211dc69f83f7079a5ab473e47c786be0d4c86f90e721b6438431c8d81006a3cdc7c4845d21b9194e3a4863b1b0e23b49b2813b0ca5065e1e487c6822b0c1c1b0876102920d7c2e6800d0e920d4c08a8197053e117c3b8c67f181d194e3458c34832f1d240cb86530f8e0f2486d84f721c9194e88a84f7225d065e86784f7219504561b0814906be1734006874906a60a7c08a8659218a437c87088ed26ca21f453e88392cbe42dc18a849b1b8e437208ac7490d16241c08a8639219905261b0835f0b9a0d4c24484870292439486d84f7060e2bb4862414986c20d7c2e6868b090e00343a481490cb223b49b2813b060e432c31d8c3482930d841af848902921734006874909ee196447a887911fa275c7cc414986c20d7c2e68d670019051e18390d0822b194c35b400d801a0d7c0a3910513ae0d842e6835321b21a2c2439101129e0e7c08a414786be275c7c6800d0c720a7c18390c9028e052488091070caa23b443e965f0936115c881414986be275c4a786391b01051e883867f025635c208ac489221500364eb830f06be40ac7c6800d220204843b8400d86c20d7c2e6835321b23e34006902b005e04845369105090a442c3a38761044e598c345813515562a0c32c8add03aa23ccbc8956911d6278c56c94890d6d00361af83c7001a44047c6902b005e048408a910b090a29b4882411586be0d842e68353046e15743a3876106be15741138f8d2056441c0918135032e2a0c2b38ad2801b0d7c8158f8d005e0d842e6835321b21a2c6d08da5073e3434438887b02761f9419e800d028e01840a49543022a047cacc4a698d6e528c2174a619f3a3f1c811869b1ff51e263c490ab00623eb24f2c5cf292a0b223efc7150ebd1f3e14f8a6a819f00bc0b587eb0fd21f7c3e7807f0016033a2edc005269110760a1868b21ed0fe635e83f883b710740ed401f803e27922adc5db0ab5096e09c825a831b15ac0c642c380d60b0a511c4271445262e0f28a6084572abc2d0822a833f01bc4c5415982b2067a138c271159232ba42dcbfd10b525b6125896c946b103c55149fd80362f3a4fdc40f14f127960098ce4935f0e644fd455b8b9e156a4b9c66b12e5210e2078842931f0a7c579497b8b0a1d8249bc5df08fe27921fcc3bb07f119a66af8ba511960bb43fe8cbd061918ae14f83a32abd09ae31583bb0cd10636135818c8fa3189c49b426384be09841318a6884bb119c6e380750a3e0972261caf715ea2be45808ae109862bca3c4c033007a3e522e6c5cd0f12116c8a44789a2961e2489085cd08ba26547cf45cd8f12448489c91290b9a3e7c321c03511fa017c43d87d70256) (q (ReplayFast.packedGroup 6 0x7f484e84850b7d1e4609589528b7f0d848439091277623b43dc8d2708aa41fa0a3c00501ca089c101806301820d840a3422780c603041b0867f1b0a4aa2072c0c106c2039495a800500c600c4954812b2eda115494a40e580c603041b0822701ca051e245867f1b0a4c9a072c0c10cfe018c1b089d706be16fc07281471a6642420a3c14702461e422dfc06306c2275c09a8a8102561e42113c36101820d7c2ae874d0ec216fc113867f174516fe1b0855d0ec2030433f85be80c70d844eb901506c2275c060902120463fbc6a6800506a6298c0a183930fd23ff401f8d4910e221cc43a813b11c223c43e380c90fae018a3e3d0231ffa352443a88f110e6238443b88eb10e204ec01f8d4d14c6050c3e3806380c625223f4c36113ae408c7f780050fd23e0c01b812516fa29b480e848520151fa61b089d70182408c7f78005091609d433f901d04061d342dfc0ef1745046e06487490062050c34580b307da05ac0d4811b276e23b447a88f711e604ec44e883711d6398c71e84bf097a1acc1e580fd8f3e03f419943ed8e9204a66ba87ea823700c406480b312a61d244c284fb0d1606a408d813b1c7a196447a88f3113a23ac25f86b32bae16a208dc68b0e92217444b88ed11fe0fb425f86510d660fd41e686350dd61bb4a2185a88167050c3a48031023604a43f4816b034601ec05988df11da4dda059c68b02860a343a4813b1cc638f41fa83c9079608f440488490166194447988ef11d623843598e492b9902ce2df863901661eda3f4c7490fd61fa447888e126ed229e24880310e9205a46a5883924464b448fc81371356229c46bcd751079229e0628e631c7a0f1c1b98305053e0afa41cd7551c3d018e6c086590b6e16f431a86370e8a183419e833b0d9a5a841fa806285e70f2405882f28faf3524438887b10ee04ec3f888eb0fae3fb481187351f8d1f5e6a4887511e221dc4758871027600fc3eb8a631fde050c45347d7807e13f441c87471a8e528471e8e6304be06140d894c519c5020647e887b0fae21c49a885f500ba35146f2883b2bf232b40404027804e23f44398899007e34f425c84bf19fa03d4b474149829226549534149800a13f447e887711d621ec3f8887102760d4c0a489952479229e32c83e71af2360241cd3cb27211f1e0ff8f811f0613f40ec473589fa0522387c70f040607fc84b470fa0ce080495746cf800a080c1b080c106a60d7c38792e525d2170424485f5060e1b3a387c005040603043a486a525c641bc24486c7a596065c18391fa8d4b17d43a486111aea238a008c7f10fca05ac008807b01a11a3690e81ff20ad136626c8fbe8caf17bcb0a40cb819601ec0084641932a4ada26cc9952435130e0908a6c88ef4ab499a874926650f3e1e78203040241921e7cbcd255905160a288a682bf00dc0af40c188b60b6c30589d7000a0d4c1b0835f07260304025830701de039c26184d9076e0e841da940b079e117c320855d08ee3032320c5e328e25d3414787610c82195c6078905181a29c463f46578ec2303c4f7865717122ddc676813d0d1a1d246c883c924151a36387894925c9195e101874d0e962ddc90783c91b2119063208761181e195c94491f3255e00fc73646578cae1a349464657807e315432b91f51cda4ada32bc7471fda2d2c8e546418ec24a1495492a3254e3034607803f0d520e7a26cc71105b6178c06084c301ce0c1c63744c385b6178c060830713ae00141a9836106be0a3c38880e101de1f2c30c845f155a130c1da940b11f614cc38f87650ab625ccb7f44c381ce03bc2618393157a55a401444c389862b0426c84891731136626c803f09fa47d494f92b70c82360226cd1ef25063f7c940812b141d130e0778a6a843f248c0b388028183117c060415f806200fc7ba40c181820a3c1b0835305b6178c0af8629043e130c4ad82db0c16147c296940b03e22bd45ec8bf317ee1b1a261c1f10726125c24887cb0c32163426c8533076a00a210fc0c106be0d8400282db02be0e4c10f851f092e0d7c1b08005098607c43478998843f130c0f8821f0f9627ca261c9a103fe2914888421f892e1f2c0b3852d0af2502c0f884c281830b6c0af862907260304a93895b092e15e4296851f28162d645b184c316ae2d745b289a316b50306147835f06c20d4c2f180c102be087c4c487cb0c32125c24889990b1a11fc28d85df12561a9210fc28f06be0d841a985e302be18a43e586190a66125c24884d90b1a087c9f882c289b311fc2ad85de82bf1c440af447795fa301c26c8bc682bf0b6c23b85e328e25d3437880c106a60d7c14782a702bd16ae645891729d1057e248830f2cc656dc1d589f71356057a23bc2db0bc61bc423b80c106a60d7c248823707b2125ca1e828f2d722eecb09858c88ef502c06085e305b60d4c147871111461bc4318974d28e2125c4ad852d0b5e15e41e289e70c92094439a8c3b13d60f62060c47701820c3a23bc24b0bc60b6c23b85cf0baa2854259866b0e2218c223bc5e3092e12442a6824b051e2eec161d6b9061d08e646b85aa83fb080c0ff909883b31d2449e414982861a2c6c64103827a00aa006c987124100161af89d7000a3e740a4911f006a00348a39137221e0d4c33f812b10de254c89390c1059a4d2c6e38a970742040ca768bdf037a5c1a0a4c00506be) (ReplayFast.packedGroup 6 0x1b1a02dc0c106a60d84243848b266611dc9229313032e0c1c904400fa516122c95640098182275c002835f0012003c7cd83cf0062016c9459065090a4a9494d812314da4aca02dc0050182275c1af8f9b00620f3c031835306c207fc8379055213635ec9a784850d161d248469085083618e450b85ed026a19fc9db812b1ace23d456e81670faa22742bf884300fe12fc568879300b60164b7a400f8012018c4eb800506a60d7c007814703fe1d2402e80b1090a02cc82880fd1edd02ce0318749000a07fc4eb868b01663de420d863902c6285a059c455000a00c4031868b0e9207fc059907720ea4df431c88f7147220dc731812b07c60cd2059c4190be6285c31c886f210102c60ff946f211600c422a886f20f1017600281ff13ae0d4c825835f0bd20ab4007806301820d8424886a508ce411c166934b1ace0e941d389a7133e15142d7825d1761003e4eb800506be1c3c007928d20ce3fb424280371a1e4a7409180a902ae034a007c00513ae0d7c2e081ff02bd0026058814700c603044eb800f00123dfc84d9095211a1214842863908aa41ec24d812b26be004655a84bc801303044eb8005006e004480f93292666048c24293170152034422a87db00124c12008c0050182018c3a480e500225d5402e4011a6121214991400f828e018c4eb800506a60e4c05980110e920394094883902d20a340a1868b04520f2c1e683f502e6003c05183ef019e06a41c582f30dd6047c359936705390e2e44287e5024203520d4c6ed0716196208fc7490d161b3436986b31e0a2402067c1a9023e033a179c2f30346048406743ef8bde18d49df42f3912a4fdc70681fd88aa14420b9c00500c61d240b94169a4761214919412981ca1d242eb8169028608a41fa81fd079604a452c9763053907f63a4822907ea050c05281fd02520fc45b5829c84530fbc73141fd87e602943a481430252235c14e41298e9200dc0fe812902d507f60c281fd04ce09a445e80d483fb06c43f987c9014605cebaa8a5882d33f142428fc28023001401b806313ae0d4c0088fc72026406c0a18485201202a402e87db0fc21ee409d887d0fda398c71e817308aa404c80185f3093610fc114847280bb358c00240118a7e001401b8353002248f4992828d02861214985841b0152115497d805f0f6e1f6c52c4011800a00dc1a981230022491c2429235015203443ed800908aa48ba008c123000a00dc03183930286033c008805d090a1154437930280bb115443792f2802306a40d18143051a00dc20d80a90022034447487db02761edc7318e3d00ba01641fa83cb047a21241bd95cd0da6184a059c9d7000a02cc0afcf81211e00c4437845520f902ce2a989d706a6057c2429053211602cc7be415f80c6051c3a489d706a6057c7bc8f6f083618e4146868b0ca223b440781638be611547bb415f80c6051c3a4855306a6057c8289081051a1a2c20d863908aa306483b415f80c6051c3a48353016603f682786390ca223b43dc8d2708aa4132059c005028e018c05980310e921a2c0a1865911da23d447b88f302761fbc44e883710c223ac7318e3d02d612f425f83f10d660f2c0d480fc82af1f6c00484552525051e06089d7053e19fc3c28135152d02c6058800506a6485c0a1906101824a2c4eb8fdf02be018c23392850246254c8e382cd00ea181c1648373053a21043f18e1e816300144eb815f0182018c1a9835f051e02c4825906f1eea41c46b4906d0e9205a483584910a8a119c83485150166138c350967f12a6005c011801d02ae056c2e785d50b8e411c22982cd0592279425283a70c9216bc22740b1800a275c03180c106a60d841af80b114c24b9491484910286057c23392d70246058c39b880b055a18242a285151d42138427185d50046056c0a3885a82c70ab40b492df0a8a145475084e109c61754011815b0906051e25384a50a72166c38085b1133d039631c80a926be556c52c40b1818200144eb815f00c61d246a58dfd055a0d4c2488467092e229c7fb8fbb1356151428a84a7094a14e475084e109c607242d8870109b9018e06089d7000a0d84031803101ca02c40a3928f25d641cc0ff846725b2048c70f89530fba47644198d9e828f0d8400280c100c602c46a4887b028e19041b080050182018c0588d4910f6051c0fe81ff132a058c99641fd932a427a0a3c7e5256a42740ff8e1f265502c61b080c101ca018c002835314c6050c058814703fa0b34179861b132a4ad2179c55d0ec24a3c3a6877083fb051c1b080c101ca0014031803106a6298c0a181fd25d60bcc96c41fd8062186c95a8d3d2399051e058836101ca018c0a3887111da23f4973848927764b3a0a3c0b1018203944eb846706c200140318031028e4bac96c92e709124b3c20d863903fa4b8428a822705e71e448ec4227859a26a20fec13b06a60d84531828d0d222cec40783730bea4764166934a828f051c9b280b101820d841a98a63256a4cd4244931905e60c1c906414780c62654058c0c101ca275c233836100c600141a98a6302864bb495b8d490c3621c499b88a1091202c402e91e1059a314c62b945d2662141c34884d48163050c95b861b266e122498d8d4910e2105c018828d0f6e02c4183920e81cb018c060836101ca19fc6c2932c81cb001403183610182039411381ff028e))) (q (ReplayFast.packedGroup 6 0x43c0cf82e30a5a57945358bbf02e9047e006811e82cb088470b816519a615bc66741b1866e1a9c0d4c161020503e627c80f8817b003405e8304834709a46704173860e0a9c1548005051e0d04160416b8cda09543108619060627ea0b4c25f2a45058e00a80230271050e00a814282bf0cdca9a415790d22194423885327ae0dea091c8cb0ffa2324429812319c5052635d86c10bbd051e00682731275050e0118c8682831af4bc641398ec6209a09ac3ad05661e1c0c5832d0cbe2772042c56f010904c63159737148504a63168acc82473894a9540d1853e0eec068411f87ae093c45a411b8262328208ac52709c9040e1b7800506d503f633595b716e503ee07e910d01f644048878115220a18e408190a308c6386c7c6411581f6440424380fd221a03ec880902b022a118c7c641158206428c9d38103214620643f1910702464f1c005933881fb040c85180fd1f1a500408180fd221e3e34851881311c218442db8e1a820703ec880810308be4432081d1070c162b2407e8f8d02560a7c00440fd81f6118488040fb959203ec7c680fd0206441c08a902b02360b3c0928008822b045408dd64f2145045607d8f8d08ba440c8878103221a0c1c864863b1e5503f685d8103221a03f46d890a281fb443c081910d217603f486481139c92237c9b29351055d03f6081910d217617d472e80fc8213103c2ef83050e5a0d3a081c0fb08ca3e3207dd107221e593c85180351b0218ec86480fb01fb0c1c81540fba21e00d46c08639220a18ec864812b11fa21cc44c84bd09325ae429a80c510ea23c432c84bf0f2e18dc43d87e510e2228421380c90f06081470f8061135602948848d43169222ba07cc4f70b99039e168947081c71a2c081833a81a3103c36d8a091e0e2a7c15d86bf0d7226f2067c2f507b2092c0de40c1856a317a059c0b32cd62c241cb8b1a8167312459b40b1922a2c1c59640ab84c603ec509400d815602cc00689210556327c05840b3853e02c63c7877d08020fec56480b28157117c006c00d0162032409c80cf0e11003605880c902721c2406880ab0c160ab40898a9301c60a7c04c80c1001a3472060c3fd07f65d3a058c0d30182026c20080b10f1e1df4055860b0cfa2b7a072c6cd0de9034e0028312819f0a7c055860b0f1e1df420083fb12e90306055860b12420aac20083fb05d205549f79780815703040558e5501a235f420083fd2cc63c640678e03111e3cc2067c2ad018202ac72a80d11afa00ec7ae878116ce030405583fd1d660fec3e782ad018202ac72a840107fa598c78c80d11afa02a40f8843c815702ac06780d1819204e466440cf88020ff456240ab861e032409c8c1f0e12039c05540c185da0c2c176830f01ce1e3c3be840107f60a7c059c6812f0102ae0028e39015638ea058c3fd08022ffa04ac08b012a00aa055c92107fe10041fd83750e2e34d45de8cf7150d02063aa8757044901fe2ff8a1a80c70a4438f866d1982294a02dc6ef2c45016608484ae804f039c099400f87ee1b3474540098cfe2a5a002c00500c600246a484fd10ee21d447588f1001e07641c9800513ae03040318009001e009c1a984d8804f352443b88eb10f61fc4438813b10e61cd420f84fd0d161adc39c961d0f2a04ec71e86cd2942061434d825f1cc6075439a841700b23fac01381b107aa1fcc32b8a7a80b31a6ca50825f0276398c0ea8e3d0d16050c14684fd007e105c01383d50c76203c02c85ab0bde140a02cc05901561eda013c6cd07ee06140a1828d007e105c42b885910aa211c488823d11ba33f4a7480f90bde18d418e8664801f0d841a9800513ae00242138063001e487434d80c11a9221c475b8fed0276398c1af8a0704be068c27e887711d61a2c35b961d256614040ea80270291003e0608009000a352443b88eb10f61fc443888a10276018c27e803f084e275c1a987350282492c7e38e79001e080c0fd868d248e020424491bf08ce089c28385150d3a4902007cd4910ee23ac43d87f110e204ec39a87b909fa00fc4a4816f274204f40d09241001e491c02d807f2de21ba405889d90a6502c628385152c4e48ba03fc6870d522afca1c85251721016e5348687157e139c2bf8b92801f13f44a4813d0e9604542bb86870a6a139a004c063000a002427d80c10cfe0a7c5f840098182275c0028009001e016c02e807f1fbe4a24018848908ce4a149418639025619544a988f7238e20dc6cf407f8182275c245867f1fd23614951405da51a122c957405b801203044eb805b091619fc02e93251b0a406a02ec0630e92030433f836104ea0a7c607405b80b63b5c9728353244a275c7fc83610ec2018c007800900960324060800506be119c24692d30176046c0f886cf1ace475412c82cd0c0e0e049a58afb0a2a0e941d08b39043d016e002805b00120d4c9148489259a018c20e830723f9016e00485d90182275c2338489001e018c002835300fe016c183805c80b71d2431c868b08360a3451c8e3d00b60f341e583f5032e050c32c83ed11da23dc479887d101e20dc47585f10bea17bcb2986b30dda236c3b98863109620c42a095cd2f5211c4001884f02d60f8c198407fa4463f04018812b0f76254c18a8955237901768fb86532441016e31c8a391cc5003e004806301820d4c007805b25c64ba491384890e92) (q (ReplayFast.packedGroup 6 0x5520b7d65b0d6504b61c6832b00fd02ee2f081c70bbd021e05d851105360b9c04396e50af5021e04381fd0bb1021e17380bb010e04b40b785110c7e080429d86970a2a59fc29e838b0a7d05be173812d04c6169420f85c90c7e06ac27c820302dd0b9e2eb80bb08ba1442131c361010d08062798f63085d07f605d81fc82eb09f413c972e817702ec2ec81750402119404d85d12c9a1ee44388b7b1a920eb2100c0bb0bb2175c01a83810f720b9a05dc1750402118c2e880bb2c9908060ba85d7070202ee24388810a7e02ec29e4175876e05d4b27857a82eb021c0ba83650c7d05d62a983b70076164c2c881750b9213e4100842a82eb05d42e882630a22021c1e5853b076e1a5c21385152cfe1242131c553076e00ec1314175810e0f2c29d8553076e14fc34b803b0bc21c1c71a87370eaa1d5c0ba840f083e177c0ff8d4b1aba15f4326853c8797154c1db84f309a6229443b8430876f0edc2a9429b88aa1762096c365010d02ee44597b4810f04b4289853f0aa6021c05d829b0a760f2c2ec84fd0c7e08746cd8ac90bae04cc244857b0a7a5ed49d29400879704b42a9848b010d0a6e278829a8177021c096855301760a6e24585d88177021c29f812d0aa602ec2bd8041053502ee043812d0aa614fc05d85d7006a0a6e14d842a817704b42a980870a2614fc05d863f27460a6e438887d2f6a122429e40bb825a154c04d8132810f144c29f812d0aa617241e583cd0bb215cc14d853b1182231443e88772f6a10ac6cb93a30a7a00d42bd863f0176175c147813302a6021c04c43cd825a154c2e483cb0a7e144c2438d9d0a790f2e29f85130e8e04b42a984f70bb2121c6d6853c825b144c29f812d0b921d1c1e583b78bb2117c22a84610ba214443b785d6825b14fc096857b076e593c2ec43b7890a0edc29e412d8a2614fc2cb83cf025a176424284550a7a117c2888e070ba236f4444412d879a14ec06485930b2a164421384fd025a15146c743cf851e144c29f83cd0a7603242cb85930c7e054c027841f0e92373c29e84850a8a33fc27185a70a2a194c2be89ab191a19acb738cf2876f165c1db43cd879a17641e7853d0ae612142e443cf879a17642cb8e07111221fc22f85d108aa593428843cd80765eda1dbce07099a2242131c3b7085902f62a480bc83b3076413194530a2e151c07b420190ee08042ba412d8aa614f42ec84fd02590f2e2c9859119be13dcbaf412d825a221c21843b7a78a59321d6c57b026618fa1d3c90d17b90e2ebda935327750e062cb85951ecd0dee2f087070c610a2603982b905110dde31c849b0caa23b447b887d10364d6c9a44375908a117c1b7845b06ea4584756916286eb593c9ea926086df3f341b5d64f1f450d4e14f830a869f0edcbd5434d88b6117c07e846502a90cee61394f9175d0cc6a4a8ac30762273218ec6c10d761d72161c45f12f610cca8a840f0b0a53543d2867f0d7610843ef831d06b60a7ca7182430a3e30ecb9d82c3060e28d4bc042c38586124a18ec5850f4a1d7c392897b0d7610cc21086bd0cfe36cc35394d5062614b42da851f04860c2cb37875d17e22bf46068c0317f6132c5ef430398fa2eea179c1d507a50ba6172895505d50b06858803f230900360068a28855f00344e442ad801a287a152c00d16390a760068518852700344f04289801a2702134c00d13fd0936006824c84c700346264213801a084a12ec00d0b310856006821484ab00345ce424f801a1912123c00d131908a600686e0844f00344c141b9801a06e2110c00d0df1087e00685d2840b00342ce41fb801a166a05bc00d016d076600684ba838f003423a41bd801a0dda0c5c00d11a905d6006828882db003424f411f801a091a07bc00d01ed02be00680ae821f00344d240bd801a3552036c31908be01b2045d299255e34548b9406d80da18bc0068ca30d261a542f08e35120630cc2e1806d004a02e4149862d060e062c678804901de535c44f814d029e04244ef832101ee02bc04594110112155c24684512d71022e2d987b480db117c006808b16560c1c01280b91866328c0368e8f2cdd022e07782f9060e009405c806d05263422036c5e10b8633c465186310092227c1a6979b02a9009605c829315920c1cb0080ef00da0094521808b021e0bd404680bd1946525422f8a6b14922a945ea812b171502f614980b900da0c1c0778ac91486022c08782f5011a14b402b9601034229ac05e8a01091645ccaff8fe8821f022c0368293017200945218c332cde0234024835d1486063cb0085c31592043c162891b08661b0c5af824b1a09043e2e18ac92cca5b3c65196052f01022e0368293017200945218c3301de0d74045970d0316328c15a80752cde08dc5af845f0a5a163406c896c804b0c1c012960d001a0a4c4e586b9100d0096006829302da009456496010526185cbc0402581de01b418382f5004a0584b008ac9019229ac0878489096214bc5df8b61180e4fd4607410f8dd214b450092ad22e658ac957406d8a6201b2044c58d09120222036c06d01de170c619830719e217942f0827d038e0c1c678960115920a9405e966f2abe0b1448d40bd94020c1c17a8a6b173e1634a69867f177e2f52036c30719e217842f28c3301de03b400683672c022b240d080b90526063c3de811f017a0234015806d02ba) (ReplayFast.packedGroup 6 0x12dc9c48bea894f2bfc1198b6317e6059cafa8e9b17910e76393857f281908ce606955315262a64327866d01de09bc5f082330b163044715934d17a6382475c85ad03be23244298759073908ce2538a99096e30345f58233069a19fa253ca93181908ce07780d2835f233446587f70ffa06bc119820682d730344dc82f52956092cba9953302d65de224fc6b90d7e1d7223bc37102f25d22158d1d105624aea23ad2d12c9e46821facba107362baa040c6d901021c4a0ffc0ab17e2303c5e88b610ae22cc20bcc04f00920c4a061c497171a124205fc61914a1021e0438041007241a2043cacf22fd0166207805880ef2ba4230852b00ee00b404d840f08ba14c423280bf02f256dc5bc814d02a21ecc6f68569081e1af43d086d70e4a021a05fcc8d0cde19cc4a04077a67a288c230877b207e00dc852402180423dc47ed8077060e0dba03bcfb900423dc431d8fcd0c5a4ee447a8879152636045bd8a1900ee3e8a010ccb906de05543168a9301922114715849114e600542ff862d1526178ca2f8c511f9607fc004836528ce59941ac81f7058a294c01040af817e030c0574387980e2f7cba78eba834b15bc0d243838f2a243c3a8412382460c020b7cb8902ce01a202dc6ef02de016a1bad3492cf60c7eb5e839916510c3604d9458828f103cb0981468527083c459429184e2036c5bf41a58466069435a4093857a024a127c24b0a1e2954053419d863e2202063c87d26b501ce039801d04fe253422f845b0fb2067409580c71f4506762fe8fcd22c206564a1926080d301a45a340c7aa263f32039c073018e093c0ca815d170a122c4c84195803a2534039836c818f007413f894d06e901ce00e827f129a0dd400e979b0bfe0b2c13f807306420c740364073803a065200ac073033a25340638685002a0dc20cec0c70d0a00541c1819d05a20db20cec38305260a440ce80c7002a1a142ff86310bc60db20cec0730bfe18b4a7282c9033a55a42994291818e005403985ff0c5e0b241c18102849f157422f8992818f117c342801500e60a44063819d129a09fc1ba80e100aa066a063c685002a0a4c03980c7129a24a41b34195929a0c2a063c0c70bc21c1c1c18685032a018ca38419585660362063c0c7032a0e0c00a868506cd06562f087030526039c3d78532818f0e1c07b85ff052202ec325824f032a01cc186802b01c2031a186c38701ee17fc14880bb0c96005418683f505ae01521fac2910bfe0e1c07b80bb0c9601cc12883f4861b01cc12882d107e900562ff807308ea53941498685002a116c12882412956096c22f82c92ad21244bc88b8d092d005623a84770d0a01cc22f85ff05920e0c0ce8015009e171ca1f802d06e60816102916122ce4554506842c840b4d24b27881124262544932401588ea11dc024804f002a117c03994e50bfe116cadb868505920a441c1869f061a22b4102447780e60a4c0a6847529ca0a4401582f71a720c3a23ac2d705a20534039868505220dd402480e100550a4e34285ff1a3e0b44124824105ae064c149825108ea0c741ba806d061511d634285ff1a3e0b44124824105ae064c149862d159209440db800908b6189c296845f0eba56dc2ea836d2b2249e42628a20875b0eb41954473a72e321466c8bf107260e6c59a8135826a5dfa238c0411871114e01f803d1dbd114680a92fd2352104c995444f9bee040a21ecdd31c8110be01e96a2865b00dc0188f72839b073419642058a96081220ec4e50205106eadb89ce867b4a9c18bc7472545029e1a5810281332464ad8875280c309541644009a1ea0184877845f00c20024877406180c240a404c90c7060e029a04cc099014f593c8504099867a3e2c87e863b0caa23b49b2809921f636049b08315062e029c85c4099a1fa18ec213860b0836360433f82cf26c2026403383151ab25e0219ec0351cda43f2030c03b1c4e21d447890fd21da4edc6c086590b9a16f40928e2710f6206c3f288710276289c03093a707ce428419e835b21ad106e87790b90bea106c72e9028883743bc85c8db121420c1c4ae90c6863f18e444d888b11e212e423885610ca1002600484611f15002633f90fd21f643d40958079063e002420d90290ede1154878441b958e122c24380ef063243e48798a81218e15c42b3862287df5cd414f81f301d20f820efc17f0cfd02c625b80b082ff103c2c583930c5a019c22f815502fe18a420d8f5905520a9c20e82bd1752077c0ca834307dd107622f83930c5218b47ac841b064a1074aa0441fa64a1d24993441d8c5a019c1c981550bfe0aa4a2f8307092105fe314862d0726019c22f8155083624ac0bf81790c5a03bc5d4807f06b20c4a20dc393284a2462200c45f02a906d615c81b4874f0e9c54a43ff9cae4eea1fec63908364d246a893fd10210fee34484d10a6e23fc48488a11036176c26b43f784da360a1fac32b29c90fbe680810287db1d1c3a6928e87b300ccb7443d78fb6591a1eac54f1a2d0a26037828887a701240779518879f2ca414c43cd98f25e021e5c47b12e1089611282c6876f103c38f43ad881e1cea043c2e305d601ac685400f810e003a1c5c0872d650e06043961486c3021c46c423d810e08f2173c0870f910a6e043880484c7021c46e420380d64dbc1624201926a2ae20fec2210591071e3368cc10c06))))) (q (q (q (ReplayFast.packedGroup 6 0x3340328b61000e280c0b98bd10326069429589f0834b045c5018bdf15922a5c0038afd04ce2fc4485886711f212a4295816a8327045c5f88565082a300a066c117019a2f7c1f28bd100ca2d84564846b2f0105ce0328c4316c103360328b61022e2b2454b800715fa099c5f8942102d6032c5e383991e46548460340cb80ca09dc5b0407b822e2b2454b800715fa099c5f88b4307323c8c0b084ab180d019608b800715fa2fc403283e907ce2f7c5e8823b178e5bec636816a80cb045c5f88571000e2bf40b381f115922a5c13389b3136203ec44f8cbb00ca502c603818d2d6e2e1c46688cb17a21fdc3fe84ff29c2572c0d281d303a2033460181ad046e01ec065893506b220b443d805111fa45a2032c00715fa2fc40b380fb03e22b240328bd12f0205e4a8c80ce80cb045c0038afd17e22f7cb7b816b0f3207c465d889f0ae2059c0328f6102f226b208bc11717be303c2c58b61000e2bf45f88ac9152e05cc60391d3035e2f441c9839d1ec105ce60781730d7a25ea0b9c00715fa2b2454b8bf1022e2f7c607858b16c227c40b581af180e5e0421189470842159c6014117981e1e9c1a7816b081a0e4c607858b16c22fc4a058c070ada001c57e816712de06141d08bc6800f2fc40038b610a5a301c08b8c030abe2b2454b826f04e605ec0c98bdf03c6303c298816b0b520bc435788cd17a22444a5484c902e62f1a0f1c00704bd064e0038c2916c1045e0038b6103c61604762400797e22b2454b89b3136207c4130811717f60bcc0b5800717a214b4603856d0b524e1c4658c030ffa2e1c6078cb7079a1c9c5ef83870b764d8cbc080c90afe5694189955d07b20a9c3a94007822e2fec179816b0d962fc45648a9704c20ea46078007180e3bbc7108c030726135a003c3a9181e045c5fd82f302d61b2c5f8827d28162f7c41283e907264d8c5998193139a0e24601877f0c0a07b400343a9996e2b2426c42f3822e2fec5f8852f180e15b417983c319ce2f7c5e39493119a22c41d484af18050bce5e8852f180e26cc4d883bd170e187460741178a460ed46078cb717e2301c2b68ac903e214a408b936309b20e1a08bc3b5181e0f346038cb717be2fc42b6949311961ff4464889310a607c45648a9705fa4eb45e8974f066e16ec19782f307a24f84bc08117024a1db41768b55293a12845f444d9867e5e021e6ccb7180e2fc42b68ac903e20e4c00283cd070d0ed6603830111a621b426c8393076a50545ef44d9980e2b2454b89b104c226cc5c38bd117e2570c5e3852902d63c8cb00936289af5804257cac9095d0bfe2b082fe895f2cbcbc0442383e20cfcb83425f8b162d82094c79504be108c24a40b381662adc094939687ef004c00d82bd09d10ab66f38b8084bb0bd412e42a598360cbc5534233ab6e55fa0fdc7070a6507ae2f082a509a505163168dc701f9042e002840f06160be405f831327a254cc2328f4901165e4434783930c5a117c22d867b1eb20fdc08583212e8607ec0a28489164e0964014414583420c4c07693d12a662a4c207848d0b1a152429a81eb00ae0ab42578a4901f600c40958a2b046605148b844af83ee200c0958f96855b29ac5ea410b86160c4c715810b05590fde22d8179038a2514b97843c82174e14085840f2d721224076892d09be2c8a156c31301da123432e8b2281170014207830b06261a3c33697910c32135c3d8879306ae27dc1c98363055a5dd41c9868f2f2219b44fb83571526103c30c84d70f261ec4189830b06c60ab406786a70c160fdc25791732c9e4a24243808a87ef1a3c3168a00855b2a4c20782f9017e1a5c06480cf0bc21a9c316860b0aba13742c68489055a116c0e7878b095e13645f78a9502d60fdc60544af83ee18045ba826f095d1376074824f04291366138949b119a232c48887fd0dee18042ee8ebb1705135e05d80051bad047e08f8148895f12bc37b44d5853e32521fac3f51701134e38385c306f5133634593ae899728241a096c905764d1c39886d08237046c5dd4255a34e593c96b422584aa08920efc3930c1e077a1fbc6af11862fe45ee86cb07ed05ce1d281732abd12f60ae836689770d043159737036a01243c68acb0ea50cf619e92a8897317cc2fa91da895f51e42d4402b80560ad441344a795b629bc55889f515410e7e2de839e85fb0bf44e640818bfe02021ecc013196503f631680fc82830eec0a040c180260302020c04107b1039e2f180e684830944120401f803a007a1d8c5c70ab50eae12385de86a3103c49b428b8516167a134c89f04d10a5614a8350855b172c67d429d804627f212bc5e10559024e0028092838319b40e0424d881e0eaa087c24d021d0906120829c8163299c058825687130d041c44233a36251ac8c4414589ea05120b5c16b1812502c6068a93153205ac60495690c9d06ce22d97a682d706cc608816b17a608cc5b189bb136e2e1a0b5c16b07623034549864f15310ec66069551047e26e4af288fb18021c7a1ced7012ea21b8c36f83b0836706cc606433181a65eaa0d9c1b31b922a4c54c87a327a2193a17ec6e3066106ce5498a990f4608cc5b189b915fe0e745f08bf323a62f4c31e87290bf21b040d789192ea20bf432441af8f3e51dc0b3856d04ca06cc09081ae873b1e8c25782330b420e742b18c510726129a257ca931532) (ReplayFast.packedGroup 6 0x22c0e380bb0f461a54349815500fe1a0c7a4838d069a116c08f87070bc2055c1b982c92f4a004c07a8025142a089c67841578d32116c22f811f08ca2b2438385e102ae037401a820482af1a4c20780fd028204ac09282f71eda009407680f482833c4417b802501da026207ecb0f292a2e2a045c61901221a6434a868708be11943838363011603f43478005062603bc24481410b4214b42bc85af2ad216c40328225058e0dcc1e3805702ae1e2412a81932c9e360431c919683274b1453a917e82af055c0c98969008204ac7f98a751ff5064e238964f03260ce4b178840832704ac7d04157897e225c44c813b10e60ce40ab84710859055e520933922ad050630c840f0baa001418980ed01de178422d86850f160d8c34a81fb021602240e4820281fb116c04580fd01221a6422f811f091a055c0858b12811702442ea869908b6117c08f8465028212340ab808b08f2106c335896d16bd022e0458b1282af1a4c34c869508be047c0d986831625050620780910baa1a4c34c845f023e1194383868f000a0c4c0f980ef01da06440a0852d00c90506045858d109a59ba048c5e1076e0244340411f823e119438385e10d86240c269814102ad047e08f85fb12560dea0b9c483149a5e0208fc40f02e6186408f417395921c1c2f08cb106160014bd5978082d310843d283030905058e25b8bee82bf089c0bb81ee82af173c0aa81c7025b24ac0964141800a0c2a08bc61f133903d671a8533186610ea045c08b02a903a67fa81ab222d037606e845f1f99037621380e91ee2389c43d87e501ba109c7e580e91ee203c66b18fd281d303a40778021000d03a67e680e918823f6c1b28fcb143203c47eb80f38e9a2aca078c48929be3f42074cfcd0bc2116c3838fcf1fa603a47eb84891fa2126c078800909e635247ea88711c6a1ee42bf8e91041e3edc168836681e30d941b740e989f20376004836506d502ce3a7832a812b17fc3168d1f02fe0052042c6db2e6501ee003807b190a0214b388cda810b021466c807b190a03a40ab8b8f146228cc04a8b350766502c66a95831e4a312c11d8c68812b01ec1df8c84810b01ec1e08c8480f7021403d840315922b1c59a899701660de2042c07b1052037203dc08519b203d443588cf00f62b245638157171e098466a85a90aba03ca03dc52d00f50216414807b810a33641dd808519b2103c04a87a10d7a01ec3ad4095810a050466c4085966a021466583f302ae2e3c564879d01ea21a4435884712220254bc4860b02bd02160ab8b8f0a4e2cd40428cd901ea21ac46780f1092a147c66a40f1810a336407a8869108e21ac2938b3507e6336c078809595922b1c0ab8b8f04c2045c1d1809481e32cd45648ac702ae2e3c130811701e202566258185012a08f2042c08507f2336a042c737010a148466a4141810a14ac66a408599b6055c5c78141010903d63ce840315922b1c0ab8b8f04c25054204977f01ea336a0abccbf000d03a6564816317e24e2c262967102ae03a20b1c1632ce2001a0b1cd5919b6058c5cb800682c72e3c0b186a728162cd466c8a31146633545c3849518d2233411d87f718963a741cc8169066e06a20b1ccd9166a28c4519940b19aa2e1c24a8c69119a08ec4888c4b0d9a0e6437a40e9959203a20abccdb0a563354adb8449086e12c4234840f0c5e149466583bb15922b1c137879729a611ec668891f0ac2086ca4d88cd119222c445b950329ba56cc6258b8f2d9231a20a0cac9158e1684262832f06762fc4adb845d2f1503ce66a8ac9081e1ab426280f319a211e45788ca5091a124c02684330ab103ce5648ac705fe25e40798cda81bb2b2406e41358e4e503207ac33f18e503ce2c58b8e81e303d4078858b01e503c60788c6881eb5eac64240f3971e100c5f883a301e62cd4564813481e72fc414f83a307c607c439b81a108ee1af466c839b22be1bf492e40f1aa6e2fc40f481e50682103c1d181b50f7e0d9c0bc878c812b2b1c079833b01ea329ca4e82ed2b4e0aacac68c69046a08bc5188a33012a2e3c0788c8507665044bd58cd5170e336a078c22f046a2b1c079833b01ea329cac68c692b4e0aaca4e82ed012a2e3c14f82b50cee058c0788373081e100c1f18157072603744cb849f14860db40a083370a52336caf58ccb06fa215a0abc1571216326466d83f919b1025604a858b172e336c642879907ca055c204415f90d2211c4358ac704da0fcc201829f022e057c6258173047a061c6658cc52efd05ce07980f506762c64653415f90d2211caf695cc822f07540eb8c6919a21ccc11b815f189503a61e0977e81bb100c23940b3881e0e4c1cd800719b2088cac7964505f2201a04ac393284a321420780b3012a2cd41cd800719b21b6c1f740958726509420780b30b16183c139817b28d2179c1a18095000d02ce0598531132d0336143828d22b5032e5398a950ade2a6a03dc7250e46201c10d4065a8160f12003c117000e2bf45f8806516c203340658bc701ba05ac35786cd098e01ec1cc8c071806064c38c838281bb001c06580cd00ca2d84a108bdf1ec2045c0038afd17e22b2454b8267121621ac467818d0f56301a065c0cd022e001c5f88173180e15ac0658bdf1d760e4c4f8806516c22b24a1086db2f020fdc06e8313061e0a9c17b89ac81bb03a406e89ac82e7)) (q (ReplayFast.packedGroup 6 0x36a48e840cf80fa4a148bf92d70dfa0d8c3a492d880fb0a7c003400f819e052496b80cf00fa2b240079781004a4b6407188a3250a1d2460797ab066236e4002966f0615038e564807d019e341c007c0e3004a4b6496b80cf0e22003c47d8dc92dce03a40329285000a1d245808bcb181610940b540e9801e0e84071400f81c611947fa8711004a4b64067807d001e00141e2917f06e65004408935102760ac4a728169222e3d6444f400f81c60e9407184651fea071488b803103424aec02f8711004a4b641c9860b25ae033c03e840f28624744002891d0bee45fc0b5858f2e0a0c6c1978be3177a1d0439c800e81c711947fa92d7004a4b6407185e322fe0c4c0199401102a23c40ad40e382aa033c03e892b00fe50c42ff92631fea4aec02f92d7081e0d142ef86331c3619548bf80e311e9033e067829f08ca45fc95d92d51c960a62071c7d50231033e14f92bb1fea017c8bf80cf02424ce2067d06925ae45fc7fa803326922054478881710be20449a884670c5a01f45649285061607cc067926305aa009415892d906e61d246278305078e0fac20186b107760ee46928c6a819f00cc9a4881511e2205c42f807d080a009496c874907d60f1cb37863326bd01f6071800501c656dc95d8ac924c6049c0a0906902e23fd402f812100fa0d6494280cf080a2a2ca1297ab0da901f60a090691fea04849f99263062a2b24074807d14ca1f346ac936502c647e462292d682e3038c09381412b6e1354154816302ae05220b1c13705ee0bd42239285087229aa0abc06702ae1bfc0b1414195920c1c0998141055205240b1c06713f2055e19383ad292a09fa0a0cac90266498c9428405060e3374074898f0e9e52ac0034127853e038a08ccac90a16445c099967720d1038e95d917f01c604640d096bd013a3fd208cc0e322fe0c5495d811924c6049c58b82df23a252bc96a4127a5763fd4233940105aa2044a4f91d0823345fc18a9285080a5e8414c40e3862645fc95d80e324c6055c0338ff500be119c01292d928020504afe95ff102e04640939117034e23ac42f8179222e4b5c0648ecb250a10143a483f107d603bc0ea972f05ce4b443fd84d1040d055e0ab96f9000d056e68194350325038e8bf92bb192e3fd4019805f280220643ea93cf02b6445c0bc8c971fea4aec8bf940110262384b4192d5004a4b6418a881126a23af48e8813b081e058c38883c506e60dfc15e922303e6038a0b1c31522fe325c7fa803308061cf20adcc971fea4aec8bf940110262384b4192d5004a4b6418a881126a23af48e8813b02c2056c3888c7902d2058c1e2416986e60dfc71e922282c700947a4844f28e1056e64b81579fea4aec8bf940110321f5402f8033279d052633f800682834ce402f845b257504d601784c282470a7c4b083691a220d4c3e882fa823f0994091411b854a318a056c76b0159045e2839632821b59d4272836881eb1d2477f40dda2d6255c41540b9951e058c5f2409188ae3f82036c8fb07890096012806d06c602442f0840f08b602e407a86950baa56dc30f846508be1c1c06e8055062624cc18540ddab6e036400f406d81221784207802508b602e407a86bb08ca0374036831281231784207802508b602e407a86992b6e024438382a306ca2b5c06c84b281eb0f2c3e840b9817203761a98024817302e406e8465004a18b438385e101ea1b0c12385af0f6a5cd41d9806c81eb02e406e80250c3e18b4564840f0e0e1784353860b0b161c543ab85852cce0eac32380f70d8a2b54ba082ad28fa5dfa05cc0250c3e119422f862d1592103c383860b01ea124405c810d01de03b417a82f9060e0b843e883570d2606440a482e107660ee408b8c7717a9045e63b8a490256129a086c02508be03d424880dd08ca18b4207870705aa039c73d806d1bae095a07ac0dd004a1224b9a40dd88ca024422f802508b6103c2f08117092e12342ea86950d3202e458984830aae03b4124824b2d16284205dc24b048605c42ab409188be178434b8025012202ec08b83528177178434b80250912187c3fc40918bc21c1c71a858b0d2e009414f824108b62b242078971092212343ab857f0b0a5cec3e885272cce37146eb8285003a056c10f408b88a64292012c0250d2e1c1c2f08e3508b6117c08f840f011625c420d84790525022e2f08707004a38d42c586971592103c260845b08be047c35389ab01720c1c076868f03d65aaca3888a3091a557424181690e4e153c09a81732ea609340ae815309b60d9c1c9816b177e2fc45ea96f31dfa08b40c1402588b6117c08f8ac90e0e178401281eb06f65aac3789471114617ec2468497018a022c076809102e6120c12681e71bbd0246246840f2b6e11e408d841b021a25b439480188117134c012c6191592103c04885d508ca117c34c808b038e02ec3d186950d26055403f86831e920d3422d811f0e0e17840128307092203142418439046e0a9c04980f50592068402b80fd01ba21140fb935924a103f607e8a6b0f09009604886191592103c2ea846508be1a6404581c701761e8c3c986950d26055403f86831e920aac1a6845b023e1c1c3058157032a03f401292d11fea4aec911816b00be05041e7892f2bfd009663d80250a66374c058419581ba45840ca926282af593c0488619081e1754232845f0d32) (q (ReplayFast.packedGroup 6 0xd34248805b061e0264a2f89ab06b2271a04cc491061e03144d580990651016e002845f092e12443168f1327a21ebcbc895671e9211940128a93081e16244cc858d08fe02fc4e3835901fa0ca201cc131053e05240028039004a424201cc05b2066418c09185bd20c600e484787491ae5048e01c84fd211e1d2472786b680b7417c01c84651ef6116c83b812320920a0402d412385a20d64091803920be009484884f72116109c41f906308ca178c147908f0e92049c07387cb00c607642d781df1331049e2ff870d048a07640318c0e82470094848803908ca3dec01a906306b24144a5284cd211d016e1ac9050807304bc821800520d204d409790430246424422a907708be423401c905f00b60d640934135a0d2048c22f908d08aa41dc2308f7b06ca104c8214123824604c6bb99042824741a4819812308aa41dc2308f7b004a4234002905f1176142a091d069024604bc82184611ef6117c22a9077000a423482f89811c2904be834845f211a41a423084551ef6104c83b4123806211847bd4107881e04c2082c5f30bea473a04dc00f09e64a82042cfcf09363f4203bc53108ce355c03b4081826e10e203bc53108ce019ca7c803d0dd201dc04092fb265259f48d3408188ce019c047840f2c9e46348d285f30c2a20ecada88e3007e021c47890ab01c24eec406919708ea12242758efc80ef119c2988067011e103c295803d020a1264adb8ae91aa6593c03d809b167e1c8403b91b921623a54067880d029a466c8d6808508f213ac16591b3010232fc2c6407789321ba430a88df11ce238c3dc887911e210b49ae8077214e46540a993bb12ce12248c5409b8a6214ac2338067013604d2082c53108ce00f4b27810715d214ac04d84c500ce023c04b8079027a14ac29290b1062601a469c89ad18da3cd4082410780ce026c295964f098a01e4374861511ce238c43c88f1085a35247138ae9020e429c8ca9041277633a48c581530912259a083c0010dd2185446f87b90a5601a42f98445030e31b4082c06904562b940d687f7020a32fc43488cd023a2e24a0a8301020d00f6298846700ce53e4233809b00ce14ac01e807b025e31b4091813d997e05ba091c52b01362b94115806900f6103c0338ae9053e187465f811d17121e642b896d3020e22a408f86a7024631945534107881e041c56a412f88ce019c20787692b6e14ac2338067013601e429284b304865764115973f15aa323c0c3813d025e06b209ed73f00f61fdc466818d07f21ac2097c53108ce103c033812f0a62119c04d80670a5600f409accbf00f631b40b795b72e7e059c156412f84d60622093c68b20a1041e5a383932a620e6c03e82b319ea568c40f810682330a7c312831c820f591440340c185ea262c0608106822f389c47e8f7081c70604b978cc70a65017e22f805f01af19fc03e405f88be4a9495384611fca45bc01994010232354201cc00f0e6e00e422f846108aa017c7f292a525224a9c06b85e501c61ba41b292a525223f94b1188e9103650048b740e38be6240c71a921925420d8c1b2925722de00cc9a4831f03e9017e01c805f022e1494374800f08aa118422f81210f8a59d4090835d06ca1eb4071932920261c1497d41178e16048202fc03900be0d8c090405f8072003c02f845508c2117c39b81210f8a1eb42f289031c6a038c994901325f648f498f803306e9038e3a6900f12624bdc91d931d079e0e64b5e40d782420c5c954405f86ca0482028c14b10a100e6007805108be118422a811701c6122c24280392612423480892f900be0d948d28d4f01ae266c0f8852d025d00e600784850916045c22a846100723ffc977813520ed00e6007811701c61794242848b08c21cdc2f981271ef640141b28fad180a00e409e4127801e038c2458127006600bc1b29042824f003c242848b024e1dbc84041278be6003c08b80e30916179439b812706ca410cb3d813d94761ba434386c2824f003c09a811681c7003c08b81270e921184071848b090a424409a930c824f045c2308fe5091612148318135252d045e9538117090a4c2a08bc45525f61184809845f26520144245908f005e049c8d38141022e0d6491e4117815200bc02f8419027a07c42c096470fb61ee40ed9627022e4c7a09ec0a92e5e04f498f83e703b60f5a0a0d32903420714a1b927306ca26d209ec28d2e5e060498f813d0d221f02093c05f2d7a266c6a781a1027a4ea2090c905083d046636e881281d35cbc44f8c8881c7404c5278fe4819f05e449a400f801e116c01ec67f019e41a401e92d5000e038c14f917e81c70c549d397a3102a204c201883511c20ccc72486110c2a04848e885ed0dd23fd41598d6524c6027449340cf807a0c5496a80cf000e038c183917f01d20b4c8e885f50c22237c474935110361272074c0e3250a0c1c8bf803d05ea4b5400380cf25ae0c547658ff505ca2c2c019940105561cf4409840711c218441c985b70be217bc6a8873f07ca0d841dc8b15145e30da071d2d5007a001c06792d7062a47e4071917f283a4ee2071c2d9059a3fd440e91d0819f001c14f80cf05d6001a067c45d001d00f6007840f000e01f48bf830b062607cc01e82eb05c60a640218d89273220441a183730dca04ec911836906ce2cecb3a92d0807b01f48bf92d5001e033c88b803d12aa) (ReplayFast.packedGroup 6 0x14e232845f02aa02bc029892b00fd014e22f8021015e18b4232815508b6186431480e90a3e030c0378053092d03a63148a36815f18b4232845f02aa186401080af0f5e227c4a540af88be0084057862d08ca055422d86190c52227c061c45f01860b22057c02108b618a402480af016f1ddc07140af8c5a119422f81550c324f4416294e50332599444680be812b314422f8095092e0254489845b0c52008407780491256038a04ac68f0c4218640108c4701de0124244940b01d101fe02485ff0c5a085c108809503fa02dc110820080a702541094021838a18b4296802108ca117c0aa85ff02f600940bb817d0e5e089c0298227037e06dc0bd8491092e02bc2a6815e80a707b431e8dbe80430714316834d0c5a07140df846508be05542ff817b0c4208943bc87770f26149c2968dc90d1e03840138049019214c4012805b02ee079c029822118f22e6c0e7810d004202e45e28a6b01422872010c0210256052c0cd4053837e18b4232845f038a05540bd80e103ce08840e7852d1b921a3c06485ff00b60b1403f89cd00a5052e0d48b1e80a729ac029812b03f20354364814a844b4f441628325111a04fa051c3210eb9022e13680a2808311c4020808a84475a0c853421f96de2e04575846d1741018e564806280532b2401440c1881e03020b7cac902dd03a620780e882372b2408d40b9959202e2065cac90195086e20784ca81632b24058420795922892015c40f0055081620784ba83ff2b240ff40bf881e02fa101c40f079507ee5648290816b2b2405a41f995920e9a044c40f011102ae56480aa83ef103c52541f5881e1f420f7c40f0fbd07ae56482ac83d3103c21d41e7881e290a0f2c40f1781078e564826883bf2b2457241db881e1b920ecc40f19d9075e207892c833f2b240cf41d395921ac20e8c40f19250726207847c80d32b2403441c7881e25f20dacac9171506ce207860e835b103c1ef41ab9592295a0d4cac903ed0476564811c834f2b245c441a5959213120d0c40f045106765648bbe83372b244e140db9592036a0cac40f1019064e20788068323103c28d418f95921c5a0c4cac92efd061e564973e83072b2456a4181881e0f820bccac92e8105d6207876482e72b246614171881e063a0b4c40f0335058e564828482bb2b24548415b95922a120a5cac914e505165648a8a82832b24544413f881e177a096cac91519048e5648a6481ab2b2454d40a595922a02051cac914fd024e5648adc81232b2454e407d8bc618c2031ca6f02ce2a0202bc13f1f4a001402b8053027e3e947e5829f00fa186431480630802015a031cc5112562a4c2f1806300fe04b418380930f0a2e2a03ec13f00fa3e9202bc13f01ae3e92029c13f1f4a0d6409f8fa501220d6c7f780051f9604bc37780a300a63f9407d840f014a183446f88e50f7223ac3fa8fe70d46057422a8fe12872139c283843f088a126c02b84811fc5029609785f308aa3f82051c12f01f63f7c4a796f10b7256d2048c02501223f7c4a7814101f63fbc27e8145091202447ef894f1fde03ec27e8fed27460514234887b0fca05042ae8d1b1ee61e146bf80d52d22029405181f90c6e052c14d88bf11a2350c0918fe682973fb47f780fb01223f7c9d1887511e205044a784fd10e2051432c87412d2218dc31a8f730f0a35fc05284691142157468d81231fce1a743b3850d0a8622e413141459fda3f7ca6f8fe2812305047f680fb1fca122c7b9832d0f0a12147f19393093602420a0c14108be3f7a0a0cfed1fd203ec09f8fa5129e13e4215887511e2340c1ad8fee827f291c22f8fe5148e3fb4bb9812f08aa3f842438ecd1e6e3f8a09ec48d0aa2125a09ac4851fa104ce2308fa5026240f48b7848b090e45dc8b9845508be04bc8b6916b12ae0674693413181920c4a097c0d722ea04c4230812e82634acc06b813105ca0522098c67f000e04c47f580d722ea0bac70d933f0c72121c94d413181ae45d4097d64f2515048e67f8490805305ac1158a5f1d7600a469b8be2822345d49cd91688217126c74a40f99cb613c427e913281331a0c085405b84a6003cb27800f013203e433f94f902464a9c99291a7226e016c1838005024e00fc0648d41240631449398111265a34ec202842b01de12245f18b5710e24c2c3a1826129ea282a091c67f004a003c04c94f90222048c0978749156600fcbac80051a823144004840517c504be33f916f01f6016c183803f187e47c2091c67f2352173402d8307007e30fc9024111801e026433f94f91582044402d8307000a314455d84051a8209ec077816b14d60f6c72d86af17c5044641790aa8133026408882530cfe0094232800f152604cc09788f511ee21e440d8c3d024504be9dd86590242122409f411184a6003c54981332c9e469a07cc67f01f2117c00740f982221574a7c812702421d8407c8bf4822319fc01281110132012454981330aba53e43b080ef140214b4ba4411195260264099855d0cfe53e40128111024204bca8991a71f5a00d4559412f8aba19fc012876129f20264077804909ee13ac500932102ea54a2093c0250cfd026604c8312824723f47d6412182420cf207ed64f001d026633f805b800a016c232830f08be103c0aa8137092205141c780be80b70a9c30c979112564f443368f490bc60094316800508be)))) (q (q (ReplayFast.packedGroup 6 0x4f44a5589ab28be271c02d83450051016e022806d002a0084232874f011a52ac4d580250a5a016ca7c8b85017101ae6e4801480530054296862900b601b4a7c8bc5036a12dc4e24015805218a40358014815302fc8c48749230d011633f846500890236a7c806e808b19fc0298044810b1224061404584f6011200ac0150a6501861838370808b049c030806b00890186a7c806f0cda01841838027016501aea7c956900dd018633f802106e10116030853280771d3437e403786c600941b2800b006e00ec022806680770d9401d4045811e0d8c22e8045006e00941b281f705c6011c0b1800d033e0d4a023cc75016e103201dc461006e32ec24780df09225ae41884037806e02740ce403786c600941b2800b85d60672004c009001649a48b08d2d24d5002e004800324d6002c8f58037059e0b748e2811324d100de007800b23d6019c04a806f08ba52749308419006e49a433f85f30a5a05cc0d283150c761954476828b26ca1aac177926d06b649441e49212806f178c0ab400b801e0c1c005905d024a011c928829f09220314033806f011a05c407b96012b4e0bd422381a880170c1c023806b059e0c34bb0806f092204dc22e832103a206e2004c46100073f4c01b8fd71fb6015c3a6800b1fa202147ee8003015200ec0048fb909f6241c3118d2f1f7a14d41078fd4800702147ee8fdb00163f4431c80371fae015c3a68fa3085e4d7c00480e92caa23b47ea800310fa1ea4516403b810a02a40048307007502a60058037004e124a042cfdb00163f4401b8fd700ae124c0428009085e3e8c05483071f7102a67ed80371fae015c0058fd1010a00242178fa30e9a065c1ad8fbc810b00dc0058493004a009c03ac2eb0291002e02b80371fae002c7e68fdb090e02a47b8403b9fba3f6c01b8fd71ee2211437d403780ae002c7e68037090a3f440128fd909163dc47ed807519223e8a01bc00b1f9a122c01b8fa31ee2002c7e68fdb192204d201bc00b1f9a00dc7ee8027090a015c7e88f7100163f347ed80750e923f646e78457010900de01d800900163f347ed8f71006e12147e8884514d900ee005848b1f99002e7ed803b01e2002a01dc03b00ad03c6013836a8077109c1b7811710ea23c400593b706ca3f72005c4270076002c02b403b884e00ea005c0091f9a3dc4005843110f61f94078403b9f9a2864004803b1fae015c27c80f2807712247e886391f9a00ec0138bc31b0100ee2448fd10c723f3400496851a91002e7b88fcd007613f427984f91fba3f547eb80250d2e3f64216887110f61ee443e87e50282141c28a8fcf0be611140058a5900ad0506270967f0a6a34647e840a9908a2df203ac461090a3f441ff80a927763f3c47688f511ee23bc43e87e3106e23847038a59093200241ac80751c923eda03ac0750c0e51749d682cb108a3662096c61d07760252091c3af043504361d182048213179471a40e58b8a039206cc0d900dd03e614383fc81ef05ec0a3402380460422074c4ed07f503962ea820281b70ad414440d5894a0762045c0db04e2022c0fd40cf90062fb2065c173073601a2061c1ad0b1902fe0999168816307cc06740af804a0baa053c43500a901be037814881333004ac0813e80df001c02980070cfe001c05780070132178c19283b700dd026600380991a22029c057d431015d029e19280be81330c2c0f9971b00df0264053832f000e31440368bd700de32d425b81f8814f029c6288006814f052423280990fce01b409686630292188434780a7012a05ac0a2879d0c1602bc4958e2b002a50c40ae8325153e1b2c1db81410356133c340838102461ebc46481b303f2032ca4940af88ca100204cc099176602540b580af0162001a05ecf0d119a2444423879b07320614a9a80e503623afa058c79b02b609bc6e4868f2aa631445778bb916a212544668e9b000a0c245d340af81322ecc0ad87e7015e01ba04cc15b012a05aca0587e717561e74136852d0cfe2bbc5db860b00b604ac9c7851f013102be25b806d1759029e5f18bb9065e035204cc82102b9025613d800680ff0c9c38e8251049d01ce07c800e80df016c3f340618cfe005622f846502aa18b430c852700de01fc164801b058a3d2452989d5004201cc00a851f08b61884036892b0382147403081c7147a123410a89aa80c30b144ea816303fa0f54a7e806080ff117c23281550a3e116c310861900da4eb45a08dd32b221a8c0c886670d021ec423f8351038e12340cf8163017901be22f846502aa147c012845b0a4e188430c862d0a4a01b40bf806f275a2d046e981910d460d444d5830701da5d22037c05b058a3d24058406d8cfe53e41a6802500da188405f845b040501b6335801f2df2094c036800500aa029c0e4406d804219fa029c0250f9600a429681bb08be116c310861908ca0084316892b1c56026400283a502060c4c18580ef00aa0b1408a815914ba0794b7f4029804a117c31086190e220e4c010862d0c16014c002806d0a66145c3e581032b22083c333819101ee026418587b11a22598c6c5848d0aba29ac014406d80a60094010851f0839014e002862100420094069810300a6199c1db830b069219b4b3740538e2218b4036845b196a10f2010c0210c52188422d809500a60d7c189862d06aa0f1401280ef00925cbc21e81751969) (q (ReplayFast.packedGroup 6 0x70c20b80432e3e122410e84652342469c8cb9519234a1a242148639019a515a01cc037235213dc33897b92345002e0058037800e003a005c00b006e4cb427e8030806f002c01f8045004f00dc6c0400b809244dc2e690ab008a002c01c804d2a26009c9d3404d8cb224e447b400b801642aa022c465226a00fc99593a310f6206c02293492349011623280d6801703f4003c04f0016117c0248007090e122c219846105ca011402680310e1611541d983a307720c2c029806300ba468c991846f25ed018e85591371a2a44aa02ec4ef263e4a8401d91a080a71a5c08480a30586044c07980f9017a03da026c00b07720e8c1dd83b30092001c24580ef0ec20484011404588c2014c00540278d5e58a2011c14300f6019403e806d1956016c251400b88be012402240078092009c185845f090e0134230843308aa008c005815d004e03bc0268433090e0c2c22a8023026a1184070845f0916051c0038275025a5574093808b05ca0604b8681190556054c0234007804e03bc0268433090e0c2c22a8023026e04d4245842702be04741f4800700b9009e013852d08c203bc185848b12260b0c22f804506c60184040806302160bd440140818586122c489845f08c202da031c45f01de009c230852d0586122c489804506c601840278081028a059c0a5406180ae03ec018812b00c501162308074804f0c2c230852d004e0184018804f0a5a118422f80ef0916244c1618081016e055c0a5402781de0134ba48045004d055e0b380f881032c2c17282ab0916244c16180ef009a00c4017c081016d001e243848b005e001a0a4c4650021032e06581468173162c65f8148816f013c17282ab006201d406480ef01da02dc58580ad87260eec1dc80c10156016c0ab816b0ae208343ff87fd100224444338925121602b405c416b80fa01944d7806c816f0eec1dc83a30156011a040c3bb0772030402d815702ce02045a680b713b601f20afc16518e204dc2b8811c82bb0ecc027415b8eee060201bc5b71ca1005600a8036801700540054157802a087a065c0150195055600a83f480c700540314153802a05ba08dc0150235053e00a820681cf0054073414d802a08e20a5c01503d5052600a8c0e828f00540ef4145802a32a20a1c01503a5050600a821880d30054034411d802a047209bc015034d04d600a81a4826700542c14127802a067208bc015124d045600a8c60822700540c7410b802a062207cc015030d03de00a818281eb0054b9240f3802a05e2078c01502e503a600a87b481cb005461040c7802a2c12062c0151849030e00a8b808173005464d40b7802a2c32059c015185d024600a80908153005460d40a5802a30b204fc01516d1024e00a8c14811b00544e94085802a2742040c015164101f600a8b4e80f7005464e406d802a3172035c0151861019600a8cf880b30054615402380b20394adb8ca50045017e024830a80b7005463b4049853e013a018c01500f500be2468d2d005e118c98993bb11da23dc43e881b26924d6c24d8459260100be246802f12860ddc803402f9a5a00bc80c8457200100bea00812b102a20d44788335090e005407793bb0cb202941f49298800f118400a8fb108be0124018802f00ea001c857904500a703bc022404988be11548d191b310de4642022c1c506c600440b0835f113e0b941a983bb07660e8c189848b055602ac3b08047064210cc12d80450b42058a023c015030e05e44d7818e808b11541a9801105ca0aac65580a30d0e0124022804708a1012600a8c770265011e0558161008a048402f8c8316e226bc49140458532206444e801518ee12fc0958056804f03840778049038a5cbc1b18027002205840378095008e31e4185846705da0be4219827503d20114a058532809f00540034047812a01bc22a80ef00920714b97835506c6009c00881612d0231e4185814f029a0bb417c80470c0e1134af380650a65011e04a806f0bd604fc4e38843008a502c20883a10a660214b7582bf076204f40d04045802a07fa014c5b102c50086a1294112c02011a008c01508be0044013804f092e124401085e3000a116c014806f012a01f4ba694711962050c0e685fb010227a40714029853e0042010c45b2b6e0a7c03740118626116c22f8025004200a40228011001e3eb48d4919722de18e407a40118022014c7d4810b1f55014e0958a0511fa25ac31c887512ae027c8cf40119f4e45ec054917d02564df424d8010808b005422f802508b601b403d964f00a6011401989431c364ae42db80f8808b015c7f88ff3276e18e424d88ed018e3482014c45f08b600a4035806c8053117c22d805b234d008622f802508b61224046802100d646ec8c38fb3232a46d427b812b12fd008601284890ec2117c22d80290042593c1f6804480430054244845b08be009432c809311ea23cc095887911d6015c5bd804500a613440108ff6805300543b080b311ea21e40148fa7015204ac04940b38cb202cc68187d322f102ce8b98749236d023622f8025001e048403691a71f5a46a48d18035073e3bfa036c45f01f901aeb278ffb12864b0202dd1871f66190c8ca40539ffa250c96140459ff2250c95f402991fa335c214402182a633a40e2811506d1005633f805308be005401084650e9e0094035804509221864310806d011a) (ReplayFast.packedGroup 6 0x31c001806e805f00440528021018e0244037812b00070e8c001839b005314ac059401183e21cdc048806f002e034400840218a621cdc014852d0149005e0108143004202a400b8091010a02340728115013e3c940ea81250d910086010802f00de02941e08018805f5a5c037401f803e00ba018c12d01e600bca82806e805f00bc037967101c900be20180f30122100c07c839b0b16027c0d7833a803f007c03783b9005d007e014806f053e162c013879b0d4e0cec04f80e50e56233448884c901260bf40548131003d00be006978c8053009c00c8142804f0064010c06b2ce201ba00fc3e303aa028419d40198122004400bccbf00dd004604f856f00de0064079829f00220e4c1dc80f9023e55340104011803203cc06c856f04de01bc0138017025602340728003003e0e5c1cd809301f2041c00885a8804f01bc14f80f30ade1cdc0a68669119a046c4888313021a044c05e80f9029e1b3403786f30c162b3200cc06f07660364b3397350eea03b402f840b047e090c0138017104612cc2258018804f01bc1d9840b047e599c14f87751ab215bc13787970e6e053433488cd0052009c581402980de0ecc205823f2cce1ddc14f81f32e6a03b40c0877504de00a41848027182500a603783b3081608fcb33829f0eea3074013cd1107ba30041a38d5b03ea0baa010c06f182e0a7c0948313021a044a00bc4b70189004604f80850cc202a2006c04f029200441d9804900190046008804f009200040a482ea80230004024831301de013c1a981c5002e004419082b504b600540b14011809e01240084017838a012418980ef0156013c1dd83a302c2011c155801180220b9200ac04f2e6a00d4018940b000e14ac28f852d000200240248021002a00a401780172c62009c01b82f500b500de07d80610135009e0008007006a119c29580090042170c28f8071004d00be004940b006a0124018802d01de00040278b0b05ca0aac017402d800201d2014c00106c601d2010c009006a0124000940b0042058405b40218a3e012401880070052001c01a800108ce00c428f802106e2040c2728259005a16bc2d897470642316412e40358062001c295851f000200940088037006a00a201bc04b060e039c2f1807e806b013c1b882d5083a00b633a8f9719025192014c41d00e5009e0008007004a119c004852b1866147c13c94730b0e03ac06f816d0eea12340ee8b2501aa120a010c5eb08ce2db46758440802b000401285c3137d003600082ea80175e1409a40038002000a004d4e30486161416184210f4a25ec360875f03de0a0c09e400188ca118422e804f011e00b407080490012593c0058035000200348d9848904623a548cd400dac9e01240068a3f085216dc43a88f10fa60442006c4f909d642c40ca91ac8003119422e804f011e00b407080490012593c00580350052009c000803f0042003485396830be63cdc46f90a90f721224222943b0a0e2f9a006c009005a593c005846508c21174027808f01c2012401a8021012e02740148195126a00348c7915912ce01dc244801523162d1441e400dad064da40064021947e16dc9cd4015a2c62cec1b98021022d003601680e1009e023c0ca800908ca1174024964f001600d4013800100520b8c0778097013a17ccb418f2b1e6e110c9cd88e30c66126447886590e6e00dc24491530722067c00a85b1001900de027809d005a03bc070808f032a0024b27800b0092025c014845d08c25bb45888483002a213405d81d706160084295805b001a54fc55288c7022d00d6b2791b9232a5a0c2f9895f11be239c9cd803f0f7221e4859893f032a46748d7848909d646d2004c02908ca01e40048461001e013c01680e10e4201240478097013a117401e80372dda00d4ad1810d2cc60d4a01ac0ef0092045ca0897ab2cce1dd43bc830b081608fc1218019096653f403480f1026600d48c24037801203bc0248037022e5044bd596670eee1dd407184bd011100de244855d00920b8c00480ef01c20324ad182bb096a00dc0aa80ab068604340c081db0f0e12b405a80cb0b6216142bc8031055e1b9c02d836d039e082c35387ff1156055c282403782b6599a016c0490625002e024800a8053072c033846108ca0b4c16c8029001e593c00591a5229e021c69e402988ca118422e802d01920b64169808f012e072c03b80e101de00dc01c816106c6065415083b300622c442448233007600a40f1403b80620e8c1d983150182207c0f485330b0a02b402d80dc807300e401d82c1237204bc2168d8110ea18e4478919b0fa612248d9403b807200ec8a88977216500ee021803b0912009c01f90a71e6e42a2021c04301f6258c27c811080871d343e98d6d11de13e44708222807712e44b290ae8073461c8a6917b230a02fc7958e490c72238c8be88f109121f4c8c14037ac9e00d408285a2806b4ba4097803b1a2a4b8c24492ca805b0b64189400b809e001c007845d005a4634005802512be4692016c0351f5a002cbac8363006a3eb404e918d00161a9cbac8001005a333416b91a50be6469cb41939b01de0f4c46f88e32e5e456c3dc813b11e2468422280510caa1964275916f004214241f286350e8a0e2c061400b801600dc8d080ef1b3500de8d48689006e00e402191a3234e1d1c01c80370f8646a2021c45d231a))) (q (ReplayFast.packedGroup 5 0x6c00e803d0316043c0b2858d003e033a005c027004200d4014802b098e008a004c009002a170c619800b007609e40184033800a0044189805f03e6040c02783a30002001c17280410a6603bc076816302d2036c01988b5006d010600a851f005213940074011959a013a005c3150021000e0058002802b0054001403f8232000a01ec139000500ee18a8a5a80730c540a54037862a196a01ac315028500ce07f8002801f003c33a4031862a06f2017cc79000500ae18a811280530c540854027862a03e2011c31501ed008618a80f2803f003ca41401d8642000a00dc3230005005e007914e80274634007c04f001a003c14b8001002602bc1b6400fac9e005c00d800f002e000400e8ffb05aa32048eb401b803a005c0008ffb0066006a00ec00d00020a5c00b80412692206443c8b7b003a5dcc14b8001002e01049a4881511e2015c9dd8ff309121f4c7fc401d803a0a5c00080170082543a00ec013003a0094081401d852e000400b804100374d2440a8835002e000414b8467001e0ba40958d98802f001c14b845f00024cfc17240138026001cbb94013809e006c1ab82970026005c16a835507660e8c1dc83bb0c1631e46eb8dcb0c4e005422d81f5069632fc14b80011bae07ccad380a72c9e00ac0f4800f2dce051c03480f100b60504267401b802e004c000829705c20adc00d86990bc2375c09f401b852e0dc414b801300020b8415a80b0803300340128370802f013c14b800100260bac1ab85eb05ca0d5402f80a30696015462d401380de004c1dd83b307460ee414b8337002e182c08580f901e6044c104867901ee1e5400480b90045005e000829712b1004e037800100320a5c17582e10bfe1a642f0813f002e0b2c14e8013003a344414a4017852e000400c835d002e0b8200cc29706e2054400082eb05c217fc00c82cb0036017c31381590132040200cc29706e2000417082b90161005e1a08001052e015400b80e117fd005e1c28180802303e408980f30296050cb7d810a800701bc008969700050046052806f002200641e0800380060392008c0a50006005c0088c22802f01bc1e080270149000e001806b00120294008c06f07f2007c01840038022000c04f8021018e0244136833b002e02cc1cd86af188602a438d83e50aaa159420a8058802f14ac008c003013e0084063873700de029400b801903c2560419d818d119a1fdc14f8e8f02460eec0c98093034601e403a40038042031c0018093072a0044aa680a480230084063833b2dee00a2001c0110042031c037802f000601e414f978b05d602cc22f96f707361f62008c3a300dd000e00880a50042) (q (ReplayFast.packedGroup 2 0xee41d1810315c6003c02080290a66141c00180171106004a000c001000a017c02783192e6900160ae800500025e2c04a4005800a01240164005801a001400880330d4e034c02f8007009e0e8c00082e5001203bc076800b007e009c0108029005600e407a8082801707cc299816902c6017c074800b005e) (ReplayFast.packedGroup 1 0x4900060064000400382ba0034027800108b6017c313861f0c5e0b5416d802508be)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38303 : (runProg 6 (evenMask 217) (s38303,get4 s38303 0) p38303).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3906 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3914 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 51] [30] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h20 h24 h50 h56 h86 h88 h90 h94 h100 h102 h104 h106 h108 h118
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s38303 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3456,Z6852,(R u1 Z3 1)⟩,⟨Z689,Z4524,(R Z7470 u104 104),Z689⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5303 u20 20),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2632 113),Z6220,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),Z3645,(R Z7009 u104 104),(R (R Z164 u20 20) u36 36)⟩,⟨(R u79 Z793 79),(R Z4765 u56 56),(R Z7688 u94 94),(R u79 Z793 79)⟩,⟨(R u102 Z1906 102),Z5730,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R (R (R Z2909 u88 88) u104 104) u118 118),Z6454,(R (R (R Z2909 u88 88) u104 104) u118 118),(R (R (R Z2909 u88 88) u104 104) u118 118)⟩⟩,⟨⟨(R u79 Z331 79),Z3843,(R Z7118 u94 94),(R u79 Z331 79)⟩,⟨Z1063,(R Z4936 u20 20),Z7791,Z1063⟩,⟨(R Z2158 u44 44),Z5942,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u108 Z3107 108),Z6591,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R Z507 u106 106),Z4116,Z7251,(R Z507 u106 106)⟩,⟨Z1375,(R Z5145 u56 56),Z1375,Z1375⟩,⟨(R u102 Z2383 102),Z6092,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3254 127),(R Z6729 u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3505,Z6882,(R u65 Z27 65)⟩,⟨Z719,Z4644,Z7589,Z719⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5461 u56 56),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u100 Z2685 100),Z6256,(R u100 Z2685 100),(R u100 Z2685 100)⟩⟩,⟨⟨Z194,Z3697,Z7041,Z194⟩,⟨(R u86 Z903 86),(R Z4835 u56 56),(R (R Z7712 u94 94) u104 104),(R u86 Z903 86)⟩,⟨Z2001,(R Z5817 u106 106),Z2001,Z2001⟩,⟨(R u113 Z2956 113),(R Z6500 u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u24 Z365 24),Z3875,Z7136,(R u24 Z365 24)⟩,⟨Z1167,(R Z5009 u56 56),(R Z7822 u104 104),Z1167⟩,⟨(R u108 Z2274 108),Z5990,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u63 Z3140 63),(R Z6623 u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z565,(R Z4204 u20 20),(R Z7272 u104 104),Z565⟩,⟨(R u90 Z1421 90),(R Z5190 u56 56),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2454,(R Z6125 u94 94),Z2454,Z2454⟩,⟨(R u127 Z3291 127),Z6751,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3560,Z6908,(R u1 Z45 1)⟩,⟨(R u79 Z743 79),(R Z4681 u56 56),(R Z7621 u118 118),(R u79 Z743 79)⟩,⟨(R Z1787 u36 36),(R Z5605 u56 56),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2719 49),(R Z6308 u94 94),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3742,(R Z7066 u118 118),(R u65 Z237 65)⟩,⟨Z963,Z4881,(R Z7739 u118 118),Z963⟩,⟨Z2083,Z5834,Z2083,Z2083⟩,⟨(R u90 Z3009 90),Z6535,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u1 Z411 1),Z3958,Z7167,(R u1 Z411 1)⟩,⟨(R u90 Z1262 90),Z5047,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2318,Z6018,Z2318,Z2318⟩,⟨Z3188,Z6659,Z3188,Z3188⟩⟩,⟨⟨Z605,Z4320,Z7331,Z605⟩,⟨Z1438,(R (R Z5240 u20 20) u106 106),Z1438,Z1438⟩,⟨(R (R u49 Z2524 49) u50 50),Z6159,(R (R u49 Z2524 49) u50 50),(R (R u49 Z2524 49) u50 50)⟩,⟨Z3323,Z6808,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3604,(R Z6982 u94 94),(R u1 Z100 1)⟩,⟨(R u15 Z760 15),Z4732,Z7643,(R u15 Z760 15)⟩,⟨(R u108 (R u100 Z1859 100) 108),Z5659,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u63 Z2824 63),Z6347,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z3794,(R Z7100 u104 104),(R u102 (R u86 Z283 86) 102)⟩,⟨(R Z1017 u88 88),(R Z4904 u20 20),Z7758,(R Z1017 u88 88)⟩,⟨(R Z2130 u106 106),Z5855,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3061 127),(R Z6562 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z459,(R Z4040 u56 56),Z7228,Z459⟩,⟨(R u90 Z1329 90),(R (R Z5070 u20 20) u56 56),(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨Z2351,Z6056,Z2351,Z2351⟩,⟨(R (R Z3228 u94 94) u118 118),(R Z6704 u118 118),(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4444 u106 106),(R Z7397 u118 118),(R u79 Z647 79)⟩,⟨Z1499,(R Z5266 u20 20),Z1499,Z1499⟩,⟨(R u113 Z2569 113),Z6195,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3376,(R Z6830 u94 94),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3463,(R Z6861 u118 118),(R u1 Z7 1)⟩,⟨Z694,Z4536,Z7483,Z694⟩,⟨Z1629,(R Z5308 u20 20),Z1629,Z1629⟩,⟨Z2645,(R Z6227 u118 118),Z2645,Z2645⟩⟩,⟨⟨(R u100 Z174 100),Z3663,(R Z7016 u104 104),(R u100 Z174 100)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4772 u20 20),(R Z7693 u94 94),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1959 102),(R Z5737 u106 106),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u49 Z2920 49),(R Z6468 u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3849,(R Z7122 u94 94),(R u79 Z341 79)⟩,⟨(R (R (R u86 Z1123 86) u88 88) u94 94),(R Z4984 u106 106),(R Z7800 u104 104),(R (R (R u86 Z1123 86) u88 88) u94 94)⟩,⟨Z2203,Z5960,Z2203,Z2203⟩,⟨Z3112,(R Z6596 u118 118),Z3112,Z3112⟩⟩,⟨⟨(R u15 Z525 15),Z4140,Z7256,(R u15 Z525 15)⟩,⟨Z1388,(R Z5169 u56 56),Z1388,Z1388⟩,⟨Z2390,Z6099,Z2390,Z2390⟩,⟨(R u127 Z3258 127),Z6735,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3524,Z6889,(R u65 Z32 65)⟩,⟨(R Z723 u94 94),(R Z4656 u106 106),(R Z7595 u118 118),(R Z723 u94 94)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u50 50),(R Z5496 u56 56),(R (R (R Z1733 u36 36) u38 38) u50 50),(R (R (R Z1733 u36 36) u38 38) u50 50)⟩,⟨(R u100 Z2690 100),(R Z6268 u104 104),(R u100 Z2690 100),(R u100 Z2690 100)⟩⟩,⟨⟨(R u1 Z201 1),Z3708,Z7045,(R u1 Z201 1)⟩,⟨(R u90 (R u86 Z908 86) 90),Z4847,(R (R Z7717 u94 94) u104 104),(R u90 (R u86 Z908 86) 90)⟩,⟨Z2019,(R Z5822 u106 106),Z2019,Z2019⟩,⟨Z2966,(R Z6510 u94 94),Z2966,Z2966⟩⟩,⟨⟨Z371,Z3880,Z7144,Z371⟩,⟨(R Z1177 u88 88),Z5032,(R (R Z7830 u104 104) u118 118),(R Z1177 u88 88)⟩,⟨(R u108 Z2278 108),Z5995,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u127 Z3154 127),(R Z6632 u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z576,(R (R Z4228 u20 20) u106 106),(R Z7277 u104 104),Z576⟩,⟨Z1425,(R Z5210 u20 20),Z1425,Z1425⟩,⟨(R Z2477 u44 44),Z6130,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3295 127),Z6755,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3578,(R Z6925 u104 104),(R u65 Z66 65)⟩,⟨(R u79 Z747 79),Z4694,Z7629,(R u79 Z747 79)⟩,⟨(R u100 Z1797 100),Z5630,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2743 113),Z6316,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z247,Z3758,(R Z7071 u94 94),Z247⟩,⟨Z967,(R Z4888 u106 106),Z7744,Z967⟩,⟨Z2090,(R Z5839 u106 106),Z2090,Z2090⟩,⟨(R u63 Z3023 63),Z6540,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u1 Z423 1),Z3980,Z7171,(R u1 Z423 1)⟩,⟨(R u90 Z1268 90),Z5052,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2328,(R Z6023 u118 118),Z2328,Z2328⟩,⟨Z3195,(R Z6667 u118 118),Z3195,Z3195⟩⟩,⟨⟨(R u108 Z610 108),(R Z4344 u106 106),(R Z7344 u94 94),(R u108 Z610 108)⟩,⟨Z1452,(R Z5245 u20 20),Z1452,Z1452⟩,⟨(R u113 Z2528 113),Z6168,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3327,Z6817,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3616,(R Z6994 u104 104),(R u65 Z116 65)⟩,⟨(R u15 Z764 15),Z4740,Z7649,(R u15 Z764 15)⟩,⟨Z1871,(R (R Z5690 u56 56) u106 106),Z1871,Z1871⟩,⟨(R u127 Z2837 127),Z6412,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u86 Z290 86),Z3800,(R Z7105 u118 118),(R u86 Z290 86)⟩,⟨(R Z1021 u88 88),Z4917,(R Z7766 u118 118),(R Z1021 u88 88)⟩,⟨Z2135,Z5859,Z2135,Z2135⟩,⟨Z3071,Z6567,Z3071,Z3071⟩⟩,⟨⟨Z474,(R Z4056 u20 20),(R Z7238 u94 94),Z474⟩,⟨(R (R u90 Z1336 90) u94 94),(R Z5099 u56 56),(R (R u90 Z1336 90) u94 94),(R (R u90 Z1336 90) u94 94)⟩,⟨Z2358,Z6063,Z2358,Z2358⟩,⟨(R u63 Z3235 63),(R Z6712 u118 118),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4460 u56 56),(R Z7423 u94 94),(R u79 Z658 79)⟩,⟨Z1516,(R (R Z5289 u20 20) u56 56),Z1516,Z1516⟩,⟨(R u113 Z2577 113),Z6200,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3413,(R Z6835 u94 94),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3488,(R Z6866 u104 104),(R u1 Z18 1)⟩,⟨Z702,Z4552,(R Z7567 u94 94),Z702⟩,⟨(R (R Z1656 u88 88) u94 94),(R Z5312 u20 20),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R (R (R (R Z2670 u20 20) u36 36) u50 50) u56 56),Z6232,(R (R (R (R Z2670 u20 20) u36 36) u50 50) u56 56),(R (R (R (R Z2670 u20 20) u36 36) u50 50) u56 56)⟩⟩,⟨⟨Z179,Z3670,(R Z7021 u104 104),Z179⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4778 u20 20),(R (R Z7698 u94 94) u104 104),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),Z5743,(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨(R u49 Z2932 49),Z6484,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z349,Z3860,(R Z7127 u94 94),Z349⟩,⟨(R (R (R u86 Z1127 86) u94 94) u118 118),(R Z4995 u106 106),Z7807,(R (R (R u86 Z1127 86) u94 94) u118 118)⟩,⟨(R Z2212 u44 44),Z5968,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u108 Z3117 108),(R Z6604 u104 104),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4164 u106 106),Z7261,(R u79 Z543 79)⟩,⟨Z1393,(R Z5176 u106 106),Z1393,Z1393⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6104,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3263 127),Z6739,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3543,Z6893,(R u1 Z37 1)⟩,⟨(R u15 Z730 15),(R (R Z4661 u56 56) u106 106),Z7604,(R u15 Z730 15)⟩,⟨(R (R Z1737 u38 38) u50 50),(R Z5507 u56 56),(R (R Z1737 u38 38) u50 50),(R (R Z1737 u38 38) u50 50)⟩,⟨Z2695,(R Z6286 u118 118),Z2695,Z2695⟩⟩,⟨⟨(R u1 Z213 1),Z3719,Z7050,(R u1 Z213 1)⟩,⟨(R Z941 u20 20),(R Z4856 u56 56),(R Z7729 u94 94),(R Z941 u20 20)⟩,⟨(R Z2027 u104 104),Z5826,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z2986 u50 50),(R Z6520 u94 94),(R Z2986 u50 50),(R Z2986 u50 50)⟩⟩,⟨⟨(R Z400 u88 88),Z3885,Z7151,(R Z400 u88 88)⟩,⟨(R (R u24 (R (R Z1204 u20 20) u22 22) 24) u56 56),(R Z5037 u106 106),(R Z7842 u118 118),(R (R u24 (R (R Z1204 u20 20) u22 22) 24) u56 56)⟩,⟨(R u108 (R u100 Z2288 100) 108),Z6000,(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R u127 Z3165 127),(R Z6642 u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4241 u20 20) u56 56),Z7282,(R Z590 u44 44)⟩,⟨Z1430,(R Z5216 u20 20),Z1430,Z1430⟩,⟨(R u108 Z2493 108),Z6139,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u127 Z3299 127),Z6760,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3585,(R Z6964 u104 104),(R u65 Z70 65)⟩,⟨(R u79 Z751 79),Z4708,(R Z7633 u94 94),(R u79 Z751 79)⟩,⟨Z1808,Z5638,Z1808,Z1808⟩,⟨(R (R (R Z2774 u38 38) u50 50) u56 56),Z6328,(R (R (R Z2774 u38 38) u50 50) u56 56),(R (R (R Z2774 u38 38) u50 50) u56 56)⟩⟩,⟨⟨(R Z269 u38 38),Z3763,Z7079,(R Z269 u38 38)⟩,⟨Z1000,(R Z4895 u56 56),(R Z7748 u104 104),Z1000⟩,⟨Z2104,(R (R Z5844 u56 56) u106 106),Z2104,Z2104⟩,⟨(R u63 Z3035 63),(R Z6544 u104 104),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4004,(R Z7186 u118 118),(R u65 Z440 65)⟩,⟨Z1287,(R Z5058 u20 20),Z1287,Z1287⟩,⟨Z2340,Z6030,Z2340,Z2340⟩,⟨Z3200,Z6672,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z619 15),(R Z4357 u56 56),(R Z7355 u104 104),(R u15 Z619 15)⟩,⟨Z1468,(R (R Z5255 u20 20) u56 56),Z1468,Z1468⟩,⟨(R u113 Z2532 113),Z6176,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3353,Z6821,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3632,(R Z6999 u118 118),(R u65 Z127 65)⟩,⟨(R u15 Z768 15),Z4749,(R Z7669 u104 104),(R u15 Z768 15)⟩,⟨(R Z1892 u38 38),Z5698,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z2847 127),(R Z6424 u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z300,Z3813,Z7109,Z300⟩,⟨(R Z1046 u22 22),(R Z4924 u20 20),Z7770,(R Z1046 u22 22)⟩,⟨Z2144,Z5865,Z2144,Z2144⟩,⟨Z3089,Z6572,Z3089,Z3089⟩⟩,⟨⟨(R Z483 u26 26),Z4080,(R Z7242 u94 94),(R Z483 u26 26)⟩,⟨(R (R u90 Z1340 90) u94 94),Z5126,(R (R u90 Z1340 90) u94 94),(R (R u90 Z1340 90) u94 94)⟩,⟨Z2367,(R Z6075 u104 104),Z2367,Z2367⟩,⟨(R u63 Z3242 63),Z6719,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z671,Z4484,(R (R Z7437 u94 94) u104 104),Z671⟩,⟨(R (R Z1526 u22 22) u26 26),(R (R (R Z5295 u20 20) u56 56) u106 106),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u49 Z2596 49),(R Z6206 u104 104),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3420,Z6839,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3495,Z6878,(R u65 Z23 65)⟩,⟨Z710,Z4632,(R (R Z7581 u94 94) u104 104),Z710⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5447 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u100 Z2679 100),Z6246,(R u100 Z2679 100),(R u100 Z2679 100)⟩⟩,⟨⟨(R u100 Z185 100),Z3690,Z7033,(R u100 Z185 100)⟩,⟨(R (R (R (R Z886 u20 20) u22 22) u26 26) u50 50),(R Z4782 u20 20),(R Z7708 u94 94),(R (R (R (R Z886 u20 20) u22 22) u26 26) u50 50)⟩,⟨Z1977,Z5749,Z1977,Z1977⟩,⟨(R u113 Z2947 113),Z6492,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u24 Z359 24),Z3866,Z7131,(R u24 Z359 24)⟩,⟨(R u24 Z1135 24),Z5004,Z7816,(R u24 Z1135 24)⟩,⟨(R u108 Z2219 108),Z5984,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u63 Z3127 63),Z6618,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4180 u56 56),Z7266,(R u79 Z555 79)⟩,⟨Z1404,Z5183,Z1404,Z1404⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6112,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3268 63),Z6744,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3553,(R Z6899 u118 118),(R u1 Z41 1)⟩,⟨(R u15 Z735 15),(R Z4672 u106 106),(R Z7612 u104 104),(R u15 Z735 15)⟩,⟨Z1782,Z5597,Z1782,Z1782⟩,⟨(R u49 Z2706 49),Z6298,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3735,Z7056,(R u65 Z226 65)⟩,⟨Z951,Z4877,Z7733,Z951⟩,⟨(R (R (R Z2051 u36 36) u38 38) u56 56),Z5830,(R (R (R Z2051 u36 36) u38 38) u56 56),(R (R (R Z2051 u36 36) u38 38) u56 56)⟩,⟨(R u90 Z2995 90),(R (R Z6526 u94 94) u118 118),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3922,(R Z7157 u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R Z1257 u26 26),(R Z5041 u106 106),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2302,Z6007,Z2302,Z2302⟩,⟨Z3182,(R (R Z6647 u104 104) u118 118),Z3182,Z3182⟩⟩,⟨⟨(R u108 Z600 108),(R Z4246 u20 20),(R Z7290 u118 118),(R u108 Z600 108)⟩,⟨(R u90 Z1434 90),(R Z5221 u20 20),(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨(R u49 Z2515 49),Z6147,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3318,Z6781,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3595,Z6970,(R u1 Z89 1)⟩,⟨(R u79 Z755 79),Z4718,(R Z7637 u94 94),(R u79 Z755 79)⟩,⟨(R u100 Z1848 100),Z5648,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R (R (R (R Z2779 u22 22) u38 38) u50 50) u56 56),(R Z6342 u118 118),(R (R (R (R Z2779 u22 22) u38 38) u50 50) u56 56),(R (R (R (R Z2779 u22 22) u38 38) u50 50) u56 56)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3769,(R Z7096 u94 94),(R (R Z273 u22 22) u38 38)⟩,⟨Z1010,Z4900,(R Z7753 u104 104),Z1010⟩,⟨Z2121,(R (R Z5850 u56 56) u106 106),Z2121,Z2121⟩,⟨(R u127 Z3049 127),Z6556,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4028,Z7218,(R u65 Z449 65)⟩,⟨(R u90 Z1322 90),(R (R Z5066 u20 20) u106 106),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2345,Z6035,Z2345,Z2345⟩,⟨(R Z3224 u118 118),(R Z6696 u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u15 Z631 15),Z4368,Z7361,(R u15 Z631 15)⟩,⟨(R Z1494 u94 94),(R (R Z5261 u20 20) u106 106),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2537 113),Z6188,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3366,Z6826,Z3366,Z3366⟩⟩⟩,⟨⟨⟨Z141,Z3639,Z7005,Z141⟩,⟨(R u79 Z788 79),(R Z4761 u106 106),Z7677,(R u79 Z788 79)⟩,⟨(R u102 Z1899 102),Z5707,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2855,(R Z6443 u118 118),Z2855,Z2855⟩⟩,⟨⟨(R u15 Z315 15),Z3820,Z7114,(R u15 Z315 15)⟩,⟨(R u86 Z1053 86),(R Z4932 u20 20),(R Z7779 u104 104),(R u86 Z1053 86)⟩,⟨Z2154,(R Z5872 u56 56),Z2154,Z2154⟩,⟨(R Z3096 u44 44),Z6580,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u90 Z491 90),Z4100,(R Z7247 u94 94),(R u90 Z491 90)⟩,⟨Z1364,Z5136,Z1364,Z1364⟩,⟨(R u102 Z2376 102),Z6088,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3250 127),Z6723,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z682,Z4500,(R Z7446 u104 104),Z682⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5299 u20 20),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2621 113),Z6211,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3437,Z6844,Z3437,Z3437⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3458,(R Z6854 u118 118),(R u1 Z4 1)⟩,⟨Z690,(R Z4527 u106 106),(R (R Z7472 u104 104) u118 118),Z690⟩,⟨Z1606,(R (R Z5304 u20 20) u56 56),Z1606,Z1606⟩,⟨(R u113 Z2633 113),Z6222,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R (R Z165 u20 20) u36 36),Z3649,Z7010,(R (R Z165 u20 20) u36 36)⟩,⟨(R u79 Z794 79),Z4767,(R Z7689 u94 94),(R u79 Z794 79)⟩,⟨Z1923,(R Z5733 u106 106),Z1923,Z1923⟩,⟨(R (R Z2910 u88 88) u104 104),Z6456,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z334 79),Z3845,(R Z7119 u94 94),(R u79 Z334 79)⟩,⟨Z1064,Z4954,(R Z7792 u118 118),Z1064⟩,⟨(R Z2159 u44 44),Z5943,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3108,Z6592,Z3108,Z3108⟩⟩,⟨⟨Z512,Z4120,Z7253,Z512⟩,⟨Z1381,Z5146,Z1381,Z1381⟩,⟨Z2384,(R Z6094 u118 118),Z2384,Z2384⟩,⟨(R u127 Z3255 127),Z6730,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3506,(R Z6883 u118 118),(R u65 Z28 65)⟩,⟨(R Z720 u94 94),Z4648,(R Z7590 u104 104),(R Z720 u94 94)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5463,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u100 Z2687 100),Z6260,(R u100 Z2687 100),(R u100 Z2687 100)⟩⟩,⟨⟨(R u1 Z195 1),Z3701,(R Z7042 u94 94),(R u1 Z195 1)⟩,⟨(R u90 Z904 90),Z4836,(R (R Z7714 u94 94) u104 104),(R u90 Z904 90)⟩,⟨Z2002,(R Z5818 u106 106),Z2002,Z2002⟩,⟨(R u113 Z2958 113),(R Z6502 u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z366,Z3876,Z7139,Z366⟩,⟨Z1168,Z5011,(R Z7827 u104 104),Z1168⟩,⟨(R u108 Z2275 108),Z5991,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u127 Z3151 127),(R Z6624 u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z567,(R Z4208 u20 20),(R Z7274 u104 104),Z567⟩,⟨(R u90 Z1422 90),(R Z5191 u56 56),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2468,(R Z6126 u94 94),Z2468,Z2468⟩,⟨(R u127 Z3292 127),Z6752,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3561,(R Z6910 u104 104),(R u65 Z62 65)⟩,⟨(R u79 Z744 79),(R Z4684 u56 56),Z7622,(R u79 Z744 79)⟩,⟨(R Z1788 u36 36),Z5607,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2724,Z6310,Z2724,Z2724⟩⟩,⟨⟨(R u65 Z238 65),Z3745,Z7067,(R u65 Z238 65)⟩,⟨Z964,(R Z4884 u106 106),Z7740,Z964⟩,⟨Z2084,(R Z5835 u56 56),Z2084,Z2084⟩,⟨(R Z3012 u106 106),Z6536,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u1 Z414 1),Z3966,(R Z7168 u118 118),(R u1 Z414 1)⟩,⟨(R u90 Z1264 90),(R Z5048 u56 56),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2319,Z6019,Z2319,Z2319⟩,⟨Z3190,Z6660,Z3190,Z3190⟩⟩,⟨⟨(R u108 Z606 108),Z4324,(R Z7332 u94 94),(R u108 Z606 108)⟩,⟨Z1439,(R Z5241 u20 20),Z1439,Z1439⟩,⟨(R u113 Z2525 113),Z6160,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3324,Z6810,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3613,(R (R Z6985 u94 94) u104 104),(R u1 Z103 1)⟩,⟨(R u15 Z761 15),Z4733,(R Z7645 u104 104),(R u15 Z761 15)⟩,⟨(R u100 Z1860 100),(R Z5660 u56 56),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u63 Z2826 63),Z6348,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u86 Z287 86),Z3795,Z7101,(R u86 Z287 86)⟩,⟨(R Z1018 u88 88),Z4909,Z7763,(R Z1018 u88 88)⟩,⟨(R Z2131 u106 106),Z5856,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3062 127),(R Z6563 u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z463,Z4044,Z7229,Z463⟩,⟨(R u90 Z1330 90),(R Z5071 u20 20),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2352,(R Z6058 u94 94),Z2352,Z2352⟩,⟨(R (R Z3229 u94 94) u118 118),Z6707,(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z648 79),Z4448,Z7413,(R u79 Z648 79)⟩,⟨Z1503,(R Z5267 u20 20),Z1503,Z1503⟩,⟨(R u113 Z2571 113),Z6196,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3378,(R Z6831 u94 94),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3464,Z6862,(R u1 Z8 1)⟩,⟨Z695,Z4540,Z7485,Z695⟩,⟨(R (R Z1653 u88 88) u94 94),(R Z5309 u20 20),(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨Z2647,(R Z6228 u118 118),Z2647,Z2647⟩⟩,⟨⟨Z175,Z3665,(R Z7018 u104 104),Z175⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4773 u20 20),(R Z7694 u94 94),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1968 102),Z5738,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u49 Z2921 49),Z6470,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3854,(R Z7124 u94 94),(R u79 Z343 79)⟩,⟨(R (R (R (R u86 Z1124 86) u88 88) u94 94) u118 118),Z4987,(R (R Z7801 u104 104) u118 118),(R (R (R (R u86 Z1124 86) u88 88) u94 94) u118 118)⟩,⟨Z2204,Z5962,Z2204,Z2204⟩,⟨(R u108 Z3113 108),Z6599,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u15 Z530 15),Z4144,Z7257,(R u15 Z530 15)⟩,⟨Z1389,(R Z5173 u106 106),Z1389,Z1389⟩,⟨(R u102 Z2394 102),Z6100,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3259 127),Z6736,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3525,(R Z6890 u94 94),(R u65 Z34 65)⟩,⟨(R u15 Z726 15),(R Z4657 u106 106),Z7596,(R u15 Z726 15)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5500 u56 56),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2691,Z6272,Z2691,Z2691⟩⟩,⟨⟨(R u1 Z206 1),Z3710,(R Z7046 u104 104),(R u1 Z206 1)⟩,⟨Z917,Z4848,(R Z7722 u94 94),Z917⟩,⟨Z2022,Z5823,Z2022,Z2022⟩,⟨Z2968,(R Z6511 u94 94),Z2968,Z2968⟩⟩,⟨⟨(R u24 Z372 24),Z3881,(R Z7145 u104 104),(R u24 Z372 24)⟩,⟨(R Z1179 u88 88),(R Z5033 u56 56),(R Z7831 u104 104),(R Z1179 u88 88)⟩,⟨(R u108 (R u100 Z2285 100) 108),Z5996,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R u127 Z3162 127),(R Z6638 u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z579,(R Z4232 u20 20),Z7279,Z579⟩,⟨Z1426,(R Z5211 u20 20),Z1426,Z1426⟩,⟨Z2478,Z6132,Z2478,Z2478⟩,⟨(R u127 Z3296 127),Z6756,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3579,Z6961,(R u65 Z67 65)⟩,⟨(R u79 Z748 79),Z4696,(R Z7630 u118 118),(R u79 Z748 79)⟩,⟨(R u100 Z1798 100),(R (R Z5635 u56 56) u106 106),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2744 113),(R Z6322 u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z249,Z3759,Z7072,Z249⟩,⟨Z969,Z4890,Z7745,Z969⟩,⟨Z2095,(R (R Z5840 u56 56) u106 106),Z2095,Z2095⟩,⟨(R u63 Z3024 63),(R Z6541 u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z3984 u20 20),(R Z7172 u118 118),(R u1 Z426 1)⟩,⟨(R u90 Z1271 90),Z5053,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2329,(R Z6024 u118 118),Z2329,Z2329⟩,⟨Z3196,(R Z6668 u118 118),Z3196,Z3196⟩⟩,⟨⟨(R u108 Z611 108),Z4348,(R (R Z7351 u94 94) u118 118),(R u108 Z611 108)⟩,⟨Z1453,(R Z5246 u20 20),Z1453,Z1453⟩,⟨(R u113 Z2529 113),Z6170,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3328,(R Z6818 u94 94),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3618,Z6995,(R u65 Z117 65)⟩,⟨(R u15 Z765 15),Z4743,(R Z7650 u118 118),(R u15 Z765 15)⟩,⟨Z1885,(R Z5692 u106 106),Z1885,Z1885⟩,⟨(R u127 Z2840 127),Z6416,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u102 Z291 102),Z3805,Z7106,(R u102 Z291 102)⟩,⟨(R Z1022 u88 88),(R Z4918 u56 56),Z7767,(R Z1022 u88 88)⟩,⟨Z2141,(R Z5860 u56 56),Z2141,Z2141⟩,⟨Z3073,Z6568,Z3073,Z3073⟩⟩,⟨⟨(R Z480 u26 26),Z4064,(R Z7239 u94 94),(R Z480 u26 26)⟩,⟨(R (R u90 Z1337 90) u94 94),Z5115,(R (R u90 Z1337 90) u94 94),(R (R u90 Z1337 90) u94 94)⟩,⟨Z2360,Z6064,Z2360,Z2360⟩,⟨(R u63 Z3237 63),Z6713,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4464,Z7424,(R u79 Z659 79)⟩,⟨(R (R Z1522 u22 22) u26 26),(R Z5290 u20 20),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R Z2593 u118 118),Z6202,(R Z2593 u118 118),(R Z2593 u118 118)⟩,⟨Z3415,(R Z6836 u94 94),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3489,(R (R Z6867 u104 104) u118 118),(R u65 Z19 65)⟩,⟨Z704,(R Z4621 u106 106),Z7568,Z704⟩,⟨(R Z1657 u88 88),Z5431,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R (R (R Z2671 u20 20) u36 36) u50 50),Z6234,(R (R (R Z2671 u20 20) u36 36) u50 50),(R (R (R Z2671 u20 20) u36 36) u50 50)⟩⟩,⟨⟨(R u100 Z180 100),Z3680,Z7026,(R u100 Z180 100)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4779 u20 20),(R (R Z7703 u94 94) u118 118),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),(R Z5744 u56 56),(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩,⟨(R u113 Z2940 113),(R Z6486 u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z353,Z3861,Z7128,Z353⟩,⟨(R (R (R (R u86 Z1128 86) u88 88) u94 94) u118 118),Z4997,Z7812,(R (R (R (R u86 Z1128 86) u88 88) u94 94) u118 118)⟩,⟨(R Z2214 u44 44),Z5970,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3119,Z6607,Z3119,Z3119⟩⟩,⟨⟨(R u79 Z544 79),Z4168,Z7262,(R u79 Z544 79)⟩,⟨Z1394,(R Z5177 u106 106),Z1394,Z1394⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6106,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3264,Z6740,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3546,(R Z6894 u104 104),(R u1 Z38 1)⟩,⟨(R u15 Z731 15),(R (R Z4663 u56 56) u106 106),(R Z7605 u104 104),(R u15 Z731 15)⟩,⟨(R u102 (R u100 Z1750 100) 102),Z5587,(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨Z2700,(R Z6288 u118 118),Z2700,Z2700⟩⟩,⟨⟨Z218,Z3722,(R Z7051 u118 118),Z218⟩,⟨Z948,Z4857,(R (R Z7730 u94 94) u118 118),Z948⟩,⟨(R Z2028 u104 104),Z5827,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R (R Z2987 u26 26) u50 50),(R Z6522 u94 94),(R (R Z2987 u26 26) u50 50),(R (R Z2987 u26 26) u50 50)⟩⟩,⟨⟨(R Z401 u104 104),Z3886,(R Z7152 u104 104),(R Z401 u104 104)⟩,⟨(R (R u24 (R (R Z1205 u20 20) u22 22) 24) u56 56),(R Z5038 u106 106),(R Z7849 u118 118),(R (R u24 (R (R Z1205 u20 20) u22 22) 24) u56 56)⟩,⟨(R u108 (R Z2291 u106 106) 108),(R Z6002 u104 104),(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,⟨(R u127 Z3166 127),(R Z6643 u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z4243 u20 20) u56 56),Z7287,(R Z591 u44 44)⟩,⟨(R u90 Z1431 90),(R Z5218 u20 20),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R u108 Z2499 108),Z6140,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨(R u127 Z3300 127),(R Z6762 u118 118),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3589,Z6967,(R u65 Z71 65)⟩,⟨(R u79 Z752 79),(R Z4712 u56 56),(R Z7634 u94 94),(R u79 Z752 79)⟩,⟨Z1817,(R Z5640 u56 56),Z1817,Z1817⟩,⟨(R (R (R Z2775 u22 22) u50 50) u56 56),Z6336,(R (R (R Z2775 u22 22) u50 50) u56 56),(R (R (R Z2775 u22 22) u50 50) u56 56)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3764,(R Z7080 u118 118),(R (R Z270 u22 22) u38 38)⟩,⟨Z1004,Z4897,(R Z7750 u104 104),Z1004⟩,⟨Z2105,(R Z5846 u106 106),Z2105,Z2105⟩,⟨(R u63 Z3036 63),Z6546,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4008,Z7194,(R u65 Z441 65)⟩,⟨(R u90 Z1316 90),(R Z5060 u20 20),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2342,Z6031,Z2342,Z2342⟩,⟨Z3201,Z6691,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z620 15),(R Z4359 u56 56),Z7356,(R u15 Z620 15)⟩,⟨Z1470,(R Z5256 u20 20),Z1470,Z1470⟩,⟨(R u113 Z2533 113),Z6182,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3355,(R Z6822 u104 104),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3633,Z7000,(R u65 Z128 65)⟩,⟨(R u79 Z785 79),(R Z4751 u20 20),(R (R Z7671 u104 104) u118 118),(R u79 Z785 79)⟩,⟨(R Z1893 u38 38),Z5701,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2849 127),Z6428,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3814,Z7110,(R u15 Z308 15)⟩,⟨(R Z1048 u22 22),(R Z4926 u20 20),(R Z7774 u118 118),(R Z1048 u22 22)⟩,⟨Z2145,(R Z5867 u56 56),Z2145,Z2145⟩,⟨(R Z3092 u44 44),(R Z6575 u104 104),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R Z484 u26 26),Z4092,(R Z7244 u94 94),(R Z484 u26 26)⟩,⟨Z1341,(R Z5131 u106 106),Z1341,Z1341⟩,⟨(R Z2369 u38 38),Z6078,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u63 Z3247 63),(R Z6720 u94 94),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z677,(R Z4488 u106 106),(R Z7440 u94 94),Z677⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5296 u20 20) u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2597 49),(R Z6207 u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3432,Z6840,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3496,(R Z6879 u118 118),(R u65 Z24 65)⟩,⟨Z712,Z4636,(R Z7585 u94 94),Z712⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5451 u56 56),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u100 Z2681 100),Z6248,(R u100 Z2681 100),(R u100 Z2681 100)⟩⟩,⟨⟨(R u100 Z186 100),Z3691,(R Z7034 u118 118),(R u100 Z186 100)⟩,⟨(R (R (R Z887 u20 20) u22 22) u50 50),(R Z4783 u20 20),(R Z7709 u94 94),(R (R (R Z887 u20 20) u22 22) u50 50)⟩,⟨Z1978,(R Z5750 u56 56),Z1978,Z1978⟩,⟨(R u113 Z2952 113),(R Z6494 u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z360,Z3868,Z7133,Z360⟩,⟨(R u24 Z1136 24),(R Z5005 u106 106),(R Z7817 u118 118),(R u24 Z1136 24)⟩,⟨(R u108 Z2224 108),(R Z5985 u94 94),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u63 Z3128 63),Z6619,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4184,Z7269,(R u79 Z556 79)⟩,⟨Z1413,Z5186,Z1413,Z1413⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6120,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3270 63),Z6745,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3555,Z6900,(R u1 Z42 1)⟩,⟨(R u15 Z737 15),Z4676,(R Z7614 u104 104),(R u15 Z737 15)⟩,⟨Z1783,Z5600,Z1783,Z1783⟩,⟨(R u49 Z2707 49),Z6302,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3737,(R Z7057 u94 94),(R u65 Z227 65)⟩,⟨Z952,Z4878,(R Z7734 u104 104),Z952⟩,⟨(R (R Z2052 u36 36) u38 38),Z5831,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u90 Z2998 90),(R (R Z6528 u94 94) u118 118),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z3926,Z7159,(R (R Z405 u88 88) u104 104)⟩,⟨(R Z1259 u26 26),Z5042,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2312,Z6008,Z2312,Z2312⟩,⟨Z3183,(R (R Z6648 u104 104) u118 118),Z3183,Z3183⟩⟩,⟨⟨(R u108 Z601 108),(R Z4247 u20 20),(R Z7292 u118 118),(R u108 Z601 108)⟩,⟨(R u90 Z1435 90),(R Z5235 u20 20),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u49 Z2517 49),Z6148,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3320,Z6783,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3596,(R Z6971 u94 94),(R u1 Z90 1)⟩,⟨(R u79 Z757 79),Z4720,(R Z7639 u94 94),(R u79 Z757 79)⟩,⟨(R u108 (R u100 Z1852 100) 108),(R Z5650 u56 56),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨Z2806,(R Z6343 u118 118),Z2806,Z2806⟩⟩,⟨⟨(R u86 Z276 86),Z3773,Z7097,(R u86 Z276 86)⟩,⟨Z1011,(R Z4901 u56 56),Z7755,Z1011⟩,⟨Z2122,(R (R Z5851 u56 56) u106 106),Z2122,Z2122⟩,⟨(R u127 Z3051 127),Z6558,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4029,(R Z7220 u104 104),(R u65 Z450 65)⟩,⟨(R u90 Z1323 90),(R Z5067 u20 20),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2347,Z6036,Z2347,Z2347⟩,⟨(R (R Z3225 u94 94) u118 118),Z6700,(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨(R u15 Z634 15),Z4424,Z7366,(R u15 Z634 15)⟩,⟨(R Z1495 u94 94),(R Z5262 u20 20),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2538 113),(R Z6190 u94 94),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3372,(R Z6827 u118 118),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z146,Z3641,Z7006,Z146⟩,⟨(R u79 Z790 79),Z4762,(R Z7683 u118 118),(R u79 Z790 79)⟩,⟨(R u102 Z1900 102),Z5726,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z6444 u118 118),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R u15 Z318 15),Z3823,Z7115,(R u15 Z318 15)⟩,⟨(R u86 Z1057 86),(R Z4933 u20 20),(R (R Z7780 u104 104) u118 118),(R u86 Z1057 86)⟩,⟨Z2155,Z5890,Z2155,Z2155⟩,⟨(R Z3097 u44 44),Z6587,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u90 Z497 90),Z4104,Z7248,(R u90 Z497 90)⟩,⟨Z1366,Z5137,Z1366,Z1366⟩,⟨Z2377,Z6089,Z2377,Z2377⟩,⟨(R u127 Z3251 127),(R Z6724 u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z683,(R Z4504 u56 56),Z7450,Z683⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5300 u20 20) u56 56),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2622 113),Z6212,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3451,(R Z6846 u118 118),Z3451,Z3451⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3460,(R Z6856 u104 104),(R u1 Z5 1)⟩,⟨Z691,(R Z4528 u106 106),(R Z7473 u104 104),Z691⟩,⟨(R u24 Z1617 24),(R Z5305 u20 20),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2635 113),Z6224,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R (R Z167 u20 20) u36 36),Z3651,Z7013,(R (R Z167 u20 20) u36 36)⟩,⟨Z810,(R Z4769 u20 20),(R (R Z7690 u94 94) u104 104),Z810⟩,⟨(R u102 Z1955 102),(R (R Z5735 u56 56) u106 106),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R (R (R Z2911 u88 88) u104 104) u118 118),Z6460,(R (R (R Z2911 u88 88) u104 104) u118 118),(R (R (R Z2911 u88 88) u104 104) u118 118)⟩⟩,⟨⟨(R u79 Z335 79),Z3847,(R Z7120 u94 94),(R u79 Z335 79)⟩,⟨Z1075,(R Z4963 u56 56),(R Z7794 u118 118),Z1075⟩,⟨(R Z2162 u44 44),Z5956,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u108 Z3109 108),(R Z6594 u118 118),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4124 u20 20),Z7254,(R u15 Z518 15)⟩,⟨Z1382,Z5166,Z1382,Z1382⟩,⟨(R u102 Z2388 102),(R Z6095 u118 118),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u127 Z3256 127),Z6731,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3517,Z6884,(R u65 Z30 65)⟩,⟨(R Z721 u94 94),(R Z4652 u106 106),Z7593,(R Z721 u94 94)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5485 u56 56),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2688,Z6262,Z2688,Z2688⟩⟩,⟨⟨(R u1 Z199 1),Z3703,Z7043,(R u1 Z199 1)⟩,⟨(R u90 Z905 90),Z4838,(R (R Z7715 u94 94) u104 104),(R u90 Z905 90)⟩,⟨Z2015,(R Z5819 u106 106),Z2015,Z2015⟩,⟨Z2961,(R (R Z6506 u94 94) u104 104),Z2961,Z2961⟩⟩,⟨⟨(R u24 Z369 24),Z3878,Z7141,(R u24 Z369 24)⟩,⟨Z1171,(R Z5029 u106 106),(R (R Z7828 u104 104) u118 118),Z1171⟩,⟨(R u108 (R u100 Z2276 100) 108),Z5992,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R u127 Z3152 127),Z6628,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z568,(R Z4212 u20 20),(R Z7275 u104 104),Z568⟩,⟨(R u90 Z1423 90),Z5192,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R Z2475 u44 44),(R Z6127 u94 94),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u127 Z3293 127),(R Z6753 u94 94),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3572,Z6913,(R u65 Z63 65)⟩,⟨(R u79 Z745 79),Z4688,Z7627,(R u79 Z745 79)⟩,⟨(R Z1789 u36 36),(R Z5625 u106 106),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2738 113),Z6312,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3746,Z7069,(R u65 Z239 65)⟩,⟨Z965,(R Z4885 u106 106),(R Z7741 u104 104),Z965⟩,⟨Z2086,(R Z5836 u56 56),Z2086,Z2086⟩,⟨Z3018,Z6538,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z415 1),Z3970,Z7169,(R u1 Z415 1)⟩,⟨(R u90 Z1265 90),Z5050,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2326,Z6020,Z2326,Z2326⟩,⟨Z3192,Z6663,Z3192,Z3192⟩⟩,⟨⟨(R u108 Z607 108),Z4328,Z7333,(R u108 Z607 108)⟩,⟨Z1445,(R Z5243 u20 20),Z1445,Z1445⟩,⟨(R u113 Z2526 113),(R Z6163 u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3325,Z6814,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3614,(R Z6989 u94 94),(R u1 Z104 1)⟩,⟨(R u15 Z762 15),(R Z4734 u20 20),Z7646,(R u15 Z762 15)⟩,⟨(R u108 (R u100 Z1864 100) 108),Z5661,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R Z2829 u56 56),Z6404,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u102 Z288 102),Z3797,Z7103,(R u102 Z288 102)⟩,⟨(R Z1019 u88 88),Z4910,(R Z7764 u118 118),(R Z1019 u88 88)⟩,⟨(R Z2133 u106 106),(R Z5857 u56 56),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3063 127),(R Z6564 u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z466,Z4048,(R Z7231 u104 104),Z466⟩,⟨(R u90 Z1334 90),(R Z5072 u20 20),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2354,(R Z6060 u94 94),Z2354,Z2354⟩,⟨(R u63 Z3232 63),Z6708,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4452,Z7417,(R u79 Z656 79)⟩,⟨Z1504,(R (R Z5285 u20 20) u106 106),Z1504,Z1504⟩,⟨(R u113 Z2575 113),Z6198,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3380,(R (R Z6832 u94 94) u104 104),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3465,(R Z6863 u104 104),(R u1 Z12 1)⟩,⟨Z696,(R Z4544 u56 56),Z7487,Z696⟩,⟨(R (R Z1654 u88 88) u94 94),(R (R Z5310 u20 20) u56 56),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R (R (R Z2668 u36 36) u50 50) u56 56),Z6230,(R (R (R Z2668 u36 36) u50 50) u56 56),(R (R (R Z2668 u36 36) u50 50) u56 56)⟩⟩,⟨⟨(R u100 Z176 100),Z3666,(R Z7019 u104 104),(R u100 Z176 100)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4776 u20 20),(R (R Z7695 u94 94) u118 118),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),Z5739,(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,⟨(R u49 Z2929 49),Z6472,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3858,(R Z7125 u94 94),(R u79 Z344 79)⟩,⟨(R (R (R u86 Z1125 86) u88 88) u118 118),(R Z4988 u56 56),(R Z7802 u104 104),(R (R (R u86 Z1125 86) u88 88) u118 118)⟩,⟨Z2205,Z5963,Z2205,Z2205⟩,⟨(R u108 Z3114 108),Z6600,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u15 Z531 15),Z4148,(R Z7258 u104 104),(R u15 Z531 15)⟩,⟨Z1390,(R Z5174 u106 106),Z1390,Z1390⟩,⟨(R Z2397 u106 106),Z6102,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3260 127),(R Z6737 u94 94),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨Z35,Z3536,Z6891,Z35⟩,⟨(R u15 Z727 15),(R Z4658 u106 106),Z7599,(R u15 Z727 15)⟩,⟨(R (R (R Z1735 u36 36) u38 38) u50 50),(R Z5503 u56 56),(R (R (R Z1735 u36 36) u38 38) u50 50),(R (R (R Z1735 u36 36) u38 38) u50 50)⟩,⟨(R u100 Z2692 100),Z6280,(R u100 Z2692 100),(R u100 Z2692 100)⟩⟩,⟨⟨(R u1 Z211 1),Z3716,Z7047,(R u1 Z211 1)⟩,⟨Z935,(R Z4852 u106 106),(R Z7727 u94 94),Z935⟩,⟨(R Z2024 u104 104),Z5824,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2971,(R Z6512 u94 94),Z2971,Z2971⟩⟩,⟨⟨Z380,Z3882,Z7146,Z380⟩,⟨(R Z1180 u88 88),Z5034,(R (R Z7832 u104 104) u118 118),(R Z1180 u88 88)⟩,⟨(R u108 (R u100 Z2286 100) 108),Z5998,(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨(R u127 Z3163 127),(R Z6639 u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4236 u20 20),Z7280,(R Z587 u44 44)⟩,⟨Z1428,(R Z5214 u20 20),Z1428,Z1428⟩,⟨(R Z2479 u44 44),Z6135,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3297 127),(R Z6757 u104 104),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3581,Z6962,(R u65 Z68 65)⟩,⟨(R u79 Z749 79),(R Z4700 u56 56),Z7631,(R u79 Z749 79)⟩,⟨(R u100 Z1799 100),(R Z5636 u106 106),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2745 113),(R Z6323 u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z258,Z3760,Z7074,Z258⟩,⟨Z998,(R Z4891 u56 56),(R Z7746 u118 118),Z998⟩,⟨Z2096,(R Z5842 u106 106),Z2096,Z2096⟩,⟨(R u63 Z3025 63),(R Z6542 u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z434 65),Z3992,Z7178,(R u65 Z434 65)⟩,⟨Z1277,(R Z5054 u56 56),Z1277,Z1277⟩,⟨Z2330,Z6027,Z2330,Z2330⟩,⟨Z3197,Z6669,Z3197,Z3197⟩⟩,⟨⟨Z612,Z4352,(R Z7352 u94 94),Z612⟩,⟨Z1454,(R Z5247 u20 20),Z1454,Z1454⟩,⟨(R u113 Z2530 113),Z6172,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3351,Z6819,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3619,Z6997,(R u65 Z118 65)⟩,⟨(R u15 Z766 15),Z4747,Z7651,(R u15 Z766 15)⟩,⟨Z1886,Z5693,Z1886,Z1886⟩,⟨(R u127 Z2841 127),(R Z6422 u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z3810,(R Z7107 u94 94),(R u102 (R u86 Z292 86) 102)⟩,⟨Z1023,Z4920,(R Z7768 u118 118),Z1023⟩,⟨Z2142,(R Z5863 u56 56),Z2142,Z2142⟩,⟨Z3082,Z6570,Z3082,Z3082⟩⟩,⟨⟨Z481,Z4072,(R Z7240 u94 94),Z481⟩,⟨(R u90 Z1338 90),(R Z5120 u106 106),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2361,Z6067,Z2361,Z2361⟩,⟨(R u63 Z3238 63),Z6714,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4468,(R Z7427 u104 104),(R u79 Z660 79)⟩,⟨(R Z1523 u26 26),(R (R Z5292 u20 20) u106 106),(R Z1523 u26 26),(R Z1523 u26 26)⟩,⟨Z2594,Z6203,Z2594,Z2594⟩,⟨Z3417,(R (R Z6837 u94 94) u118 118),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3491,(R Z6868 u104 104),(R u65 Z20 65)⟩,⟨Z706,(R Z4624 u106 106),Z7577,Z706⟩,⟨Z1659,(R Z5440 u56 56),Z1659,Z1659⟩,⟨(R (R (R (R Z2673 u20 20) u36 36) u50 50) u56 56),Z6242,(R (R (R (R Z2673 u20 20) u36 36) u50 50) u56 56),(R (R (R (R Z2673 u20 20) u36 36) u50 50) u56 56)⟩⟩,⟨⟨Z181,Z3688,Z7031,Z181⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4780 u20 20),(R Z7704 u94 94),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R u102 Z1975 102) u118 118),(R Z5747 u56 56),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u113 Z2943 113),(R Z6488 u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z354,Z3863,Z7129,Z354⟩,⟨Z1129,(R Z4999 u56 56),Z7814,Z1129⟩,⟨(R u108 Z2217 108),Z5978,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3124,Z6608,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z550 79),Z4172,(R Z7263 u118 118),(R u79 Z550 79)⟩,⟨Z1400,Z5178,Z1400,Z1400⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6108,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3265 63),(R Z6741 u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3547,Z6895,(R u1 Z39 1)⟩,⟨(R u15 Z732 15),(R (R Z4664 u56 56) u106 106),(R Z7610 u118 118),(R u15 Z732 15)⟩,⟨(R u102 (R u100 Z1751 100) 102),(R Z5591 u106 106),(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u49 Z2701 49),Z6290,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3724,Z7052,(R u65 Z221 65)⟩,⟨Z949,Z4858,(R Z7731 u94 94),Z949⟩,⟨Z2029,Z5828,Z2029,Z2029⟩,⟨(R (R Z2989 u26 26) u50 50),(R Z6524 u94 94),(R (R Z2989 u26 26) u50 50),(R (R Z2989 u26 26) u50 50)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z3906 u20 20),(R Z7155 u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R (R u24 (R (R Z1208 u20 20) u22 22) 24) u56 56),(R (R Z5039 u56 56) u106 106),Z7850,(R (R u24 (R (R Z1208 u20 20) u22 22) 24) u56 56)⟩,⟨Z2295,(R Z6003 u104 104),Z2295,Z2295⟩,⟨Z3175,(R Z6644 u104 104),Z3175,Z3175⟩⟩,⟨⟨Z593,(R (R Z4244 u20 20) u56 56),(R Z7288 u118 118),Z593⟩,⟨(R u90 Z1432 90),(R (R Z5219 u20 20) u56 56),(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R Z2504 u104 104),(R Z6143 u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3316,Z6763,Z3316,Z3316⟩⟩⟩,⟨⟨⟨Z87,Z3591,Z6968,Z87⟩,⟨(R u79 Z753 79),Z4714,(R Z7635 u94 94),(R u79 Z753 79)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z5643,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R (R (R (R Z2776 u22 22) u38 38) u50 50) u56 56),Z6338,(R (R (R (R Z2776 u22 22) u38 38) u50 50) u56 56),(R (R (R (R Z2776 u22 22) u38 38) u50 50) u56 56)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3765,Z7081,(R (R Z271 u22 22) u38 38)⟩,⟨Z1005,(R Z4898 u56 56),(R Z7751 u104 104),Z1005⟩,⟨Z2107,(R (R Z5847 u56 56) u106 106),Z2107,Z2107⟩,⟨(R u63 Z3037 63),Z6548,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4020,Z7215,(R u65 Z446 65)⟩,⟨(R u90 Z1317 90),(R Z5061 u20 20),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2343,Z6032,Z2343,Z2343⟩,⟨Z3209,Z6692,Z3209,Z3209⟩⟩,⟨⟨(R u15 Z621 15),(R Z4360 u56 56),Z7358,(R u15 Z621 15)⟩,⟨Z1471,(R Z5257 u20 20),Z1471,Z1471⟩,⟨(R u113 Z2534 113),Z6184,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3357,Z6823,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3635,Z7001,(R u65 Z130 65)⟩,⟨(R u79 Z786 79),Z4756,(R Z7672 u104 104),(R u79 Z786 79)⟩,⟨(R Z1894 u38 38),Z5704,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2850 127),Z6436,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3816,(R Z7111 u104 104),(R u15 Z309 15)⟩,⟨(R u86 Z1051 86),(R (R Z4930 u20 20) u106 106),(R Z7776 u104 104),(R u86 Z1051 86)⟩,⟨Z2146,(R Z5869 u56 56),Z2146,Z2146⟩,⟨(R Z3094 u44 44),(R Z6576 u104 104),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R Z485 u26 26),(R Z4096 u106 106),(R Z7245 u94 94),(R Z485 u26 26)⟩,⟨Z1343,Z5134,Z1343,Z1343⟩,⟨(R Z2370 u38 38),Z6079,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u127 Z3248 127),Z6721,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z678,Z4492,(R Z7443 u94 94),Z678⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5297 u20 20) u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2598 49),(R Z6208 u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3433,(R Z6841 u104 104),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3498,Z6880,(R u65 Z25 65)⟩,⟨Z715,(R Z4637 u56 56),(R (R Z7586 u94 94) u118 118),Z715⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5452,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2682,(R Z6250 u94 94),Z2682,Z2682⟩⟩,⟨⟨(R u100 Z187 100),Z3694,Z7035,(R u100 Z187 100)⟩,⟨(R (R (R Z889 u22 22) u26 26) u50 50),(R Z4810 u56 56),(R (R Z7710 u94 94) u118 118),(R (R (R Z889 u22 22) u26 26) u50 50)⟩,⟨Z1983,(R Z5751 u56 56),Z1983,Z1983⟩,⟨(R u113 Z2953 113),(R Z6495 u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u24 Z363 24),Z3873,Z7134,(R u24 Z363 24)⟩,⟨Z1148,Z5007,(R Z7819 u104 104),Z1148⟩,⟨Z2241,(R Z5986 u94 94),Z2241,Z2241⟩,⟨(R u63 Z3136 63),Z6620,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4188,(R Z7270 u118 118),(R u79 Z557 79)⟩,⟨(R (R Z1415 u20 20) u26 26),(R Z5187 u56 56),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6122,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3271 63),(R Z6746 u118 118),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3557,(R Z6906 u94 94),(R u1 Z43 1)⟩,⟨(R u15 Z741 15),Z4678,(R (R Z7616 u104 104) u118 118),(R u15 Z741 15)⟩,⟨Z1785,(R Z5601 u106 106),Z1785,Z1785⟩,⟨(R u49 Z2712 49),Z6304,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3739,Z7058,(R u65 Z232 65)⟩,⟨Z960,Z4879,Z7735,Z960⟩,⟨(R (R (R Z2053 u36 36) u38 38) u56 56),(R Z5832 u56 56),(R (R (R Z2053 u36 36) u38 38) u56 56),(R (R (R Z2053 u36 36) u38 38) u56 56)⟩,⟨(R u90 Z3004 90),(R Z6530 u94 94),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z406,(R Z3946 u106 106),Z7160,Z406⟩,⟨(R Z1260 u26 26),Z5043,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2313,Z6015,Z2313,Z2313⟩,⟨Z3184,(R Z6651 u104 104),Z3184,Z3184⟩⟩,⟨⟨Z602,(R Z4248 u20 20),Z7322,Z602⟩,⟨(R u90 Z1436 90),(R Z5236 u20 20),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u49 Z2518 49),Z6155,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3321,Z6806,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3598,Z6972,(R u1 Z91 1)⟩,⟨Z758,(R Z4724 u56 56),(R (R Z7641 u94 94) u118 118),Z758⟩,⟨(R u108 (R u100 Z1853 100) 108),(R Z5651 u56 56),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u63 Z2820 63),(R Z6344 u118 118),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u86 Z281 86),Z3774,Z7098,(R u86 Z281 86)⟩,⟨Z1012,(R Z4902 u56 56),Z7756,Z1012⟩,⟨Z2125,Z5853,Z2125,Z2125⟩,⟨(R u127 Z3056 127),Z6559,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4032,Z7226,(R u65 Z452 65)⟩,⟨(R u90 Z1324 90),(R Z5068 u20 20),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2348,Z6038,Z2348,Z2348⟩,⟨(R Z3226 u94 94),(R Z6702 u118 118),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 Z645 79),Z4428,(R Z7368 u118 118),(R u79 Z645 79)⟩,⟨(R Z1496 u94 94),(R Z5264 u20 20),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2539 113),(R Z6192 u94 94),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3373,Z6828,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3642,(R Z7007 u118 118),(R Z162 u20 20)⟩,⟨(R u79 Z791 79),Z4763,Z7684,(R u79 Z791 79)⟩,⟨(R u102 Z1901 102),Z5728,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R (R Z2907 u88 88) u118 118),Z6448,(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨(R u15 Z320 15),Z3830,(R Z7116 u118 118),(R u15 Z320 15)⟩,⟨(R u86 Z1058 86),(R (R Z4934 u20 20) u56 56),(R Z7781 u104 104),(R u86 Z1058 86)⟩,⟨Z2156,Z5918,Z2156,Z2156⟩,⟨Z3099,Z6588,Z3099,Z3099⟩⟩,⟨⟨(R u90 Z499 90),Z4108,Z7249,(R u90 Z499 90)⟩,⟨Z1367,(R Z5141 u106 106),Z1367,Z1367⟩,⟨Z2378,Z6090,Z2378,Z2378⟩,⟨(R u127 Z3252 127),Z6727,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z685,Z4508,(R Z7451 u118 118),Z685⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5301 u20 20),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2623 113),Z6218,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3452,Z6847,Z3452,Z3452⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3462,Z6859,(R u1 Z6 1)⟩,⟨Z693,Z4532,Z7478,Z693⟩,⟨(R u24 Z1621 24),(R (R Z5307 u20 20) u56 56),(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨(R u113 Z2636 113),(R Z6226 u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z173,Z3661,Z7015,Z173⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4771 u20 20),(R Z7691 u94 94),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u102 Z1957 102),(R Z5736 u106 106),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2912,(R Z6467 u104 104),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z340 79),Z3848,(R (R Z7121 u94 94) u104 104),(R u79 Z340 79)⟩,⟨(R u86 Z1108 86),Z4983,(R Z7797 u104 104),(R u86 Z1108 86)⟩,⟨Z2189,Z5959,Z2189,Z2189⟩,⟨(R u108 Z3111 108),(R Z6595 u118 118),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u15 Z519 15),Z4132,(R Z7255 u118 118),(R u15 Z519 15)⟩,⟨Z1387,Z5168,Z1387,Z1387⟩,⟨(R u102 Z2389 102),Z6098,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3257 127),Z6733,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3521,Z6888,(R u65 Z31 65)⟩,⟨(R Z722 u94 94),(R Z4653 u106 106),Z7594,(R Z722 u94 94)⟩,⟨Z1712,(R (R Z5491 u56 56) u106 106),Z1712,Z1712⟩,⟨(R u100 Z2689 100),Z6264,(R u100 Z2689 100),(R u100 Z2689 100)⟩⟩,⟨⟨(R u1 Z200 1),Z3706,Z7044,(R u1 Z200 1)⟩,⟨(R u90 (R u86 Z907 86) 90),(R Z4846 u56 56),(R (R (R Z7716 u94 94) u104 104) u118 118),(R u90 (R u86 Z907 86) 90)⟩,⟨Z2016,(R (R Z5820 u56 56) u106 106),Z2016,Z2016⟩,⟨Z2965,(R (R Z6507 u94 94) u104 104),Z2965,Z2965⟩⟩,⟨⟨(R u24 Z370 24),Z3879,(R Z7143 u118 118),(R u24 Z370 24)⟩,⟨(R Z1176 u88 88),Z5030,(R Z7829 u104 104),(R Z1176 u88 88)⟩,⟨(R u108 (R u100 Z2277 100) 108),Z5994,(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R u127 Z3153 127),(R Z6631 u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z573,(R Z4224 u20 20),(R (R Z7276 u104 104) u118 118),Z573⟩,⟨(R u90 Z1424 90),(R Z5209 u20 20),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2476 u44 44),(R Z6128 u94 94),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u127 Z3294 127),Z6754,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3575,Z6922,(R u65 Z64 65)⟩,⟨(R u79 Z746 79),Z4692,(R Z7628 u118 118),(R u79 Z746 79)⟩,⟨(R u100 Z1796 100),Z5628,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2739 113),Z6314,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z244,Z3756,Z7070,Z244⟩,⟨Z966,(R (R Z4886 u56 56) u106 106),Z7742,Z966⟩,⟨Z2089,(R Z5838 u106 106),Z2089,Z2089⟩,⟨(R u63 Z3019 63),Z6539,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u1 Z420 1),Z3976,(R Z7170 u118 118),(R u1 Z420 1)⟩,⟨(R u90 Z1267 90),(R Z5051 u56 56),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2327,(R Z6022 u118 118),Z2327,Z2327⟩,⟨Z3194,Z6664,Z3194,Z3194⟩⟩,⟨⟨(R u108 Z609 108),Z4340,(R Z7343 u94 94),(R u108 Z609 108)⟩,⟨Z1447,(R (R Z5244 u20 20) u56 56),Z1447,Z1447⟩,⟨(R u113 Z2527 113),(R Z6164 u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3326,(R Z6816 u118 118),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3615,(R (R Z6990 u94 94) u118 118),(R u65 Z115 65)⟩,⟨(R u15 Z763 15),Z4738,Z7648,(R u15 Z763 15)⟩,⟨(R (R u100 Z1867 100) u104 104),(R Z5684 u56 56),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u127 Z2834 127),Z6410,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z3799,Z7104,(R u102 (R u86 Z289 86) 102)⟩,⟨Z1020,Z4916,Z7765,Z1020⟩,⟨(R Z2134 u106 106),Z5858,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3068,Z6566,Z3068,Z3068⟩⟩,⟨⟨Z472,Z4052,Z7232,Z472⟩,⟨(R (R u90 Z1335 90) u94 94),Z5090,(R (R u90 Z1335 90) u94 94),(R (R u90 Z1335 90) u94 94)⟩,⟨Z2355,Z6062,Z2355,Z2355⟩,⟨(R u63 Z3233 63),(R Z6711 u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4456,Z7422,(R u79 Z657 79)⟩,⟨Z1510,(R Z5288 u20 20),Z1510,Z1510⟩,⟨(R u113 Z2576 113),Z6199,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3412,(R Z6833 u94 94),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3467,(R Z6865 u104 104),(R u1 Z14 1)⟩,⟨Z697,Z4548,(R Z7488 u118 118),Z697⟩,⟨(R Z1655 u94 94),(R (R Z5311 u20 20) u56 56),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R (R (R Z2669 u20 20) u50 50) u56 56),Z6231,(R (R (R Z2669 u20 20) u50 50) u56 56),(R (R (R Z2669 u20 20) u50 50) u56 56)⟩⟩,⟨⟨(R u100 Z177 100),Z3668,(R (R Z7020 u104 104) u118 118),(R u100 Z177 100)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z4777 u20 20) u106 106),(R Z7696 u94 94),(R u113 (R u65 Z847 65) 113)⟩,⟨(R (R u102 Z1972 102) u104 104),(R Z5740 u56 56),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u49 Z2930 49),Z6480,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3859,(R (R Z7126 u94 94) u118 118),(R u79 Z346 79)⟩,⟨(R (R (R (R u86 Z1126 86) u88 88) u94 94) u118 118),Z4991,Z7804,(R (R (R (R u86 Z1126 86) u88 88) u94 94) u118 118)⟩,⟨(R Z2210 u44 44),Z5964,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u108 Z3116 108),(R Z6603 u104 104),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u79 Z539 79),Z4160,Z7259,(R u79 Z539 79)⟩,⟨Z1392,(R (R Z5175 u56 56) u106 106),Z1392,Z1392⟩,⟨Z2401,Z6103,Z2401,Z2401⟩,⟨(R u127 Z3261 127),Z6738,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3540,Z6892,(R u1 Z36 1)⟩,⟨(R u15 Z728 15),(R Z4660 u106 106),(R Z7603 u118 118),(R u15 Z728 15)⟩,⟨(R (R Z1736 u36 36) u50 50),(R Z5506 u56 56),(R (R Z1736 u36 36) u50 50),(R (R Z1736 u36 36) u50 50)⟩,⟨(R u100 Z2693 100),Z6284,(R u100 Z2693 100),(R u100 Z2693 100)⟩⟩,⟨⟨(R u1 Z212 1),Z3718,Z7049,(R u1 Z212 1)⟩,⟨(R Z940 u20 20),Z4855,(R (R Z7728 u94 94) u118 118),(R Z940 u20 20)⟩,⟨(R Z2025 u104 104),(R Z5825 u56 56),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2977,(R Z6518 u94 94),Z2977,Z2977⟩⟩,⟨⟨Z390,Z3883,Z7148,Z390⟩,⟨(R u24 Z1190 24),(R Z5036 u106 106),Z7839,(R u24 Z1190 24)⟩,⟨(R u108 Z2287 108),Z5999,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u127 Z3164 127),(R Z6640 u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4240 u20 20),(R Z7281 u118 118),(R Z588 u44 44)⟩,⟨Z1429,(R (R Z5215 u20 20) u106 106),Z1429,Z1429⟩,⟨(R u108 Z2492 108),Z6136,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u127 Z3298 127),Z6758,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3582,Z6963,(R u65 Z69 65)⟩,⟨(R u79 Z750 79),Z4704,(R Z7632 u118 118),(R u79 Z750 79)⟩,⟨(R u100 Z1800 100),(R Z5637 u106 106),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R Z2750 u118 118),Z6326,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R Z268 u22 22),Z3762,Z7078,(R Z268 u22 22)⟩,⟨Z999,Z4894,Z7747,Z999⟩,⟨Z2102,(R Z5843 u106 106),Z2102,Z2102⟩,⟨(R u63 Z3030 63),(R Z6543 u104 104),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4000,(R Z7181 u104 104),(R u65 Z437 65)⟩,⟨Z1280,(R Z5055 u56 56),Z1280,Z1280⟩,⟨Z2339,Z6028,Z2339,Z2339⟩,⟨Z3198,Z6670,Z3198,Z3198⟩⟩,⟨⟨Z618,Z4356,Z7353,Z618⟩,⟨Z1456,(R Z5254 u20 20),Z1456,Z1456⟩,⟨(R u113 Z2531 113),Z6174,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3352,Z6820,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3620,Z6998,(R u65 Z126 65)⟩,⟨(R u15 Z767 15),(R Z4748 u56 56),(R Z7667 u104 104),(R u15 Z767 15)⟩,⟨Z1891,Z5694,Z1891,Z1891⟩,⟨(R u127 Z2846 127),(R Z6423 u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z3811,Z7108,(R u102 (R u86 Z293 86) 102)⟩,⟨(R Z1045 u22 22),(R Z4922 u20 20),(R Z7769 u104 104),(R Z1045 u22 22)⟩,⟨Z2143,Z5864,Z2143,Z2143⟩,⟨Z3086,Z6571,Z3086,Z3086⟩⟩,⟨⟨(R Z482 u26 26),Z4076,(R (R Z7241 u94 94) u104 104),(R Z482 u26 26)⟩,⟨(R (R u90 Z1339 90) u94 94),(R Z5124 u56 56),(R (R u90 Z1339 90) u94 94),(R (R u90 Z1339 90) u94 94)⟩,⟨Z2364,Z6068,Z2364,Z2364⟩,⟨(R u63 Z3239 63),Z6718,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z669,Z4472,(R Z7434 u94 94),Z669⟩,⟨(R (R Z1525 u22 22) u26 26),(R (R Z5294 u20 20) u106 106),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u49 Z2595 49),Z6204,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3418,(R Z6838 u94 94),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3493,Z6873,(R u65 Z21 65)⟩,⟨Z708,Z4628,(R Z7578 u94 94),Z708⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5443,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2678,Z6244,Z2678,Z2678⟩⟩,⟨⟨(R u100 Z183 100),Z3689,(R Z7032 u118 118),(R u100 Z183 100)⟩,⟨Z864,(R (R Z4781 u20 20) u56 56),(R (R Z7705 u94 94) u104 104),Z864⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),Z5748,(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,⟨(R u113 Z2946 113),Z6490,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u24 Z356 24),Z3864,(R Z7130 u104 104),(R u24 Z356 24)⟩,⟨(R u24 Z1130 24),Z5001,(R Z7815 u118 118),(R u24 Z1130 24)⟩,⟨(R u108 Z2218 108),Z5980,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u63 Z3126 63),Z6616,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4176,(R Z7265 u104 104),(R u79 Z551 79)⟩,⟨Z1401,Z5179,Z1401,Z1401⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6110,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3267 63),Z6742,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3551,Z6898,(R u1 Z40 1)⟩,⟨(R u15 Z734 15),(R Z4668 u106 106),Z7611,(R u15 Z734 15)⟩,⟨Z1765,(R Z5595 u56 56),Z1765,Z1765⟩,⟨(R u49 Z2705 49),Z6292,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3733,Z7055,(R u65 Z225 65)⟩,⟨Z950,(R Z4876 u106 106),(R (R Z7732 u94 94) u118 118),Z950⟩,⟨Z2039,(R Z5829 u56 56),Z2039,Z2039⟩,⟨(R (R Z2990 u26 26) u50 50),(R (R Z6525 u94 94) u118 118),(R (R Z2990 u26 26) u50 50),(R (R Z2990 u26 26) u50 50)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3914,(R (R Z7156 u104 104) u118 118),(R (R Z403 u88 88) u104 104)⟩,⟨Z1235,(R Z5040 u106 106),(R Z7851 u118 118),Z1235⟩,⟨Z2300,(R Z6004 u104 104),Z2300,Z2300⟩,⟨Z3177,(R (R Z6646 u104 104) u118 118),Z3177,Z3177⟩⟩,⟨⟨(R u108 Z595 108),(R Z4245 u20 20),Z7289,(R u108 Z595 108)⟩,⟨(R u90 Z1433 90),(R Z5220 u20 20),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u49 Z2514 49),(R Z6144 u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3317,Z6767,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z88,Z3593,(R Z6969 u118 118),Z88⟩,⟨(R u79 Z754 79),Z4716,(R (R Z7636 u94 94) u104 104),(R u79 Z754 79)⟩,⟨(R u100 Z1847 100),(R Z5647 u56 56),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R (R (R Z2778 u22 22) u38 38) u50 50),Z6340,(R (R (R Z2778 u22 22) u38 38) u50 50),(R (R (R Z2778 u22 22) u38 38) u50 50)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3767,Z7095,(R (R Z272 u22 22) u38 38)⟩,⟨Z1006,Z4899,(R (R Z7752 u104 104) u118 118),Z1006⟩,⟨Z2108,(R Z5849 u106 106),Z2108,Z2108⟩,⟨(R u127 Z3045 127),Z6555,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4024 u106 106),Z7217,(R u65 Z447 65)⟩,⟨(R u90 Z1318 90),(R Z5062 u20 20),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2344,Z6034,Z2344,Z2344⟩,⟨Z3215,(R Z6695 u118 118),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z622 15),Z4364,(R Z7360 u118 118),(R u15 Z622 15)⟩,⟨Z1490,(R Z5260 u20 20),Z1490,Z1490⟩,⟨(R u113 Z2535 113),Z6186,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3359,Z6825,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z139,Z3637,(R Z7002 u104 104),Z139⟩,⟨(R u79 Z787 79),Z4757,Z7674,(R u79 Z787 79)⟩,⟨(R Z1896 u38 38),(R Z5706 u56 56),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2852 127),Z6440,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z314 15),Z3817,Z7112,(R u15 Z314 15)⟩,⟨(R u86 Z1052 86),(R Z4931 u20 20),(R Z7778 u104 104),(R u86 Z1052 86)⟩,⟨Z2153,(R Z5870 u56 56),Z2153,Z2153⟩,⟨(R Z3095 u44 44),Z6579,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u90 Z488 90),Z4098,(R (R Z7246 u94 94) u118 118),(R u90 Z488 90)⟩,⟨Z1349,(R Z5135 u56 56),Z1349,Z1349⟩,⟨(R Z2373 u38 38),Z6080,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u127 Z3249 127),Z6722,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z681,Z4496,Z7445,Z681⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5298 u20 20),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2610 49),Z6210,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3434,Z6842,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3501,(R Z6881 u118 118),(R u65 Z26 65)⟩,⟨(R Z718 u94 94),(R Z4640 u56 56),(R Z7587 u94 94),(R Z718 u94 94)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5457 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u100 Z2683 100),(R Z6252 u94 94),(R u100 Z2683 100),(R u100 Z2683 100)⟩⟩,⟨⟨Z188,Z3696,(R Z7036 u118 118),Z188⟩,⟨(R u90 (R u86 Z901 86) 90),Z4827,(R Z7711 u94 94),(R u90 (R u86 Z901 86) 90)⟩,⟨Z1989,Z5752,Z1989,Z1989⟩,⟨(R u113 Z2955 113),(R Z6496 u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z364,Z3874,(R Z7135 u118 118),Z364⟩,⟨Z1155,Z5008,(R (R Z7821 u104 104) u118 118),Z1155⟩,⟨(R u108 (R u100 Z2273 100) 108),(R Z5988 u94 94),(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R u63 Z3138 63),(R Z6622 u118 118),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z562,(R Z4196 u20 20),Z7271,Z562⟩,⟨(R (R Z1416 u20 20) u26 26),Z5189,(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6124,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3274 63),Z6747,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3559,Z6907,(R u1 Z44 1)⟩,⟨(R u79 Z742 79),Z4680,(R Z7617 u104 104),(R u79 Z742 79)⟩,⟨(R Z1786 u36 36),Z5604,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2717 49),(R Z6306 u94 94),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3741,Z7062,(R u65 Z233 65)⟩,⟨Z961,(R Z4880 u56 56),Z7737,Z961⟩,⟨(R (R (R Z2056 u36 36) u38 38) u56 56),Z5833,(R (R (R Z2056 u36 36) u38 38) u56 56),(R (R (R Z2056 u36 36) u38 38) u56 56)⟩,⟨(R u90 Z3006 90),(R Z6532 u94 94),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u1 Z408 1),Z3950,Z7162,(R u1 Z408 1)⟩,⟨Z1261,(R Z5044 u56 56),Z1261,Z1261⟩,⟨Z2317,Z6016,Z2317,Z2317⟩,⟨Z3186,(R Z6652 u104 104),Z3186,Z3186⟩⟩,⟨⟨(R u108 Z604 108),(R Z4252 u20 20),(R Z7330 u118 118),(R u108 Z604 108)⟩,⟨Z1437,(R Z5239 u20 20),Z1437,Z1437⟩,⟨(R u49 Z2519 49),Z6156,(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3322,(R Z6807 u94 94),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3602,(R Z6975 u104 104),(R u1 Z92 1)⟩,⟨(R u15 Z759 15),(R Z4728 u56 56),(R Z7642 u94 94),(R u15 Z759 15)⟩,⟨(R u108 (R u100 Z1858 100) 108),(R Z5656 u106 106),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u63 Z2823 63),Z6346,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u102 Z282 102),Z3793,Z7099,(R u102 Z282 102)⟩,⟨Z1016,Z4903,(R Z7757 u118 118),Z1016⟩,⟨Z2128,(R Z5854 u56 56),Z2128,Z2128⟩,⟨(R u127 Z3057 127),Z6560,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z455,Z4036,(R Z7227 u94 94),Z455⟩,⟨(R u90 Z1328 90),(R Z5069 u20 20),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2349,Z6040,Z2349,Z2349⟩,⟨(R (R Z3227 u94 94) u118 118),(R Z6703 u118 118),(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z646 79),Z4440,Z7387,(R u79 Z646 79)⟩,⟨(R Z1497 u94 94),(R (R Z5265 u20 20) u56 56),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2540 113),Z6194,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3375,(R Z6829 u94 94),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3644,Z7008,(R Z163 u36 36)⟩,⟨(R u79 Z792 79),Z4764,(R Z7687 u118 118),(R u79 Z792 79)⟩,⟨(R u102 Z1905 102),(R Z5729 u56 56),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R (R (R Z2908 u88 88) u104 104) u118 118),(R Z6450 u94 94),(R (R (R Z2908 u88 88) u104 104) u118 118),(R (R (R Z2908 u88 88) u104 104) u118 118)⟩⟩,⟨⟨(R u79 Z328 79),Z3842,Z7117,(R u79 Z328 79)⟩,⟨(R u86 Z1059 86),(R Z4935 u20 20),Z7786,(R u86 Z1059 86)⟩,⟨(R Z2157 u44 44),Z5931,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u108 Z3105 108),Z6590,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u90 Z502 90),(R Z4112 u56 56),(R Z7250 u104 104),(R u90 Z502 90)⟩,⟨Z1369,Z5144,Z1369,Z1369⟩,⟨(R u102 Z2382 102),Z6091,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3253 127),Z6728,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z688,Z4512,Z7452,Z688⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5302 u20 20),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2624 113),Z6219,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3454,(R Z6849 u104 104),Z3454,Z3454⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38303 ok38303)
