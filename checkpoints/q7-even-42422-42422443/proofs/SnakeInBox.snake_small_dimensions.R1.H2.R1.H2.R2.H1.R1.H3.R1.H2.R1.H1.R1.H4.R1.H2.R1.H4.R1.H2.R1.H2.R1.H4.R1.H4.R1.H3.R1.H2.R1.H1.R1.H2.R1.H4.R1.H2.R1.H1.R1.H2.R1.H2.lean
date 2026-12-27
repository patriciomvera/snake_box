import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s33707 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522871) (lf 882786895388934164) (lf 57349)) (node (lf 14832345237) (lf 927848738507571264) (lf 14832345237) (lf 14832345237)) (node (lf 1908933) (lf 963862685005742120) (lf 1908933) (lf 1908933)) (node (lf 16712016041) (lf 860280998322323492) (lf 16712016041) (lf 16712016041))) (node (node (lf 9740061028098951421958) (lf 3195235) (lf 129753781469226) (lf 9740061028098951421958)) (node (lf 30239321546759) (lf 6715371526736136437776) (lf 30239321546759) (lf 30239321546759)) (node (lf 102158438020455122562727954) (lf 1116998268757737516) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 141303419347177) (lf 122607492333618) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 13892722831) (lf 107212048007184) (lf 115456506216504) (lf 13892722831)) (node (lf 1433647) (lf 83567984345112) (lf 1433647) (lf 1433647)) (node (lf 1794139) (lf 954865381221695546) (lf 1794139) (lf 1794139)) (node (lf 16846315707) (lf 6272523563778688778248) (lf 16846315707) (lf 16846315707))) (node (node (lf 3691192343) (lf 864783498371137576) (lf 3691192343) (lf 3691192343)) (node (lf 12550758555) (lf 6862945485923151052828) (lf 12550758555) (lf 12550758555)) (node (lf 1892547) (lf 9150666042126304673878) (lf 1892547) (lf 1892547)) (node (lf 3227907) (lf 747674507715854348) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1204363) (lf 3195205) (lf 97867541135396) (lf 1204363)) (node (lf 1564827) (lf 131952334995532) (lf 1564827) (lf 1564827)) (node (lf 129207314768011) (lf 864783492532666408) (lf 129207314768011) (lf 129207314768011)) (node (lf 1941613) (lf 1044940127917113380) (lf 1941613) (lf 1941613))) (node (node (lf 6198790635083801870468) (lf 3408241) (lf 14764703800) (lf 6198790635083801870468)) (node (lf 8486322024707295297670) (lf 1134986279256424464) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5704933397) (lf 1080981565829988396) (lf 5704933397) (lf 5704933397)) (node (lf 1126035163082014898) (lf 111063492804664) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 9731956873) (lf 756694357796782104) (lf 8707908145663846449220) (lf 9731956873)) (node (lf 63225878437907) (lf 7084369463003828371480) (lf 63225878437907) (lf 63225878437907)) (node (lf 9224371956933029609626) (lf 9150512907644345892928) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141304224653533) (lf 91268592222216) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1677893641) (lf 113260637044780) (lf 1677893641) (lf 1677893641)) (node (lf 516155) (lf 954848888547016732) (lf 516155) (lf 516155)) (node (lf 7852564549) (lf 990896930509520904) (lf 7852564549) (lf 7852564549)) (node (lf 3293453) (lf 9396191244) (lf 3293453) (lf 3293453)))) (node (node (node (lf 9463472261) (lf 3375437) (lf 7453367401470543560740) (lf 9463472261)) (node (lf 4362346513) (lf 1080981571400237142) (lf 4362346513) (lf 4362346513)) (node (lf 12249124504285601153092) (lf 7896161319033439420456) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 131957302051044) (lf 14966669354) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 15944059559947) (lf 3391869) (lf 129755928952906) (lf 15944059559947)) (node (lf 128104447402121) (lf 9150539902853831098384) (lf 128104447402121) (lf 128104447402121)) (node (lf 121510330785941) (lf 954858784151928878) (lf 121510330785941) (lf 121510330785941)) (node (lf 16712130775) (lf 909835989198389318) (lf 16712130775) (lf 16712130775))) (node (node (lf 14161207443) (lf 963877532842246168) (lf 14161207443) (lf 14161207443)) (node (lf 31339772698647) (lf 7896071238244798824472) (lf 31339772698647) (lf 31339772698647)) (node (lf 68725718556749) (lf 1117005965339246668) (lf 68725718556749) (lf 68725718556749)) (node (lf 2056439) (lf 129751499767816) (lf 2056439) (lf 2056439))) (node (node (lf 6107127827) (lf 878307492130979886) (lf 6107127827) (lf 6107127827)) (node (lf 680003) (lf 7822284264148849655836) (lf 680003) (lf 680003)) (node (lf 7986798663) (lf 1004411577950584844) (lf 7986798663) (lf 7986798663)) (node (lf 3522845) (lf 882782500563746828) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10134560903) (lf 3211609) (lf 97867675353126) (lf 10134560903)) (node (lf 1368227) (lf 6715299469142098378768) (lf 1368227) (lf 1368227)) (node (lf 8781650092016033906830) (lf 954858784151683116) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040943791) (lf 14966882372) (lf 16040943791) (lf 16040943791))) (node (node (lf 85771571798154) (lf 105564055560256) (lf 882803391284674610) (lf 85771571798154)) (node (lf 90068884532267569981440010) (lf 756688303235072024) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 135804116164759) (lf 7600923349557583544374) (lf 135804116164759) (lf 135804116164759)) (node (lf 140754200477928) (lf 122609103437898) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 117108257235091) (lf 927831143905607708) (lf 117108257235091) (lf 117108257235091)) (node (lf 31339772715033) (lf 7896161310237346398232) (lf 31339772715033) (lf 31339772715033)) (node (lf 193522637176864) (lf 7896161339924160348238) (lf 193522637176864) (lf 193522637176864)) (node (lf 1056889) (lf 81373255860236) (lf 1056889) (lf 1056889))) (node (node (lf 85837127537679366701088780) (lf 981884785264377910) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 47834057990151) (lf 9298113862040845713436) (lf 47834057990151) (lf 47834057990151)) (node (lf 108807751488355205487820840) (lf 105013293023252) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3309867) (lf 90169885884436) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 155655) (lf 3473723) (lf 81371645542420) (lf 155655)) (node (lf 270351) (lf 981891934036115520) (lf 270351) (lf 270351)) (node (lf 127556637982856) (lf 1134999473395957800) (lf 127556637982856) (lf 127556637982856)) (node (lf 7315742763) (lf 14966620196) (lf 7315742763) (lf 7315742763))) (node (node (lf 9731907719) (lf 3342691) (lf 93466273447978) (lf 9731907719)) (node (lf 88859811120682653817520134) (lf 8855193839290336739344) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 133605361361107) (lf 117653516156972) (lf 133605361361107) (lf 133605361361107)) (node (lf 1153054011731837160) (lf 909832140035276850) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 13892706439) (lf 963859940119330832) (lf 129750157590584) (lf 13892706439)) (node (lf 91277957943849737030778894) (lf 981868287690637336) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12765696388745191374874) (lf 8855392020763685584954) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 2072701) (lf 7453115184498247565320) (lf 2072701) (lf 2072701))) (node (node (lf 10268893319) (lf 963877533915988008) (lf 10268893319) (lf 10268893319)) (node (lf 12953542813) (lf 7822176177757792567324) (lf 12953542813) (lf 12953542813)) (node (lf 1925283) (lf 860264503768612872) (lf 1925283) (lf 1925283)) (node (lf 3318163) (lf 6567806579146423091212) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7158066364012550996100) (lf 3342661) (lf 111061680865316) (lf 7158066364012550996100)) (node (lf 1826967) (lf 954876383787122766) (lf 1826967) (lf 1826967)) (node (lf 1053962173196812426) (lf 9150449844055423057960) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 68726792478765) (lf 122606553301028) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 5033517067) (lf 3539313) (lf 108864805060676) (lf 5033517067)) (node (lf 57727112241189) (lf 7822239221555506102288) (lf 57727112241189) (lf 57727112241189)) (node (lf 64327135158293) (lf 1117024657037197356) (lf 64327135158293) (lf 64327135158293)) (node (lf 112434676557187077582389332) (lf 127556167467064) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 720655664502898824) (lf 107212584615960) (lf 8560235114981610897478) (lf 720655664502898824)) (node (lf 12282388627) (lf 8855256894083166552088) (lf 12282388627) (lf 12282388627)) (node (lf 6241869901) (lf 9150539929242110165056) (lf 6241869901) (lf 6241869901)) (node (lf 1153060609606910172) (lf 765686707202113544) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 84122774184073) (lf 117660831105068) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564859) (lf 1116978477548273692) (lf 1564859) (lf 1564859)) (node (lf 15638241477) (lf 105012488208392) (lf 15638241477) (lf 15638241477)) (node (lf 3457297) (lf 8707664920497642422284) (lf 3457297) (lf 3457297)))) (node (node (node (lf 10000375941) (lf 3359055) (lf 8707745998485074772004) (lf 10000375941)) (node (lf 10805813393) (lf 1080983768276009050) (lf 10805813393) (lf 10805813393)) (node (lf 12249124504285601103884) (lf 9298113868637915480104) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1957999) (lf 891817740988891178) (lf 1957999) (lf 1957999))) (node (node (lf 24740957921293) (lf 3359103) (lf 127558113624156) (lf 24740957921293)) (node (lf 1044928033423917192) (lf 702645107706527768) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 990909030104334484) (lf 7822347324439237607470) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16577781975) (lf 990900782491205702) (lf 16577781975) (lf 16577781975))) (node (node (lf 1220629) (lf 1135014318682636312) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407757334) (lf 9298023787849274884120) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510733455517) (lf 1080980466318344268) (lf 121510733455517) (lf 121510733455517)) (node (lf 2023663) (lf 882780298319167496) (lf 2023663) (lf 2023663))) (node (node (lf 14698127515) (lf 963865988708352046) (lf 14698127515) (lf 14698127515)) (node (lf 1728707) (lf 9150449837458353291292) (lf 1728707) (lf 1728707)) (node (lf 15638257863) (lf 1044940126306500620) (lf 15638257863) (lf 15638257863)) (node (lf 3522847) (lf 7748542315054057996300) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11208417415) (lf 3473755) (lf 120957419880486) (lf 11208417415)) (node (lf 24741763391493) (lf 7895891089861657165840) (lf 24741763391493) (lf 24741763391493)) (node (lf 1974417) (lf 100060658843692) (lf 1974417) (lf 1974417)) (node (lf 1974385) (lf 14966931530) (lf 1974385) (lf 1974385))) (node (node (lf 1140973579) (lf 878285499884830736) (lf 909834881834975288) (lf 1140973579)) (node (lf 837765199679471754) (lf 756688305382555672) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1108007568553951382) (lf 9150449851752004452406) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 17181909224) (lf 1062972121699680338) (lf 17181909224) (lf 17181909224))) (node (node (lf 10537345173) (lf 1080953531236483100) (lf 10537345173) (lf 10537345173)) (node (lf 66524816023593) (lf 8043744270026546003992) (lf 66524816023593) (lf 66524816023593)) (node (lf 876647) (lf 8043744303011894837332) (lf 876647) (lf 876647)) (node (lf 1056833) (lf 8707529812508821061644) (lf 1056833) (lf 1056833))) (node (node (lf 10478164982626875768844) (lf 878307492936286266) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 12027736550504384708614) (lf 9150566931048665137180) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13282196226605860028456) (lf 909832138022010900) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3457325) (lf 93468420816916) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1138821) (lf 3375425) (lf 8707745989688981749780) (lf 1138821)) (node (lf 10551816850932691550222) (lf 1116999922857476160) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 43435877294091) (lf 819747496258879528) (lf 43435877294091) (lf 43435877294091)) (node (lf 15906726091) (lf 882810541331480612) (lf 15906726091) (lf 15906726091))) (node (node (lf 9731907717) (lf 3309929) (lf 115460666966066) (lf 9731907717)) (node (lf 100616656707719) (lf 819734300642869264) (lf 100616656707719) (lf 100616656707719)) (node (lf 8043744303020015894674) (lf 138546787221548) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7852679251) (lf 1044940128856637490) (lf 7852679251) (lf 7852679251))) (node (node (lf 9346855575561) (lf 1080953530431176720) (lf 7748542345840383574084) (lf 9346855575561)) (node (lf 131403384938639) (lf 6715398552731947221016) (lf 131403384938639) (lf 131403384938639)) (node (lf 121510733439131) (lf 927847081589702720) (lf 121510733439131) (lf 121510733439131)) (node (lf 14020102025499227619436) (lf 6051198663690790535176) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 14429642899) (lf 1134999476013858856) (lf 14429642899) (lf 14429642899)) (node (lf 16980074653) (lf 9150341751067296202780) (lf 16980074653) (lf 16980074653)) (node (lf 1876069) (lf 12818907144) (lf 1876069) (lf 1876069)) (node (lf 3383707) (lf 9395699724) (lf 3383707) (lf 3383707)))) (node (node (node (lf 2483101701) (lf 3260743) (lf 11006804004) (lf 2483101701)) (node (lf 1318945) (lf 1135020368882270286) (lf 1318945) (lf 1318945)) (node (lf 42336231399437) (lf 963862685006004264) (lf 42336231399437) (lf 42336231399437)) (node (lf 68726792233005) (lf 122606687027238) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 13624254603) (lf 3309941) (lf 129755526299716) (lf 13624254603)) (node (lf 31338833158153) (lf 7822284257551779889168) (lf 31338833158153) (lf 31338833158153)) (node (lf 7852433477) (lf 7822239238048180518958) (lf 7852433477) (lf 7852433477)) (node (lf 13724936103172250566740) (lf 1004411581708681284) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 3422724115) (lf 878301993096364056) (lf 8560280153176907939914) (lf 3422724115)) (node (lf 1466533) (lf 837753098675372056) (lf 1466533) (lf 1466533)) (node (lf 51133398229021) (lf 9150566950839874437184) (lf 51133398229021) (lf 51133398229021)) (node (lf 1007727) (lf 8707628889501600137224) (lf 1007727) (lf 1007727))) (node (node (lf 87971199107220) (lf 136350381572140) (lf 87971199107220) (lf 87971199107220)) (node (lf 1441187619047669792) (lf 9297942725255005323292) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 15369543845) (lf 860280996711710732) (lf 15369543845) (lf 15369543845)) (node (lf 3195157) (lf 1062926485121597452) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13221666949) (lf 3539279) (lf 8707773020082839044132) (lf 13221666949)) (node (lf 12953329809) (lf 1135039060579942512) (lf 12953329809) (lf 12953329809)) (node (lf 1504262753983479878) (lf 8855419032465845207080) (lf 1504262753983479878) (lf 1504262753983479878)) (node (lf 7584210991) (lf 1004423674591936554) (lf 7584210991) (lf 7584210991))) (node (node (lf 42334217805837) (lf 3506559) (lf 15570206824) (lf 42334217805837)) (node (lf 1400875) (lf 7084252369413516525592) (lf 1400875) (lf 1400875)) (node (lf 120960574849172) (lf 8855392014166615818286) (lf 120960574849172) (lf 120960574849172)) (node (lf 2039929) (lf 1062972120894373958) (lf 2039929) (lf 2039929))) (node (node (lf 10182728842672787832836) (lf 783715955829489692) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 855784546461073558) (lf 981868287690899480) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 121510666338460) (lf 1117010363385823308) (lf 121510666338460) (lf 121510666338460)) (node (lf 1958079) (lf 8707745983091911983112) (lf 1958079) (lf 1958079))) (node (node (lf 14698111115) (lf 1116988376039227438) (lf 14698111115) (lf 14698111115)) (node (lf 11953868503918561476612) (lf 963856087936237596) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16577781959) (lf 860277698713649172) (lf 16577781959) (lf 16577781959)) (node (lf 3260709) (lf 8560235083095773691916) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1122313) (lf 3375457) (lf 801732000922091558) (lf 1122313)) (node (lf 10773348921001831055364) (lf 6198808649475800924176) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 63228026200147) (lf 1135007169977434156) (lf 63228026200147) (lf 63228026200147)) (node (lf 13577380161132323242088) (lf 14967079004) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 3154239499) (lf 89619861700624) (lf 107759924707384) (lf 3154239499)) (node (lf 8633913991695749628042) (lf 8043537104443686584344) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5839167513) (lf 9150512902146787754038) (lf 5839167513) (lf 5839167513)) (node (lf 8389615675) (lf 1062972122370768988) (lf 8389615675) (lf 8389615675))) (node (node (lf 14295441557) (lf 1134996726765027356) (lf 14295441557) (lf 14295441557)) (node (lf 1531963) (lf 9150566928849641881624) (lf 1531963) (lf 1531963)) (node (lf 106994141370981130044981282) (lf 9150566961834990714964) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249018097) (lf 7305649320498383061004) (lf 17249018097) (lf 17249018097))) (node (node (lf 121506572230797) (lf 1080966176089964602) (lf 121506572230797) (lf 121506572230797)) (node (lf 14430036103) (lf 9298275991627431346204) (lf 14430036103) (lf 14430036103)) (node (lf 15638257833) (lf 990896931314827284) (lf 15638257833) (lf 15638257833)) (node (lf 3506479) (lf 108861583835156) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1138823) (lf 3506497) (lf 8560235087493820203028) (lf 1138823)) (node (lf 1564833) (lf 113262784528460) (lf 1564833) (lf 1564833)) (node (lf 99740291233317385788735498) (lf 9297978760649094119464) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16846250187) (lf 909832139095752740) (lf 16846250187) (lf 16846250187))) (node (node (lf 92919001391241) (lf 3260781) (lf 13153894456) (lf 92919001391241)) (node (lf 6715398561535624495238) (lf 954842291477250064) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1744981) (lf 963886874261880876) (lf 1744981) (lf 1744981)) (node (lf 16577880243) (lf 122607492825138) (lf 16577880243) (lf 16577880243))) (node (node (lf 1224996691971784716) (lf 1134996725959720976) (lf 945863681672626244) (lf 1224996691971784716)) (node (lf 1071961176664227982) (lf 7895990173451506008088) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 138003407790235) (lf 1080969471202000960) (lf 138003407790235) (lf 138003407790235)) (node (lf 14020102025498824900700) (lf 90169080578056) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 7896026202252887867526) (lf 105564055535660) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 2072733) (lf 837755296490553372) (lf 2072733) (lf 2072733)) (node (lf 7047258149) (lf 1004410478170505224) (lf 7047258149) (lf 7047258149)) (node (lf 3293449) (lf 115458116829196) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630618117) (lf 3195211) (lf 882795691481956388) (lf 4630618117)) (node (lf 270365) (lf 1080980471888609364) (lf 270365) (lf 270365)) (node (lf 59929625468997) (lf 1134999473396219944) (lf 59929625468997) (lf 59929625468997)) (node (lf 139104396091627) (lf 1004423674323501094) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 13624369291) (lf 3539321) (lf 129755660517446) (lf 13624369291)) (node (lf 10920724715757726105608) (lf 1116971880478769168) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 51132995510293) (lf 864786791067549742) (lf 51132995510293) (lf 51132995510293)) (node (lf 7986798647) (lf 1044942878508122180) (lf 7986798647) (lf 7986798647))) (node (node (lf 10403094675) (lf 107212584878104) (lf 990907374527807570) (lf 10403094675)) (node (lf 11946721428) (lf 9150422813661565763608) (lf 11946721428) (lf 11946721428)) (node (lf 6241820701) (lf 9298276011418640646208) (lf 6241820701) (lf 6241820701)) (node (lf 2105591) (lf 111059801817096) (lf 2105591) (lf 2105591))) (node (node (lf 1269787) (lf 138551552344108) (lf 1269787) (lf 1269787)) (node (lf 1597507) (lf 8855274910680699322396) (lf 1597507) (lf 1597507)) (node (lf 7986815079) (lf 1004400582834143244) (lf 7986815079) (lf 7986815079)) (node (lf 3408153) (lf 7748515293456293724172) (lf 3408153) (lf 3408153)))) (node (node (node (lf 2617319431) (lf 3293523) (lf 1062939679798427684) (lf 2617319431)) (node (lf 319523) (lf 5756068777307456864272) (lf 319523) (lf 319523)) (node (lf 13893198023) (lf 9298275998224501112872) (lf 13893198023) (lf 13893198023)) (node (lf 16175194347) (lf 12819251250) (lf 16175194347) (lf 16175194347))) (node (node (lf 86321394720901) (lf 10939293740) (lf 909824986230226994) (lf 86321394720901)) (node (lf 58827831877675) (lf 8043483061248158040088) (lf 58827831877675) (lf 58827831877675)) (node (lf 5839052823) (lf 9150666020136072118318) (lf 5839052823) (lf 5839052823)) (node (lf 66528306077753) (lf 1004423676739420234) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10182981046450943836164) (lf 864780749122306076) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9076653868811560468630) (lf 7822347312344609701912) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138553297895580) (lf 1135026961187029068) (lf 138553297895580) (lf 138553297895580)) (node (lf 8658067569) (lf 8560235080896750436360) (lf 8658067569) (lf 8658067569))) (node (node (lf 18143888187405) (lf 864791194952532022) (lf 18143888187405) (lf 18143888187405)) (node (lf 15369674949) (lf 1134992876326453276) (lf 15369674949) (lf 15369674949)) (node (lf 1908841) (lf 12819005460) (lf 1908841) (lf 1908841)) (node (lf 3309863) (lf 8707854071681992327180) (lf 3309863) (lf 3309863)))) (node (node (node (lf 79790579942186610048679940) (lf 3490145) (lf 11408965674) (lf 79790579942186610048679940)) (node (lf 1026913085091496068) (lf 7822122127965194256400) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 50033618214931) (lf 105558217064492) (lf 50033618214931) (lf 50033618214931)) (node (lf 1657395039200706664) (lf 15839518828) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 5301985295) (lf 837759150552727568) (lf 1062960569982206008) (lf 5301985295)) (node (lf 59926403915789) (lf 783709901133545496) (lf 59926403915789) (lf 59926403915789)) (node (lf 991317) (lf 9150566945342316298294) (lf 991317) (lf 991317)) (node (lf 16980599019) (lf 129757338304620) (lf 16980599019) (lf 16980599019))) (node (node (lf 7822122132367603810436) (lf 92363473387560) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11585104751532957909018) (lf 9298275989428408090648) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1876163) (lf 9298276022413756923988) (lf 1876163) (lf 1876163)) (node (lf 3162371) (lf 8707601870102859120652) (lf 3162371) (lf 3162371))) (node (node (lf 10805813389) (lf 105564055633984) (lf 10805813389) (lf 10805813389)) (node (lf 13356277897) (lf 864783491727196200) (lf 13356277897) (lf 13356277897)) (node (lf 15638241449) (lf 1062972117538930708) (lf 15638241449) (lf 15638241449)) (node (lf 3309875) (lf 127553281785876) (lf 3309875) (lf 3309875)))))) (node (node (node (node (node (lf 155653) (lf 3277113) (lf 945837291111645204) (lf 155653)) (node (lf 14832345229) (lf 954870336271843392) (lf 14832345229) (lf 14832345229)) (node (lf 1613961) (lf 981877083783659560) (lf 1613961) (lf 1613961)) (node (lf 9150666052579048063144) (lf 1004396186398179364) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 9740061028098951421956) (lf 3228003) (lf 11409457194) (lf 9740061028098951421956)) (node (lf 56628540153895) (lf 7084306408210998558736) (lf 56628540153895) (lf 56628540153895)) (node (lf 120410953392339) (lf 1135012667535654956) (lf 120410953392339) (lf 120410953392339)) (node (lf 16175177961) (lf 1004410480989077554) (lf 16175177961) (lf 16175177961))) (node (node (lf 11745222795) (lf 927831143100301328) (lf 1044956066809086008) (lf 11745222795)) (node (lf 11142112669538808283150) (lf 927825091356885016) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 51133398278219) (lf 1080966172667117626) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846250203) (lf 76974940848136) (lf 16846250203) (lf 16846250203))) (node (node (lf 3691175955) (lf 878307491728326696) (lf 3691175955) (lf 3691175955)) (node (lf 16845856939) (lf 7084306414808068325404) (lf 16845856939) (lf 16845856939)) (node (lf 1892515) (lf 9298276023513268551766) (lf 1892515) (lf 1892515)) (node (lf 3260675) (lf 8560036924712169029644) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1335435) (lf 3227973) (lf 11006312484) (lf 1335435)) (node (lf 1826971) (lf 136352529055820) (lf 1826971) (lf 1826971)) (node (lf 1053962173398212802) (lf 7822284270745919422504) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 68727060930667) (lf 1062954526426628132) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1138699) (lf 3457393) (lf 15570108472) (lf 1138699)) (node (lf 1384489) (lf 7822203192758487072784) (lf 1384489) (lf 1384489)) (node (lf 51132995624981) (lf 1117010363385823276) (lf 51132995624981) (lf 51132995624981)) (node (lf 66528306159701) (lf 122609103093816) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 88520417976457) (lf 878294296514854936) (lf 1044942873474957380) (lf 88520417976457)) (node (lf 11289920813158002606098) (lf 819738700165857304) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 9224371956382669815962) (lf 9298086860234290741312) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17249050861) (lf 747672308692598792) (lf 17249050861) (lf 17249050861))) (node (node (lf 3825410069) (lf 113262784528428) (lf 3825410069) (lf 3825410069)) (node (lf 516151) (lf 963856087935975452) (lf 516151) (lf 516151)) (node (lf 7852564517) (lf 1004423672310235144) (lf 7852564517) (lf 7852564517)) (node (lf 3326221) (lf 801717703244398604) (lf 3326221) (lf 3326221)))) (node (node (node (lf 10000343173) (lf 3391821) (lf 7748515306650433257508) (lf 10000343173)) (node (lf 270353) (lf 1117010366271782998) (lf 270353) (lf 270353)) (node (lf 12249052438445024641036) (lf 8043735271623384268840) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 138554573168874) (lf 860285396771553322) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 42332338626571) (lf 3416479) (lf 120960372670546) (lf 42332338626571)) (node (lf 128104447385737) (lf 8043744265628499492880) (lf 128104447385737) (lf 128104447385737)) (node (lf 117112149942421) (lf 963865983540887598) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712130743) (lf 1004413780866187334) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013756563) (lf 981891931351760920) (lf 12013756563) (lf 12013756563)) (node (lf 30239992635415) (lf 8043645190834743672856) (lf 30239992635415) (lf 30239992635415)) (node (lf 68725718556701) (lf 1135020364117164108) (lf 68725718556701) (lf 68725718556701)) (node (lf 2056431) (lf 9127755784) (lf 2056431) (lf 2056431))) (node (node (lf 6107389979) (lf 95668450983982) (lf 6107389979) (lf 6107389979)) (node (lf 1614019) (lf 7896071240443822080028) (lf 1614019) (lf 1614019)) (node (lf 6912794663) (lf 909832137485139980) (lf 6912794663) (lf 6912794663)) (node (lf 3359007) (lf 7453376395475658784780) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208302727) (lf 3277145) (lf 11140530214) (lf 11208302727)) (node (lf 1400995) (lf 7084234350616960499728) (lf 1400995) (lf 1400995)) (node (lf 1974479) (lf 1116988373152940076) (lf 1974479) (lf 1974479)) (node (lf 16040911023) (lf 13289119814) (lf 16040911023) (lf 16040911023))) (node (node (lf 85771370446980) (lf 119857706909763) (lf 891810590539431986) (lf 85771370446980)) (node (lf 102816082649227) (lf 6715371531134182948888) (lf 102816082649227) (lf 102816082649227)) (node (lf 135804116066455) (lf 7822284278442500816950) (lf 135804116066455) (lf 135804116066455)) (node (lf 17181909238) (lf 1004423677276291154) (lf 17181909238) (lf 17181909238))) (node (node (lf 10537312403) (lf 954870333855924252) (lf 10537312403) (lf 10537312403)) (node (lf 66524279136297) (lf 8855392002071987912728) (lf 66524279136297) (lf 66524279136297)) (node (lf 843877) (lf 8855392031758801862734) (lf 843877) (lf 843877)) (node (lf 8658034753) (lf 7231790286609372577804) (lf 8658034753) (lf 8658034753))) (node (node (lf 10478164982626875818004) (lf 1116999922186387510) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 12027736550504854511682) (lf 8043744272225569259548) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 13282160193960349040680) (lf 1004410478975811604) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3326251) (lf 8560027921910960783380) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 286739) (lf 3506491) (lf 7453367392674450538516) (lf 286739)) (node (lf 221199) (lf 1080969474624847936) (lf 221199) (lf 221199)) (node (lf 1663051) (lf 7822203205952626606120) (lf 1663051) (lf 1663051)) (node (lf 7181262891) (lf 860285396368900132) (lf 7181262891) (lf 7181262891))) (node (node (lf 92919001325703) (lf 3178857) (lf 11945836594) (lf 92919001325703)) (node (lf 100617059377319) (lf 9150341744470226436112) (lf 100617059377319) (lf 100617059377319)) (node (lf 120410819158163) (lf 119852807847980) (lf 120410819158163) (lf 120410819158163)) (node (lf 1990771) (lf 945860937054306354) (lf 1990771) (lf 1990771))) (node (node (lf 13892968591) (lf 963877532305375248) (lf 7453376426261984362564) (lf 13892968591)) (node (lf 96218744414351) (lf 1080947480969183256) (lf 96218744414351) (lf 96218744414351)) (node (lf 12765696388745191309338) (lf 8855419042361449857082) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 68727732084845) (lf 8117197971152999383048) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12282175639) (lf 981877088682983464) (lf 12282175639) (lf 12282175639)) (node (lf 16980123835) (lf 7895963154052764991516) (lf 16980123835) (lf 16980123835)) (node (lf 1990851) (lf 860268901815189512) (lf 1990851) (lf 1990851)) (node (lf 3326211) (lf 765688906225369100) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1089541) (lf 3162439) (lf 120957285662756) (lf 1089541)) (node (lf 1564815) (lf 1080977171206242382) (lf 1564815) (lf 1564815)) (node (lf 8634058124478159274122) (lf 9298023796645367906344) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727060930637) (lf 12819152934) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9597722763) (lf 3178869) (lf 111063828348996) (lf 9597722763)) (node (lf 31338833174537) (lf 9150404794865009737744) (lf 31338833174537) (lf 31338833174537)) (node (lf 6241820741) (lf 1135039055815114796) (lf 6241820741) (lf 6241820741)) (node (lf 13724936103172250681428) (lf 129755190755384) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 1204243) (lf 783715955561054232) (lf 1044943972986585158) (lf 1204243)) (node (lf 16308953267) (lf 9150404799263056248856) (lf 16308953267) (lf 16308953267)) (node (lf 8389369947) (lf 9298113881832055013440) (lf 8389369947) (lf 8389369947)) (node (lf 1056891) (lf 7231889363602151653384) (lf 1056891) (lf 1056891))) (node (node (lf 88520954912905) (lf 119857706909740) (lf 88520954912905) (lf 88520954912905)) (node (lf 1564855) (lf 1134992876326191132) (lf 1564855) (lf 1564855)) (node (lf 15638241445) (lf 860268902083624972) (lf 15638241445) (lf 15638241445)) (node (lf 3490065) (lf 882782497342423052) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11074117765) (lf 3408207) (lf 882795694703280164) (lf 11074117765)) (node (lf 12953329821) (lf 1117012567442522202) (lf 12953329821) (lf 12953329821)) (node (lf 1695823) (lf 8855401018067335692328) (lf 1695823) (lf 1695823)) (node (lf 7584211051) (lf 909832139498405930) (lf 7584211051) (lf 7584211051))) (node (node (lf 42333143965709) (lf 3383707) (lf 129757136912476) (lf 42333143965709)) (node (lf 1044928033423917192) (lf 6420169582758764707864) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 120960574963860) (lf 9150512897748741242926) (lf 120960574963860) (lf 120960574963860)) (node (lf 16577781943) (lf 1004423676470984774) (lf 16577781943) (lf 16577781943))) (node (node (lf 15944596496403) (lf 756694358065217564) (lf 15944596496403) (lf 15944596496403)) (node (lf 93696104730988573316399126) (lf 927825091357147160) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 139103053766813) (lf 1117009263874179148) (lf 139103053766813) (lf 139103053766813)) (node (lf 2023647) (lf 1044909887320424456) (lf 2023647) (lf 2023647))) (node (node (lf 12550627475) (lf 963877534318641198) (lf 12550627475) (lf 12550627475)) (node (lf 1613893) (lf 9298023790048298139676) (lf 1613893) (lf 1613893)) (node (lf 15638257831) (lf 1062972117002059788) (lf 15638257831) (lf 15638257831)) (node (lf 3178789) (lf 8117477196528920117260) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13355901063) (lf 3490139) (lf 127554489745446) (lf 13355901063)) (node (lf 55528357437477) (lf 8855121781696298680336) (lf 55528357437477) (lf 55528357437477)) (node (lf 16107815056) (lf 954863182198259756) (lf 16107815056) (lf 16107815056)) (node (lf 62129856946281) (lf 14094426194) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1140973575) (lf 734172510832263184) (lf 945863679390810168) (lf 1140973575)) (node (lf 1053944579064422562) (lf 7600815246673852039192) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1108007568553853078) (lf 9298023804341949300790) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2056315) (lf 115461539659858) (lf 2056315) (lf 2056315))) (node (node (lf 117108525703317) (lf 1080971123422527516) (lf 117108525703317) (lf 117108525703317)) (node (lf 66524816023577) (lf 8855401009271242670104) (lf 66524816023577) (lf 66524816023577)) (node (lf 942183) (lf 8855401042256591503444) (lf 942183) (lf 942183)) (node (lf 17249050873) (lf 90169349013516) (lf 17249050873) (lf 17249050873))) (node (node (lf 86322065875085) (lf 927848738104918074) (lf 86322065875085) (lf 86322065875085)) (node (lf 14430101703) (lf 9298140883638609985564) (lf 14430101703) (lf 14430101703)) (node (lf 136905372803303) (lf 1004413777510744084) (lf 136905372803303) (lf 136905372803303)) (node (lf 3359023) (lf 97866467393556) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1204357) (lf 3408193) (lf 8560181044298291658772) (lf 1204357)) (node (lf 1319067) (lf 1135012670153392192) (lf 1319067) (lf 1319067)) (node (lf 58829979639883) (lf 7822239234749645635624) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906726059) (lf 1004410480049553444) (lf 15906726059) (lf 15906726059))) (node (node (lf 92919001325701) (lf 3342697) (lf 127555295051826) (lf 92919001325701)) (node (lf 127005875314855) (lf 864770297587662864) (lf 127005875314855) (lf 127005875314855)) (node (lf 8929188018558074372242) (lf 1080977167783411756) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7852679219) (lf 1062954527366152242) (lf 7852679219) (lf 7852679219))) (node (node (lf 10035172900632860393480) (lf 1080971122617221136) (lf 909834884653596740) (lf 10035172900632860393480)) (node (lf 855780147877691534) (lf 7084333434206809341976) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 138003542139083) (lf 954868679756578880) (lf 138003542139083) (lf 138003542139083)) (node (lf 14020102025499227619420) (lf 81372987424776) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 12282159239) (lf 95668450738220) (lf 12282159239) (lf 12282159239)) (node (lf 1581213) (lf 9297915703657241051164) (lf 1581213) (lf 1581213)) (node (lf 7315726437) (lf 14966390792) (lf 7315726437) (lf 7315726437)) (node (lf 3178761) (lf 107761535320076) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630585349) (lf 3293511) (lf 7305712384087305895972) (lf 4630585349)) (node (lf 2214830105) (lf 963886881576763476) (lf 2214830105) (lf 2214830105)) (node (lf 59929625469003) (lf 981877083783921704) (lf 59929625469003) (lf 59929625469003)) (node (lf 110016824881924623630630988) (lf 1004410480183771174) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 11476787339) (lf 3342709) (lf 13154287684) (lf 11476787339)) (node (lf 57728185999397) (lf 7896071233846752313360) (lf 57728185999397) (lf 57728185999397)) (node (lf 5704818709) (lf 9150404811357684154414) (lf 5704818709) (lf 5704818709)) (node (lf 2023543) (lf 1004413780731969604) (lf 2023543) (lf 2023543))) (node (node (lf 5570207763) (lf 837759151089598488) (lf 8707854105766852788298) (lf 5570207763)) (node (lf 1466517) (lf 7822257240352062128152) (lf 1466517) (lf 1466517)) (node (lf 68725718605853) (lf 9298140903429819285568) (lf 68725718605853) (lf 68725718605853)) (node (lf 974959) (lf 97865662087176) (lf 974959) (lf 974959))) (node (node (lf 84122707067016) (lf 136347495456812) (lf 84122707067016) (lf 84122707067016)) (node (lf 11806492703664705568800) (lf 7084369465202851627036) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1062977070777794724) (lf 12818939916) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3277077) (lf 76973599031308) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221798021) (lf 3162451) (lf 8560235096289913225252) (lf 13221798021)) (node (lf 864779649611399312) (lf 1135043456478969976) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 1504245711217672206) (lf 9298140890235679752232) (lf 1504245711217672206) (lf 1504245711217672206)) (node (lf 7449960527) (lf 1062972119015325738) (lf 7449960527) (lf 7449960527))) (node (node (lf 81000834017446539126980612) (lf 3539327) (lf 15838642284) (lf 81000834017446539126980612)) (node (lf 32438747504683) (lf 702645109854011416) (lf 32438747504683) (lf 32438747504683)) (node (lf 1761367) (lf 9150539919346505515054) (lf 1761367) (lf 1761367)) (node (lf 66528440295481) (lf 108864469893190) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 83418980732527781374738436) (lf 819744752848519196) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1107989974220161190) (lf 1080947480969445400) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1135028616763703452) (lf 1135024762163740748) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 9445859000902036996286) (lf 8560181037701221892104) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14698373275) (lf 1116999921649516590) (lf 14698373275) (lf 14698373275)) (node (lf 11953940561512599404548) (lf 981870486714155036) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16577781927) (lf 1004393986301149204) (lf 16577781927) (lf 16577781927)) (node (lf 3309861) (lf 8707809035685718540300) (lf 3309861) (lf 3309861)))) (node (node (node (lf 22541129293829) (lf 3408225) (lf 882796790993584166) (lf 22541129293829)) (node (lf 10773348923200854310916) (lf 702640709660016656) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 50033483997203) (lf 864793387331960876) (lf 50033483997203) (lf 50033483997203)) (node (lf 1657386792662171752) (lf 15570821224) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 5301723147) (lf 107212047745040) (lf 990900775847247928) (lf 5301723147)) (node (lf 24741897609229) (lf 8855193843688383250456) (lf 24741897609229) (lf 24741897609229)) (node (lf 991319) (lf 8855392018564662329398) (lf 991319) (lf 991319)) (node (lf 8255332411) (lf 122610311397468) (lf 8255332411) (lf 8255332411))) (node (node (lf 10537312389) (lf 1135014318951071772) (lf 10537312389) (lf 10537312389)) (node (lf 32439015923739) (lf 9298140881439586730008) (lf 32439015923739) (lf 32439015923739)) (node (lf 1892581) (lf 9298140914424935563348) (lf 1892581) (lf 1892581)) (node (lf 17249018049) (lf 7453223273088327909388) (lf 17249018049) (lf 17249018049))) (node (node (lf 14832345243) (lf 1116999922454822970) (lf 14832345243) (lf 14832345243)) (node (lf 8486466157489704943750) (lf 783718697226567720) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136905372803301) (lf 1004423673115541524) (lf 136905372803301) (lf 136905372803301)) (node (lf 3522863) (lf 111060607123476) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1204359) (lf 3522881) (lf 8560280123490093989908) (lf 1204359)) (node (lf 1826977) (lf 116559171977292) (lf 1826977) (lf 1826977)) (node (lf 129207314800843) (lf 7822257249148155150376) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846250155) (lf 945860936114782244) (lf 16846250155) (lf 16846250155))) (node (node (lf 10268844169) (lf 3342701) (lf 13288128568) (lf 10268844169)) (node (lf 8486322024707362447522) (lf 963849490866208784) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 6241820755) (lf 1080980466318344236) (lf 6241820755) (lf 6241820755)) (node (lf 16846315731) (lf 122608700391480) (lf 16846315731) (lf 16846315731))) (node (node (lf 1224996691971784712) (lf 702645107102547992) (lf 8560280149878373056580) (lf 1224996691971784712)) (node (lf 8781505959233624260750) (lf 8855220865286147522584) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9224371956933029675210) (lf 1116998268757835840) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139105067180253) (lf 7231862342004387381256) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1253401) (lf 107215269134380) (lf 1253401) (lf 1253401)) (node (lf 138551351525532) (lf 864776894657429532) (lf 138551351525532) (lf 138551351525532)) (node (lf 7852630117) (lf 891817738707189768) (lf 7852630117) (lf 7852630117)) (node (lf 3326217) (lf 120955675049996) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2483200005) (lf 3244363) (lf 1044925280483213348) (lf 2483200005)) (node (lf 2214797329) (lf 1117009268907638868) (lf 2214797329) (lf 2214797329)) (node (lf 51132458639373) (lf 7822347321140702724136) (lf 51132458639373) (lf 51132458639373)) (node (lf 139104396091621) (lf 1062972118746890278) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 13624500363) (lf 3187075) (lf 13288505414) (lf 13624500363)) (node (lf 10920940896786378440712) (lf 1134986279256686608) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 64327672045589) (lf 7822284274044454305838) (lf 64327672045589) (lf 64327672045589)) (node (lf 7986667575) (lf 1062972120760156228) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013707411) (lf 927848735823216664) (lf 8707908158857985982556) (lf 12013707411)) (node (lf 1499191) (lf 864774696439644184) (lf 1499191) (lf 1499191)) (node (lf 8389369933) (lf 954876376337989708) (lf 8389369933) (lf 8389369933)) (node (lf 2105583) (lf 115457848393736) (lf 2105583) (lf 2105583))) (node (node (lf 3959660571) (lf 819750800632234030) (lf 3959660571) (lf 3959660571)) (node (lf 565315) (lf 9297996768450533867548) (lf 565315) (lf 565315)) (node (lf 7047274567) (lf 122604942196748) (lf 7047274567) (lf 7047274567)) (node (lf 3391773) (lf 8117450174931155845132) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4764803079) (lf 3342675) (lf 93469628776486) (lf 4764803079)) (node (lf 352291) (lf 6198790635077291409424) (lf 352291) (lf 352291)) (node (lf 16040714443) (lf 837765192095219756) (lf 16040714443) (lf 16040714443)) (node (lf 16175194343) (lf 1564728) (lf 16175194343) (lf 16175194343))) (node (node (lf 702640716170477700) (lf 95668450910254) (lf 945853783786061874) (lf 702640716170477700)) (node (lf 32438747488267) (lf 8855139800492854706200) (lf 32438747488267) (lf 32438747488267)) (node (lf 12618104419007622332438) (lf 9298276001523035996206) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8121131065) (lf 1062960575552520266) (lf 8121131065) (lf 8121131065))) (node (node (lf 10182981046451145187332) (lf 878307490923020316) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 35737953558569) (lf 7896134288639582126104) (lf 35737953558569) (lf 35737953558569)) (node (lf 1827035) (lf 1117024657037197388) (lf 1827035) (lf 1827035)) (node (lf 1056893) (lf 8560280116893024223240) (lf 1056893) (lf 1056893))) (node (node (lf 51129505521685) (lf 878307492667850806) (lf 51129505521685) (lf 51129505521685)) (node (lf 14295801989) (lf 9150512887853136592924) (lf 14295801989) (lf 14295801989)) (node (lf 66528037642343) (lf 14966489108) (lf 66528037642343) (lf 66528037642343)) (node (lf 3326247) (lf 8707908114877520871436) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9739988966106397196292) (lf 3514795) (lf 107763548586026) (lf 9739988966106397196292)) (node (lf 1368103) (lf 9150287701274697891856) (lf 1368103) (lf 1368103)) (node (lf 63228026183699) (lf 927847081589604396) (lf 63228026183699) (lf 63228026183699)) (node (lf 132507192107241) (lf 1564788) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 9731956875) (lf 878304191582781456) (lf 111058459639864) (lf 9731956875)) (node (lf 11068532857727317475340) (lf 819738698689380376) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 696345) (lf 9150666024534118629430) (lf 696345) (lf 696345)) (node (lf 16980599003) (lf 5460866824533992112136) (lf 16980599003) (lf 16980599003))) (node (node (lf 1237015) (lf 783718705078321192) (lf 1237015) (lf 1237015)) (node (lf 11585104751532957843482) (lf 756690502258327580) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1876131) (lf 8855419057754612645974) (lf 1876131) (lf 1876131)) (node (lf 3187075) (lf 738667312487628812) (lf 3187075) (lf 3187075))) (node (node (lf 121506840682637) (lf 105558217089088) (lf 121506840682637) (lf 121506840682637)) (node (lf 1908935) (lf 92364077367336) (lf 1908935) (lf 1908935)) (node (lf 16712081641) (lf 105013293514772) (lf 16712081641) (lf 16712081641)) (node (lf 3326259) (lf 129752305074196) (lf 3326259) (lf 3326259)))))) (node (node (node (node (node (lf 286725) (lf 3359035) (lf 1044916484390191124) (lf 286725)) (node (lf 8117288054694580748428) (lf 963877535526600768) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15637979273) (lf 1080956277062205480) (lf 15637979273) (lf 15637979273)) (node (lf 1925227) (lf 11006369828) (lf 1925227) (lf 1925227))) (node (node (lf 84122371432583) (lf 3260771) (lf 801734195918815274) (lf 84122371432583)) (node (lf 56628540137479) (lf 756683907336044560) (lf 56628540137479) (lf 56628540137479)) (node (lf 133605092925651) (lf 113254932774956) (lf 133605092925651) (lf 133605092925651)) (node (lf 17248952557) (lf 891817741525762098) (lf 17248952557) (lf 17248952557))) (node (node (lf 13892706443) (lf 954852740864573456) (lf 120954064437304) (lf 13892706443)) (node (lf 11142328850567594852366) (lf 954846689523761176) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 67626206978123) (lf 1116994970222952506) (lf 67626206978123) (lf 67626206978123)) (node (lf 16846119099) (lf 630578718380752904) (lf 16846119099) (lf 16846119099))) (node (node (lf 5838921751) (lf 92369916100648) (lf 5838921751) (lf 5838921751)) (node (lf 9224227823600260169882) (lf 756690504405811228) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990891) (lf 9298276037806919712880) (lf 1990891) (lf 1990891)) (node (lf 3285391) (lf 8707610877302113878028) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597579) (lf 3260741) (lf 107763145932836) (lf 1597579)) (node (lf 1237135) (lf 138549404860492) (lf 1237135) (lf 1237135)) (node (lf 981897982089117834) (lf 7896071247040891846696) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 62129722712141) (lf 1062972118612672548) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 2885787659) (lf 3482023) (lf 15838576696) (lf 2885787659)) (node (lf 31338833174565) (lf 9150368766067990708240) (lf 31338833174565) (lf 31338833174565)) (node (lf 64327135158341) (lf 1135024762163740716) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727329415253) (lf 115461539381304) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 9731940489) (lf 83565836787736) (lf 1062957271984472132) (lf 9731940489)) (node (lf 11289920815357025861650) (lf 7600878297068635340824) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1810525) (lf 7896161332227578953792) (lf 1810525) (lf 1810525)) (node (lf 17249050845) (lf 8560036922513145774088) (lf 17249050845) (lf 17249050845))) (node (node (lf 3825410057) (lf 116561319460908) (lf 3825410057) (lf 3825410057)) (node (lf 516143) (lf 981870486713892892) (lf 516143) (lf 516143)) (node (lf 6778560549) (lf 1044940126038065160) (lf 6778560549) (lf 6778560549)) (node (lf 3375377) (lf 7305712370893166362636) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11074084997) (lf 3457357) (lf 8117450188125295378468) (lf 11074084997)) (node (lf 532513) (lf 1117010368419266646) (lf 532513) (lf 532513)) (node (lf 12249124496039062568972) (lf 8855392010868080934952) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 138554371817700) (lf 105014769418282) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 42333143932939) (lf 3506557) (lf 127557442535506) (lf 42333143932939)) (node (lf 92919873962120) (lf 9150548910053085855760) (lf 92919873962120) (lf 92919873962120)) (node (lf 121510330671253) (lf 1080959575597350958) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577880279) (lf 945864786217418822) (lf 16577880279) (lf 16577880279))) (node (node (lf 14161240211) (lf 1116982327987077144) (lf 14161240211) (lf 14161240211)) (node (lf 65424633258007) (lf 8855301930079440338968) (lf 65424633258007) (lf 65424633258007)) (node (lf 68725718491165) (lf 963886874261880908) (lf 68725718491165) (lf 68725718491165)) (node (lf 2056415) (lf 7305712368694143107080) (lf 2056415) (lf 2056415))) (node (node (lf 10537361555) (lf 954858789453594670) (lf 10537361555) (lf 10537361555)) (node (lf 1630403) (lf 8043645193033766928412) (lf 1630403) (lf 1630403)) (node (lf 16040927463) (lf 945860934504169484) (lf 16040927463) (lf 16040927463)) (node (lf 3473695) (lf 8560181039900245147660) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11208351879) (lf 3359067) (lf 107763280150566) (lf 11208351879)) (node (lf 1466531) (lf 684626313297985552) (lf 1466531) (lf 1466531)) (node (lf 1695889) (lf 1135002771930857516) (lf 1695889) (lf 1695889)) (node (lf 16040714415) (lf 14966898758) (lf 16040714415) (lf 16040714415))) (node (node (lf 85771571798148) (lf 138549404860483) (lf 945853786067976242) (lf 85771571798148)) (node (lf 129205167055019) (lf 6862945483724127797272) (lf 129205167055019) (lf 129205167055019)) (node (lf 1108007568553951430) (lf 7896071254737473241142) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16712122600) (lf 1044950575089516626) (lf 16712122600) (lf 16712122600))) (node (node (lf 14295408787) (lf 963877533110681628) (lf 14295408787) (lf 14295408787)) (node (lf 66524279136281) (lf 9150539907251877609496) (lf 66524279136281) (lf 66524279136281)) (node (lf 942181) (lf 9150539936938691559502) (lf 942181) (lf 942181)) (node (lf 1056881) (lf 7453151215494289850380) (lf 1056881) (lf 1056881))) (node (node (lf 10478164982626875817996) (lf 1135007172595253302) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 12027664488512300269574) (lf 9150548916650155622428) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13282196222757368004648) (lf 891817739512496148) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3375405) (lf 91269397528596) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522875) (lf 7748515297854340235284) (lf 77978150488493595035746308)) (node (lf 188431) (lf 1080971125838446656) (lf 188431) (lf 188431)) (node (lf 50033081294923) (lf 9150368779262130241576) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040960235) (lf 1004400584444756004) (lf 16040960235) (lf 16040960235))) (node (node (lf 10268778631) (lf 3211625) (lf 107764085456946) (lf 10268778631)) (node (lf 96218610196615) (lf 9297915697060171284496) (lf 96218610196615) (lf 96218610196615)) (node (lf 133605361377491) (lf 131948912148524) (lf 133605361377491) (lf 133605361377491)) (node (lf 7986913395) (lf 990896933328093234) (lf 7986913395) (lf 7986913395))) (node (node (lf 7600842263877932630150) (lf 981874338628845584) (lf 8707755023276515573828) (lf 7600842263877932630150)) (node (lf 131403384971431) (lf 1116976278525018136) (lf 131403384971431) (lf 131403384971431)) (node (lf 121510733439179) (lf 9150566947541339553850) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727329366109) (lf 8559919828922833928200) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14429659287) (lf 1080956280485314600) (lf 14429659287) (lf 14429659287)) (node (lf 1532061) (lf 8043537106642709839900) (lf 1532061) (lf 1532061)) (node (lf 1990819) (lf 860277697908342792) (lf 1990819) (lf 1990819)) (node (lf 3350935) (lf 8707628891700623392780) (lf 3350935) (lf 3350935)))) (node (node (node (lf 872488965) (lf 3211591) (lf 127554355527716) (lf 872488965)) (node (lf 1826959) (lf 1080977173353726030) (lf 1826959) (lf 1826959)) (node (lf 51132458688581) (lf 927833887450169384) (lf 51132458688581) (lf 51132458688581)) (node (lf 68727060930605) (lf 14966636582) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10403029131) (lf 3195253) (lf 120959433146436) (lf 10403029131)) (node (lf 57728185999399) (lf 837748700628860944) (lf 57728185999399) (lf 57728185999399)) (node (lf 7852499029) (lf 1135043453861691436) (lf 7852499029) (lf 7852499029)) (node (lf 13724918087124272316500) (lf 12818743352) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1543675923) (lf 878297595049787416) (lf 8560235117180634153034) (lf 1543675923)) (node (lf 16308986035) (lf 9297978751853001097240) (lf 16308986035) (lf 16308986035)) (node (lf 6241869853) (lf 8043744292016778559552) (lf 6241869853) (lf 6241869853)) (node (lf 1056879) (lf 7453250292487068925960) (lf 1056879) (lf 1056879))) (node (node (lf 720660063086346376) (lf 131952334995500) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1564847) (lf 783712102170083356) (lf 1564847) (lf 1564847)) (node (lf 15906676933) (lf 860277698176778252) (lf 15906676933) (lf 15906676933)) (node (lf 3522833) (lf 909804095509299212) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13221601413) (lf 3457359) (lf 8560181053094384680996) (lf 13221601413)) (node (lf 10805780625) (lf 1135026963804553306) (lf 10805780625) (lf 10805780625)) (node (lf 61028197556295) (lf 9150548923247225389096) (lf 61028197556295) (lf 61028197556295)) (node (lf 7584211047) (lf 945860936517435434) (lf 7584211047) (lf 7584211047))) (node (node (lf 42334217707533) (lf 3408255) (lf 14764900444) (lf 42334217707533)) (node (lf 127554691580040) (lf 6715317487938654404632) (lf 127554691580040) (lf 127554691580040)) (node (lf 117112082825364) (lf 7896161322331974303790) (lf 117112082825364) (lf 117112082825364)) (node (lf 16577650871) (lf 1044943978019749958) (lf 16577650871) (lf 16577650871))) (node (node (lf 15944596496389) (lf 89620667007004) (lf 15944596496389) (lf 15944596496389)) (node (lf 100617327796375) (lf 954846689524023320) (lf 100617327796375) (lf 100617327796375)) (node (lf 139103053717661) (lf 1135023662652096588) (lf 139103053717661) (lf 139103053717661)) (node (lf 2023615) (lf 1062924286098341896) (lf 2023615) (lf 2023615))) (node (node (lf 14698111123) (lf 981880387217866798) (lf 14698111123) (lf 14698111123)) (node (lf 55531042086981) (lf 927827290380402716) (lf 55531042086981) (lf 55531042086981)) (node (lf 16040911047) (lf 105012756643852) (lf 16040911047) (lf 16040911047)) (node (lf 3195173) (lf 8707773006888699510796) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13356032135) (lf 3539291) (lf 129753513033766) (lf 13356032135)) (node (lf 10773096719422698307588) (lf 9150269686876188377104) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1728595) (lf 1080963973643681836) (lf 1728595) (lf 1728595)) (node (lf 70926084186217) (lf 14966997074) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 3154255887) (lf 878287698908119056) (lf 1044942872669356088) (lf 3154255887)) (node (lf 1053937981793255562) (lf 7822176175558769311768) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 9076798001593970114710) (lf 954863182198439990) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389615731) (lf 122609640308818) (lf 8389615731) (lf 8389615731))) (node (node (lf 10268876933) (lf 1116982328255512604) (lf 10268876933) (lf 10268876933)) (node (lf 66524279021593) (lf 9150548914451132366872) (lf 66524279021593) (lf 66524279021593)) (node (lf 942187) (lf 9150548947436481200212) (lf 942187) (lf 942187)) (node (lf 17249050865) (lf 738667308461096972) (lf 17249050865) (lf 17249050865))) (node (node (lf 121506572230805) (lf 954870335869190202) (lf 121506572230805) (lf 121506572230805)) (node (lf 13893165191) (lf 9150666010240467468316) (lf 13893165191) (lf 13893165191)) (node (lf 16175145191) (lf 945860935041040404) (lf 16175145191) (lf 16175145191)) (node (lf 3408175) (lf 9932570644) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1335429) (lf 3440961) (lf 8707773011286746021908) (lf 1335429)) (node (lf 1319063) (lf 1135014321366990912) (lf 1319063) (lf 1319063)) (node (lf 99740291179273090748661770) (lf 8855256902879259574312) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040943819) (lf 891817740586237988) (lf 16040943819) (lf 16040943819))) (node (node (lf 10268778629) (lf 3178861) (lf 129754318340146) (lf 10268778629)) (node (lf 100617059360903) (lf 79169937834000) (lf 100617059360903) (lf 100617059360903)) (node (lf 8929206032956583854226) (lf 1117005965339246636) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 7718199347) (lf 1062972119552196658) (lf 7718199347) (lf 7718199347))) (node (node (lf 10035172900632860393480) (lf 1116982327450206224) (lf 8117513256112264724548) (lf 10035172900632860393480)) (node (lf 1071961176664260774) (lf 783709903146827800) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 138003407855819) (lf 963875879145537600) (lf 138003407855819) (lf 138003407855819)) (node (lf 14020102025499227553884) (lf 8707529810309797806088) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 14429642887) (lf 100066497314860) (lf 14429642887) (lf 14429642887)) (node (lf 2072769) (lf 783712100156801052) (lf 2072769) (lf 2072769)) (node (lf 7852597349) (lf 860285394489851912) (lf 7852597349) (lf 7852597349)) (node (lf 3211529) (lf 108861046964236) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1409392645) (lf 3342663) (lf 7748434241857140441124) (lf 1409392645)) (node (lf 2214830097) (lf 981901280086278228) (lf 2214830097) (lf 2214830097)) (node (lf 51132458688525) (lf 1080956277062467624) (lf 51132458688525) (lf 51132458688525)) (node (lf 110016382146554406048989228) (lf 1004413778718703654) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 13624270987) (lf 3252619) (lf 120959567364166) (lf 13624270987)) (node (lf 57727112224777) (lf 9150449830861283524624) (lf 57727112224777) (lf 57727112224777)) (node (lf 7852433429) (lf 7822257252446690033710) (lf 7852433429) (lf 7852433429)) (node (lf 8121147479) (lf 1004418178778546244) (lf 8121147479) (lf 8121147479))) (node (node (lf 5570453523) (lf 878307490654584856) (lf 8707908148962381332554) (lf 5570453523)) (node (lf 12013838485) (lf 7896044216647034552344) (lf 12013838485) (lf 12013838485)) (node (lf 6241820749) (lf 9150666030031676768320) (lf 6241820749) (lf 6241820749)) (node (lf 14093889000144529899582) (lf 9127264264) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 87971199107208) (lf 136352529055788) (lf 87971199107208) (lf 87971199107208)) (node (lf 1441222253865320480) (lf 7822239228152575868956) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 1892455) (lf 14966423564) (lf 1892455) (lf 1892455)) (node (lf 3293461) (lf 7305793435686459179020) (lf 3293461) (lf 3293461)))) (node (node (node (lf 7231862348606289805445) (lf 3195219) (lf 8560280132286187012132) (lf 7231862348606289805445)) (node (lf 1335331) (lf 1135043453861691459) (lf 1335331) (lf 1335331)) (node (lf 1504262753983479822) (lf 9150666016837537234984) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 7449927727) (lf 105014769909802) (lf 7449927727) (lf 7449927727))) (node (node (lf 81000834017453136196747268) (lf 89619861889040) (lf 882803388063350834) (lf 81000834017453136196747268)) (node (lf 58827026571307) (lf 7822122132363240767512) (lf 58827026571307) (lf 58827026571307)) (node (lf 5839151175) (lf 9298113871936450363438) (lf 5839151175) (lf 5839151175)) (node (lf 8121147449) (lf 122608835002438) (lf 8121147449) (lf 8121147449))) (node (node (lf 10182981046451145187346) (lf 878301993364799516) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 1107989974220161174) (lf 1116976278525280280) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 138553297944732) (lf 1080983764853276748) (lf 138553297944732) (lf 138553297944732)) (node (lf 2105473) (lf 8117477194329896861704) (lf 2105473) (lf 2105473))) (node (node (lf 8043618171440365453450) (lf 1135002774548742190) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11953940565910645915652) (lf 1080949679992700956) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15503777959) (lf 860280997248581652) (lf 15503777959) (lf 15503777959)) (node (lf 3326245) (lf 945832895347048460) (lf 3326245) (lf 3326245)))) (node (node (node (lf 22541666164741) (lf 3440993) (lf 91267250192422) (lf 22541666164741)) (node (lf 11342749829) (lf 7084252365015470014480) (lf 11342749829) (lf 11342749829)) (node (lf 63227623530515) (lf 102259682132012) (lf 63227623530515) (lf 63227623530515)) (node (lf 1657395039200723052) (lf 15571083368) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 3154239495) (lf 783715955024183312) (lf 1044943972181000248) (lf 3154239495)) (node (lf 59926403964965) (lf 9150341748868272947224) (lf 59926403964965) (lf 59926403964965)) (node (lf 712729) (lf 9150539923744552026166) (lf 712729) (lf 712729)) (node (lf 8255135803) (lf 127556167565416) (lf 8255135803) (lf 8255135803))) (node (node (lf 14295474325) (lf 92361929850915) (lf 14295474325) (lf 14295474325)) (node (lf 11584834533905444192282) (lf 9150666008041444212760) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1925349) (lf 9150666041026793046100) (lf 1925349) (lf 1925349)) (node (lf 17248952513) (lf 8117306059743079727116) (lf 17248952513) (lf 17248952513))) (node (node (lf 88521223348365) (lf 1135009371618508858) (lf 88521223348365) (lf 88521223348365)) (node (lf 1630405) (lf 819747494782402600) (lf 1630405) (lf 1630405)) (node (lf 16175145189) (lf 1044940126843371540) (lf 16175145189) (lf 16175145189)) (node (lf 3162419) (lf 115458653700116) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1335431) (lf 3547567) (lf 91270471270436) (lf 1335431)) (node (lf 1269911) (lf 116561319460940) (lf 1269911) (lf 1269911)) (node (lf 120410416439435) (lf 8855274917277769089064) (lf 120410416439435) (lf 120410416439435)) (node (lf 15772246187) (lf 1004418176631062564) (lf 15772246187) (lf 15772246187))) (node (node (lf 11342585993) (lf 3285391) (lf 13556596792) (lf 11342585993)) (node (lf 8486285992611741450374) (lf 1080943082922672144) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5704933445) (lf 1117009263874179116) (lf 5704933445) (lf 5704933445)) (node (lf 16846315699) (lf 108864469516344) (lf 16846315699) (lf 16846315699))) (node (node (lf 1224996691971768328) (lf 702645109250031640) (lf 8707854102468317904964) (lf 1224996691971768328)) (node (lf 1466419) (lf 9150368770466037219352) (lf 1466419) (lf 1466419)) (node (lf 8191345281055680184474) (lf 1135012667535753280) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980599021) (lf 8560027915313891016712) (lf 16980599021) (lf 16980599021))) (node (node (lf 1677910025) (lf 10939367468) (lf 1677910025) (lf 1677910025)) (node (lf 1564735) (lf 85767007600668) (lf 1564735) (lf 1564735)) (node (lf 7315693637) (lf 909832137216704520) (lf 7315693637) (lf 7315693637)) (node (lf 3178765) (lf 127552744914956) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630683653) (lf 3293515) (lf 1062939679261130788) (lf 4630683653)) (node (lf 4362346521) (lf 1135023667417153620) (lf 4362346521) (lf 4362346521)) (node (lf 59928551661581) (lf 9150512894450206359592) (lf 59928551661581) (lf 59928551661581)) (node (lf 1135039063399416036) (lf 122606687518758) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 7453250302387237781643) (lf 3219847) (lf 120959835799626) (lf 7453250302387237781643)) (node (lf 92919941079177) (lf 7896161305839299887120) (lf 92919941079177) (lf 92919941079177)) (node (lf 64327135043605) (lf 9150449847353957941294) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712130803) (lf 107764958265412) (lf 16712130803) (lf 16712130803))) (node (node (lf 14161191059) (lf 954870333587488792) (lf 1044956067614490716) (lf 14161191059)) (node (lf 31339772796967) (lf 7600923333064909127704) (lf 31339772796967) (lf 31339772796967)) (node (lf 6241755165) (lf 981897974504865868) (lf 6241755165) (lf 6241755165)) (node (lf 2105567) (lf 120955406614536) (lf 2105567) (lf 2105567))) (node (node (lf 6107144219) (lf 837765199141748782) (lf 6107144219) (lf 6107144219)) (node (lf 581699) (lf 864776895462899740) (lf 581699) (lf 581699)) (node (lf 7047274535) (lf 1004410478438940684) (lf 7047274535) (lf 7047274535)) (node (lf 3473693) (lf 8560172032700990390284) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4765048839) (lf 3424599) (lf 6567806593440074252326) (lf 4765048839)) (node (lf 417827) (lf 684626311150501904) (lf 417827) (lf 417827)) (node (lf 13893197967) (lf 864786790262095916) (lf 13893197967) (lf 13893197967)) (node (lf 16175194319) (lf 1826872) (lf 16175194319) (lf 16175194319))) (node (node (lf 702640716170477700) (lf 102265520676922) (lf 7305793456577180106802) (lf 702640716170477700)) (node (lf 90068884478223274941366282) (lf 9150287705672744402968) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 135804116164807) (lf 7822257256844736544822) (lf 135804116164807) (lf 135804116164807)) (node (lf 8121032761) (lf 1062972121162809418) (lf 8121032761) (lf 8121032761))) (node (node (lf 86321931657363) (lf 89620667269148) (lf 86321931657363) (lf 86321931657363)) (node (lf 35737953558553) (lf 8855364980474223640600) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827031) (lf 1135039055815114828) (lf 1827031) (lf 1827031)) (node (lf 8658067521) (lf 8707908112678497615880) (lf 8658067521) (lf 8658067521))) (node (node (lf 51129237020685) (lf 954863187500105782) (lf 51129237020685) (lf 51129237020685)) (node (lf 1026937276495052932) (lf 8855392004271011168284) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 66528037642281) (lf 860285395295158292) (lf 66528037642281) (lf 66528037642281)) (node (lf 3424553) (lf 1044912087149379596) (lf 3424553) (lf 3424553)))) (node (node (node (lf 9740061023700435124228) (lf 3539297) (lf 120957688315946) (lf 9740061023700435124228)) (node (lf 30239724216359) (lf 9297861653864642740240) (lf 30239724216359) (lf 30239724216359)) (node (lf 102157552558725185994768402) (lf 954868679756480556) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16175194349) (lf 1826932) (lf 16175194349) (lf 16175194349))) (node (node (lf 9731956871) (lf 864780748316999696) (lf 990907372917112888) (lf 9731956871)) (node (lf 1351139264859291660) (lf 837753097467297816) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 991257) (lf 9298276005921082507318) (lf 991257) (lf 991257)) (node (lf 16980598971) (lf 6051162634893771505672) (lf 16980598971) (lf 16980598971))) (node (node (lf 1677910035) (lf 819747502097350696) (lf 1677910035) (lf 1677910035)) (node (lf 12550824107) (lf 6420223628153316507676) (lf 12550824107) (lf 12550824107)) (node (lf 1925351) (lf 9150566962934502342742) (lf 1925351) (lf 1925351)) (node (lf 3195139) (lf 6272640659568023879692) (lf 3195139) (lf 3195139))) (node (node (lf 10537312397) (lf 107215269232704) (lf 10537312397) (lf 10537312397)) (node (lf 1630345) (lf 927833887449907240) (lf 1630345) (lf 1630345)) (node (lf 136905372803241) (lf 122605479559188) (lf 136905372803241) (lf 136905372803241)) (node (lf 3424567) (lf 9933062164) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 548869) (lf 3391803) (lf 1062930883168108564) (lf 548869)) (node (lf 270363) (lf 981890282822516800) (lf 270363) (lf 270363)) (node (lf 1908873) (lf 1116985074618040360) (lf 1908873) (lf 1908873)) (node (lf 7315742795) (lf 12819136548) (lf 7315742795) (lf 7315742795))) (node (node (lf 92918464454791) (lf 3309923) (lf 1062942977796014122) (lf 92918464454791)) (node (lf 88859811084653856798556166) (lf 7895963147455695224848) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 118211795902611) (lf 116553870311468) (lf 118211795902611) (lf 118211795902611)) (node (lf 17248952553) (lf 1004411580500721714) (lf 17248952553) (lf 17248952553))) (node (node (lf 11745222791) (lf 954870333050617872) (lf 1062977062656868408) (lf 11745222791)) (node (lf 11142328850567594819598) (lf 963853888912719896) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12765561280206010400794) (lf 1135009369000869946) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 9298289549712696230074) (lf 7231754255613330292744) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10268893331) (lf 954870334661230632) (lf 10268893331) (lf 10268893331)) (node (lf 1581243) (lf 7600815248872875294748) (lf 1581243) (lf 1581243)) (node (lf 1925315) (lf 122609640030271) (lf 1925315) (lf 1925315)) (node (lf 3293443) (lf 93467883945996) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1597587) (lf 3293509) (lf 108862657576996) (lf 1597587)) (node (lf 1564823) (lf 138551552344140) (lf 1564823) (lf 1564823)) (node (lf 1053955576127045770) (lf 8855301938875533361192) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 68726792478797) (lf 105014367256612) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 5033271307) (lf 3506545) (lf 950328) (lf 5033271307)) (node (lf 22542605918217) (lf 7084369458605781860368) (lf 22542605918217) (lf 22542605918217)) (node (lf 46734814781461) (lf 1080983764853276716) (lf 46734814781461) (lf 46734814781461)) (node (lf 68727597867093) (lf 120959097602104) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10805715085) (lf 89620398571544) (lf 8707773038774536716358) (lf 10805715085)) (node (lf 12550856883) (lf 7822239225953552613400) (lf 12550856883) (lf 12550856883)) (node (lf 6241869909) (lf 8855392024062220468288) (lf 6241869909) (lf 6241869909)) (node (lf 16980484317) (lf 93467615510536) (lf 16980484317) (lf 16980484317))) (node (node (lf 84626873552489231146975240) (lf 117658683621420) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1581247) (lf 1080949679992438812) (lf 1581247) (lf 1581247)) (node (lf 15906709733) (lf 1062954524547579912) (lf 15906709733) (lf 15906709733)) (node (lf 3408145) (lf 7748434228663000907788) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13221568645) (lf 3490125) (lf 8560172045895129923620) (lf 13221568645)) (node (lf 10805813401) (lf 1135024766928781398) (lf 10805813401) (lf 10805813401)) (node (lf 12249124504285601153036) (lf 9150539916047970631720) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 138554573168868) (lf 1004410480452206634) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 15944059559941) (lf 3539325) (lf 14093811794) (lf 15944059559941)) (node (lf 127554691580068) (lf 6198808653873847435288) (lf 127554691580068) (lf 127554691580068)) (node (lf 120960574963908) (lf 1116988373153185838) (lf 120960574963908) (lf 120960574963908)) (node (lf 16577880247) (lf 1004418178912763974) (lf 16577880247) (lf 16577880247))) (node (node (lf 14161436819) (lf 1116999920173121560) (lf 14161436819) (lf 14161436819)) (node (lf 65424633159703) (lf 9150449835259330035736) (lf 65424633159703) (lf 65424633159703)) (node (lf 139103053766869) (lf 981901273039798348) (lf 139103053766869) (lf 139103053766869)) (node (lf 2056383) (lf 7748434226463977652232) (lf 2056383) (lf 2056383))) (node (node (lf 10537361547) (lf 954870335063883822) (lf 10537361547) (lf 10537361547)) (node (lf 1663171) (lf 8855301932278463594524) (lf 1663171) (lf 1663171)) (node (lf 16577798375) (lf 1004418175020449804) (lf 16577798375) (lf 16577798375)) (node (lf 3490079) (lf 8707754992490189996044) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13355835527) (lf 3391835) (lf 108862791794726) (lf 13355835527)) (node (lf 1351717) (lf 7822104113566684741648) (lf 1351717) (lf 1351717)) (node (lf 16174932113) (lf 864791188308672556) (lf 16174932113) (lf 16174932113)) (node (lf 8855513644349823500462) (lf 13557555274) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1171471) (lf 734170311808974864) (lf 8560280139982768406578) (lf 1171471)) (node (lf 129204361715851) (lf 7084306412609045069848) (lf 129204361715851) (lf 129204361715851)) (node (lf 999917328870719638) (lf 8855301946572114755638) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 140754200477928) (lf 1062964973599031378) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 86321931657349) (lf 981874339434151964) (lf 86321931657349) (lf 86321931657349)) (node (lf 35737953443865) (lf 9298113859841822457880) (lf 35737953443865) (lf 35737953443865)) (node (lf 827459) (lf 9150548944137946316878) (lf 827459) (lf 827459)) (node (lf 8657969217) (lf 8559955859918876213260) (lf 8657969217) (lf 8657969217))) (node (node (lf 10478164980977407000588) (lf 864793393975787578) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12027736546106338197510) (lf 9298122869240100470812) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13282196226605860044840) (lf 1004411578487455764) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3391789) (lf 8560036929110215540756) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1106053) (lf 3350935) (lf 8117450179329202356244) (lf 1106053)) (node (lf 516111) (lf 1116998271643877440) (lf 516111) (lf 516111)) (node (lf 58829174317131) (lf 7084369471799921393704) (lf 58829174317131) (lf 58829174317131)) (node (lf 16846266603) (lf 105014366765092) (lf 16846266603) (lf 16846266603))) (node (node (lf 11342520455) (lf 3260777) (lf 108863597101106) (lf 11342520455)) (node (lf 127005338443943) (lf 783705503087034384) (lf 127005338443943) (lf 127005338443943)) (node (lf 8929206034056162730178) (lf 136347495530540) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 8255348851) (lf 1004423675128807474) (lf 8255348851) (lf 8255348851))) (node (node (lf 1187857) (lf 981891930814890000) (lf 891820486144081988) (lf 1187857)) (node (lf 131403384971407) (lf 1134990677302935576) (lf 131403384971407) (lf 131403384971407)) (node (lf 138003542139091) (lf 9150666026733141884986) (lf 138003542139091) (lf 138003542139091)) (node (lf 114852675792889672658419804) (lf 8707493781512778776584) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12282159251) (lf 1116999921246863400) (lf 12282159251) (lf 12282159251)) (node (lf 2072763) (lf 8855193845887406506012) (lf 2072763) (lf 2072763)) (node (lf 8929278100447367282850) (lf 860280996443275272) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3482023) (lf 97865930522636) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1409359877) (lf 3227975) (lf 129753378816036) (lf 1409359877)) (node (lf 8191210140627507527822) (lf 1117005970372755534) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 59928551710789) (lf 954855485617045544) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129722466349) (lf 1004400584578973734) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 11476770955) (lf 3277173) (lf 127556503011396) (lf 11476770955)) (node (lf 57727112241161) (lf 864770298393133072) (lf 57727112241161) (lf 57727112241161)) (node (lf 6241820693) (lf 7084369475098456277038) (lf 6241820693) (lf 6241820693)) (node (lf 13724936101522781798484) (lf 14966227000) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1812111379) (lf 819744752580083736) (lf 8707809069770579001418) (lf 1812111379)) (node (lf 8929061901273685835922) (lf 7084387477402337886232) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 68725718605901) (lf 9150548936441364922432) (lf 68725718605901) (lf 68725718605901)) (node (lf 1007735) (lf 8117333079141820743688) (lf 1007735) (lf 1007735))) (node (node (lf 720660063086346376) (lf 136347495268387) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1581121) (lf 7822203199355556839452) (lf 1581121) (lf 1581121)) (node (lf 15906676901) (lf 1004393985764278284) (lf 15906676901) (lf 15906676901)) (node (lf 3178773) (lf 1044912086343680012) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11074183301) (lf 3490127) (lf 8117477209723059650596) (lf 11074183301)) (node (lf 12953329817) (lf 1135039058432458864) (lf 12953329817) (lf 12953329817)) (node (lf 43435743043599) (lf 9298122875837170237480) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584211023) (lf 1004418177033715754) (lf 7584211023) (lf 7584211023))) (node (node (lf 24740957888517) (lf 3473791) (lf 129757942218856) (lf 24740957888517)) (node (lf 127554691563656) (lf 6862891440528599253016) (lf 127554691563656) (lf 127554691563656)) (node (lf 990909030104334484) (lf 8043735274921919152174) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 9150697582724241866934) (lf 1062958376529264710) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 46731190542357) (lf 107212853051420) (lf 46731190542357) (lf 46731190542357)) (node (lf 135801968418983) (lf 963853888912982040) (lf 135801968418983) (lf 135801968418983)) (node (lf 138553297944788) (lf 981902372551442508) (lf 138553297944788) (lf 138553297944788)) (node (lf 1958111) (lf 7453367386077380771848) (lf 1958111) (lf 1958111))) (node (node (lf 12550627467) (lf 1080959579020197934) (lf 12550627467) (lf 12550627467)) (node (lf 11953940565911115702338) (lf 954848888547278876) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 16040911015) (lf 122604942688268) (lf 16040911015) (lf 16040911015)) (node (lf 3227941) (lf 909804098328018956) (lf 3227941) (lf 3227941)))) (node (node (node (lf 7305658333200028598407) (lf 3318163) (lf 11141021734) (lf 7305658333200028598407)) (node (lf 88255274378863047984037892) (lf 9297843639466133225488) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 63227757764691) (lf 1116992771199516716) (lf 63227757764691) (lf 63227757764691)) (node (lf 13577380161132323242088) (lf 14765514844) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 5301739535) (lf 756694357259911184) (lf 1062957271447273528) (lf 5301739535)) (node (lf 1053944578863022218) (lf 7895963151853741735960) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 712789) (lf 1116992771199696950) (lf 712789) (lf 712789)) (node (lf 8389615707) (lf 1062970471157170268) (lf 8389615707) (lf 8389615707))) (node (node (lf 117108257235077) (lf 1116999920441557020) (lf 117108257235077) (lf 117108257235077)) (node (lf 11511308769138242289688) (lf 9298122867041077215256) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 942147) (lf 9298122900026426048596) (lf 942147) (lf 942147)) (node (lf 17249050817) (lf 7231862344203410636812) (lf 17249050817) (lf 17249050817))) (node (node (lf 10537361549) (lf 963877535123947578) (lf 10537361549) (lf 10537361549)) (node (lf 15503909063) (lf 9298239962830412316700) (lf 15503909063) (lf 15503909063)) (node (lf 16712016103) (lf 1004418175557320724) (lf 16712016103) (lf 16712016103)) (node (lf 3457327) (lf 107762072190996) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1597573) (lf 3473729) (lf 8117513229723985657876) (lf 1597573)) (node (lf 1319055) (lf 113260637044812) (lf 1319055) (lf 1319055)) (node (lf 99740291233316286277107722) (lf 9150404808059149271080) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040943787) (lf 1004411579561197604) (lf 16040943787) (lf 16040943787))) (node (node (lf 11342520453) (lf 3244397) (lf 11946328114) (lf 11342520453)) (node (lf 127005875364007) (lf 927820693310373904) (lf 127005875364007) (lf 127005875364007)) (node (lf 8929206034056095482002) (lf 1135020364117164076) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880275) (lf 105015306780722) (lf 16577880275) (lf 16577880275))) (node (node (lf 1224988445433233416) (lf 1116999919636250640) (lf 8707809066472044118084) (lf 1224988445433233416)) (node (lf 1071961176664260750) (lf 7822203197156533583896) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 120410684874907) (lf 981890277923455040) (lf 120410684874907) (lf 120410684874907)) (node (lf 14020088513050675347548) (lf 6272631650169745866760) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 14429905047) (lf 102265520603180) (lf 14429905047) (lf 14429905047)) (node (lf 16980123805) (lf 819740897712635932) (lf 16980123805) (lf 16980123805)) (node (lf 7047258181) (lf 105012487716872) (lf 7047258181) (lf 7047258181)) (node (lf 3260681) (lf 111060070252556) (lf 3260681) (lf 3260681)))) (node (node (node (lf 2483134469) (lf 3162443) (lf 801730901410463780) (lf 2483134469)) (node (lf 4362346525) (lf 1080980469741125716) (lf 4362346525) (lf 4362346525)) (node (lf 59928551710733) (lf 1116985074618302504) (lf 59928551710733) (lf 59928551710733)) (node (lf 110016824868412175078228012) (lf 1004418176765280294) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 11476885643) (lf 3449251) (lf 127556637229126) (lf 11476885643)) (node (lf 57728185999369) (lf 954842291477512208) (lf 57728185999369) (lf 57728185999369)) (node (lf 64327672045637) (lf 9297996778346138517550) (lf 64327672045637) (lf 64327672045637)) (node (lf 8121147447) (lf 1004423676336767044) (lf 8121147447) (lf 8121147447))) (node (node (lf 10134659219) (lf 89620398833688) (lf 1062960570519355466) (lf 10134659219)) (node (lf 1351829) (lf 8855274908481676066840) (lf 1351829) (lf 1351829)) (node (lf 8389369941) (lf 9298239982621621616704) (lf 8389369941) (lf 8389369941)) (node (lf 2105595) (lf 107761266884616) (lf 2105595) (lf 2105595))) (node (node (lf 87971199090824) (lf 138549404860460) (lf 87971199090824) (lf 87971199090824)) (node (lf 140750441922720) (lf 9150404801462079504412) (lf 140750441922720) (lf 140750441922720)) (node (lf 7449944167) (lf 860285394758287372) (lf 7449944167) (lf 7449944167)) (node (lf 3326229) (lf 7453367388276404027404) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1105927) (lf 3277139) (lf 1044925281288912932) (lf 1105927)) (node (lf 303139) (lf 1135043458626453624) (lf 303139) (lf 303139)) (node (lf 1504262753983447054) (lf 9298239969427482083368) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 7449731119) (lf 122606955954218) (lf 7449731119) (lf 7449731119))) (node (node (lf 86321394720907) (lf 89620667195420) (lf 891810587452309554) (lf 86321394720907)) (node (lf 32438613270539) (lf 7895909108658213191704) (lf 32438613270539) (lf 32438613270539)) (node (lf 7986667591) (lf 9150548926545760272430) (lf 7986667591) (lf 7986667591)) (node (lf 8121131113) (lf 1004418179181199434) (lf 8121131113) (lf 8121131113))) (node (node (lf 10182981044251920580612) (lf 837759151358033948) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1107989974220062870) (lf 1134990677303197720) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1135028616763703452) (lf 1117012562409111628) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 8658067577) (lf 8707773004689676255240) (lf 8658067577) (lf 8658067577))) (node (node (lf 1286173) (lf 837769597188259894) (lf 1286173) (lf 1286173)) (node (lf 97926681115943859833552900) (lf 1116978477548535836) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 9076870068535266164902) (lf 1004396185324437524) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3162407) (lf 8560280119092047478796) (lf 3162407) (lf 3162407)))) (node (node (node (lf 22541666230281) (lf 3473761) (lf 97867943788586) (lf 22541666230281)) (node (lf 15369314469) (lf 702640711807500304) (lf 15369314469) (lf 15369314469)) (node (lf 63228026216531) (lf 1116994970222805036) (lf 63228026216531) (lf 63228026216531)) (node (lf 1657395039200723048) (lf 15839256684) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 5301723143) (lf 819744752043212816) (lf 1062958370958917688) (lf 5301723143)) (node (lf 59926403964941) (lf 9297915701458217795608) (lf 59926403964941) (lf 59926403964941)) (node (lf 8120885273) (lf 9298113876334496874550) (lf 8120885273) (lf 8120885273)) (node (lf 16980599027) (lf 129755190820972) (lf 16980599027) (lf 16980599027))) (node (node (lf 14295408773) (lf 92369915838504) (lf 14295408773) (lf 14295408773)) (node (lf 11585104751532957909034) (lf 9298239960631389061144) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1990885) (lf 9298239993616737894484) (lf 1990885) (lf 1990885)) (node (lf 1157563659344281792) (lf 8560027917512914272268) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 121506840682645) (lf 105558217064483) (lf 121506840682645) (lf 121506840682645)) (node (lf 15637995717) (lf 837761893560320040) (lf 15637995717) (lf 15637995717)) (node (lf 16712016101) (lf 1062954525352886292) (lf 16712016101) (lf 16712016101)) (node (lf 3277107) (lf 120956211920916) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1597575) (lf 3178821) (lf 93469494558756) (lf 1597575)) (node (lf 1269903) (lf 117660831105100) (lf 1269903) (lf 1269903)) (node (lf 129206509461643) (lf 9150422822457658785832) (lf 129206509461643) (lf 129206509461643)) (node (lf 9224444023324234301610) (lf 1004423674189283364) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11342651529) (lf 3375473) (lf 14093533240) (lf 11342651529)) (node (lf 8486322021408760414342) (lf 1116971880478507024) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7852433491) (lf 1135023662652096556) (lf 7852433491) (lf 7852433491)) (node (lf 16309182643) (lf 122608834625592) (lf 16309182643) (lf 16309182643))) (node (node (lf 9731956877) (lf 878287699444989976) (lf 990899677946413124) (lf 9731956877)) (node (lf 32439284424723) (lf 9297942723055982067736) (lf 32439284424723) (lf 32439284424723)) (node (lf 9224371956933029675162) (lf 7822347334334842257472) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599005) (lf 8707601867903835865096) (lf 16980599005) (lf 16980599005))) (node (node (lf 31337759285257) (lf 13086851116) (lf 31337759285257) (lf 31337759285257)) (node (lf 532543) (lf 927827290380140572) (lf 532543) (lf 532543)) (node (lf 7315693605) (lf 945860934235734024) (lf 7315693605) (lf 7315693605)) (node (lf 3244301) (lf 129751768203276) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630814725) (lf 3342667) (lf 90167738564644) (lf 4630814725)) (node (lf 270361) (lf 981902379597906006) (lf 270361) (lf 270361)) (node (lf 59929625468941) (lf 9298086847040151207976) (lf 59929625468941) (lf 59929625468941)) (node (lf 1135039063399416036) (lf 12819185706) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1155085) (lf 3375485) (lf 127556905664586) (lf 1155085)) (node (lf 128104447402149) (lf 8855391997673941401616) (lf 128104447402149) (lf 128104447402149)) (node (lf 121510330785989) (lf 927837185985052718) (lf 121510330785989) (lf 121510330785989)) (node (lf 16712130791) (lf 122608700784708) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013723795) (lf 963859940656201752) (lf 1062977063193772136) (lf 12013723795)) (node (lf 31339772796951) (lf 7822284261949826400280) (lf 31339772796951) (lf 31339772796951)) (node (lf 8389369885) (lf 1080977167783411788) (lf 8389369885) (lf 8389369885)) (node (lf 2105535) (lf 127552476479496) (lf 2105535) (lf 2105535))) (node (node (lf 3959644179) (lf 864786796906020910) (lf 3959644179) (lf 3959644179)) (node (lf 614467) (lf 7600923335263932383260) (lf 614467) (lf 614467)) (node (lf 7449927751) (lf 891817738975625228) (lf 7449927751) (lf 7449927751)) (node (lf 3490077) (lf 8707745985290935238668) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9597689991) (lf 3539287) (lf 765703199876530214) (lf 9597689991)) (node (lf 1351843) (lf 6420151563962208682000) (lf 1351843) (lf 1351843)) (node (lf 16040714439) (lf 95662612267052) (lf 16040714439) (lf 16040714439)) (node (lf 16175194287) (lf 13154902084) (lf 16175194287) (lf 16175194287))) (node (node (lf 79174300680324) (lf 107215269134371) (lf 7748515314347014651954) (lf 79174300680324)) (node (lf 90068884532266470469812234) (lf 9297861658262689251352) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 118211661586583) (lf 864791189114060854) (lf 118211661586583) (lf 118211661586583)) (node (lf 113643749955258445950943288) (lf 111063493148746) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10268876947) (lf 107212853313564) (lf 10268876947) (lf 10268876947)) (node (lf 66524816023607) (lf 9150512885654113337368) (lf 66524816023607) (lf 66524816023607)) (node (lf 1827023) (lf 1135043453861691468) (lf 1827023) (lf 1827023)) (node (lf 8658034801) (lf 6051198665889813790732) (lf 8658034801) (lf 8658034801))) (node (node (lf 10477894764999764770828) (lf 954870335600754742) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1630279) (lf 9150539909450900865052) (lf 1630279) (lf 1630279)) (node (lf 13282196226605860044900) (lf 1004400583371014164) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3162411) (lf 1062926485658894348) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9740061028098481635332) (lf 3162467) (lf 127554758180906) (lf 9740061028098481635332)) (node (lf 56628003282983) (lf 756683905188560912) (lf 56628003282983) (lf 56628003282983)) (node (lf 102158438002440724053245970) (lf 1080969471201902636) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16175194345) (lf 105015306289202) (lf 16175194345) (lf 16175194345))) (node (node (lf 11745239183) (lf 878307490117713936) (lf 1062964968028782648) (lf 11745239183)) (node (lf 1351139264859242508) (lf 864774695634173976) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 1549304248285167640) (lf 9150449853951027707962) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 16846315739) (lf 6124949611188743929864) (lf 16846315739) (lf 16846315739))) (node (node (lf 1677910023) (lf 837761900606865448) (lf 1677910023) (lf 1677910023)) (node (lf 16845856947) (lf 6715371533333206204444) (lf 16845856947) (lf 16845856947)) (node (lf 1990887) (lf 9298140915524447191126) (lf 1990887) (lf 1990887)) (node (lf 3219847) (lf 91268860657676) (lf 3219847) (lf 3219847))) (node (node (lf 121506572181645) (lf 927847087293972544) (lf 121506572181645) (lf 121506572181645)) (node (lf 15637995657) (lf 954855485616783400) (lf 15637995657) (lf 15637995657)) (node (lf 16175145129) (lf 1004393987374891044) (lf 16175145129) (lf 16175145129)) (node (lf 3506487) (lf 8560090972305744085012) (lf 3506487) (lf 3506487)))))))
set_option maxRecDepth 524288 in
private def p33707 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x282674c609014a15c416e88890fc7203c3f14c1799d20d9c1ae8c1699d330a41b08ce8a4db014c1ee526b96562bd41ad8b46a4d304f424a5267a4b6497a932c04302f2498e00d80a0a4c3387c24d8e1ca4bf018c14f525d8ab61574247525b8ba6173c3a9432384ba0c8a92cc3c9027a124a8e4c76d2391495e1e48492a4ab16bc07252538b76016c2f2807f24a322443ccc86f0f31493e13085cb0535466607683a30ca21d948ec86770fd746643f5524d81da0c1a925c61d01760bba18cc3ad063149262cb85e4a48f198c330858ea483135427f43d187760f427ecc25b014a0b7a22fc40908be0fca3efc2f70fbd3f367e692411f7610bc7ec52419f9a49042168fbea48b165c1ea524384be0d54150524188663f367e68fcb08723eda91fcfed03423cd291ec7410e6e1b9a91dc7590e2548e60c684e8a2e30efc30591712465447621a8431223948de01c9230a46b084c10e81aea467096c05482dea46316741eb47df887a167430483bb04b6029401c82df0fbe0f5a413c86f104d48be109821d03691ed643787b4a45b0db4356522b877610ec0ee9177238648a641487b7901e1eda913c05301c945662ea9158a44b169c2e591e6a44719441d280ed060948863ac86ef0c5614bc38a86751182230c45043b58eb60e7c12283b4a43f19443168674a43b1d942b0521b8b3e182412d80a523460b748c887caa4331a4c25a813102ae0c8c90bc7f50f5d48568f3876b0ea5484e1e2855f0aba0fca908d09905624092907c1a1096a055a906c0a905b91fd645d87f4a41706847f75209a412168c2cf9124a41341242cd904a836f40941539064836706cc10a81b6a40f05c42685205828e125a901c7951041480627784f5169947fe2d580e4a2830e7c8a051fd80660f4a8fdc5ab23f3012c07251f7816210928fac55d0c8e00a40e2822ea3e720448f8c8cb0fd507862b081e123df21cc3ddc8c30f7547b612791eb831a06d28f4c7650c9e115c33b91991091479e37c86f70b1d09e630a866681cb097c13c40e181c2004407251e584c20a728f1c0b1084d45661309158876f0e9c3b983b6a3c30e9c1db51df841604628eec1bd0a15476e3288676a3b3194413e8306a3af02c421451d58dfe122428f51d38b4e184432051d1848a45048e7c561103221e643d8878a39b01240398028a397062c12781b4a39319643a951c78bde1b828e2c0ff04a204a28d5c571235618da8e1c4bd026205628e0c36706c2337a138c59904e146fe2e1805d07d146f612681b4a37701f48dcc7cd0f2b22f43ca51b784ae1f2c13846e988da131a372c6e90e721b928dac76d0e5146ce12b8270a363225c3e751af8e1a10fc31b51ad8e4e190a8d5c895117621fa8d1c257006e468a8d4c2470361469e06d81eb03ea08ba8d2c3d30c6e46564118897916a225a091c1f90246036a3efd1950fbd1e163c288af0d5d468e17c8272a33b1b340cb8354a32b22ec40f517f835606a411751778b4200f425e83d6a2eb168c139516f8d9a065c274516d8fa21ece44e87b29ef7085c10a83190e920d5a7b8c6130b1e009417748338cbe0c62415c6fb0a3d1f6e05780da8f130f1c30e80bb084d1dfe2ca87950f321dfc3c488ad11221ab42b585e48ef7069436d8a6c800b0014001919c80e704e409b822e800f043c0778073000e00c43bd802f1065138e27186ce8ef700bc8b687db005616c41e183dd01ca05d41fa8ff10b76461c415877b11163fb436e85e50b2a3ff23edc02b0b620f0c1ee80e502ea1f6a416c7f5117622aa003c033006200b4003916f1ede0fd47bd8f710b2a4652003d17722ea00b401783f51f2a461c416877f10aa3d8401585b107860f7424c84c3000e000c7d08f990d2245fa419c8331fc146562dd9187232a20aa8d0c3ad062d467e2af866508c146763498322a337062c0d64833805607f407247db88023fe23c6c78d0fb51f663ec886f106545b6019802f22d94666465889e906f22ec41b51978ef620aa8cac77b111645e28c9c82b1176222a422c8a51089464645d87dea31f20cc2f287891121463621990aca31706341175189911622ac8c048578f0a215a8c3c007000246162dd83e6a3071794446c77f111946062f2856b0d5145fe26a847e8fef1e143fb517d8efe20b28bdc6d71f4145e636b85e4a2ef00cc0168f92a2eb00cc0168f9d08023e4a8b9c033006240928b8c415107a1f828b7c033006200b47b784011eed0c4e1d68312907b1e2441e516d866e3fba8b4d1691ede16a47bb47d791761f5a8b5c5bd0bc945a62d585b11f79459e08e916590ee1ea645287a88c8f06440ca80288c87191c2ba8642a2c7064c0c78028a2c306240c38028a2bf1bec0e4851ea2bb03b408d515b8c620334223515980da0a7a107c20f04161bc41bd871522af201446588be8f230e7c1da478f8ca21d9407682430ac221c443b87910f1e21943d488a30a16046421b8674a2ab032408951539f0e0be484051519ed640bc17b901ea29f098418582e8a29b0be47d0514b89f613e42778b6ca2932d5427a8d50a1f3091c0c581b4a1d3452487c843d21d1452621b843121dd451e2ca86d90d5109be12b826ea28b1cfc39e914380ca01a41174f5f809a0f72788c49d0956405a77dd1431df600b40188f5e9df7450c78880371df5450e017803500763bf28a0c2450765) (ReplayFast.packedGroup 6 0x4682945c657060d431e94590c6a5c33cdc2588f42a5bf046c96ed2670ced1ef63d487bca5b71bbc28452d9844a06d296bc715115e21ca96ad2c722ca046a969c2af20594b4641387c6a59f092c8f05167848603348b38560a59b017c030822ea5971e1c3e352b98b4e180a94fc24f23c14a068b392c6a4e7046433a92678f5a22a2926c019014149162d092a8a46f169c93e523187d613aa915c0ef0235489681285a12061487e7818f4105ee3c9a90dcf9d219e0bdc83f5219914619d2907c65f062920361bd880d10f948364028378a3fb3d042ce8f36a3a31c4c2cd8714a36f16848db4311875a0c428d3c049234d47261e3927299d3096c67451a5877646928c0c59523011e3e294878e862f098418b51c784c24ae214ec2610539470e1309266a35f097490c41e1847207828c4c59523114616130929ea2eb00bc90751718eb2487a7b8c2631ee145562cd91aea23b0e7c8e84f7b846a455260bc55b2501263e21b911c930710f491b49238066491237cc6f92391234e054917091a3248c4c743dd878e0f72467c3a5249923364c18c169197098491248c3877648c2460c2f9243522f61dd91fc917700f491548b78c16483245ac2191ef522961de918490f700ec8ba427184ae09c2091c041024521be01e91c290d71afc8e3426d84ae09b2182c3a506090b7e12d82de85c3096c17042dd84b60b7220cc3bf08312076120915c87c70ef41f143e9877a0fa21a4c3a306910a2612c8288850f09641434307874a0c1a181c3a5060510561df841486970e8c1a5437787420dda184c3a5061109ce12b8272864b097419243b3873e0eca1d8c39f07610f4e1dd83d2879f0eec1e743d787760f5a23fc3c108fd0f961de83e487cf0ef41f3447d878211f23e1c81d0f85206e40e881a901b20744064801903a20023f9c81d0fe51eb640e87ac842321ec10847bf90f61efa423c87b108d213e43d884e901f21ec43547ab90f61eaa006c80f00191f5640787d48f47203c3d1479b901e1e6a3fdc80f0ff51e1e43787868f4321bc3d0485990de2162451c8a511452136452884c8fdf22943f747e9914a1fa242ec8b710b922be46188c090cf230c43348439186210a403c8c3100d1f9e46187e6910b232c442478b91961e2a432c8cb10c921264658848900b232c402489d913a22ba431c89d10c5200e44e8802907722d441d479f916a1e7a430c8bd10c121fe45d887e8ef322ec3bc48539176214a39ac8cf0e69232646987349113233439a488791a21cd2442c8c90e6915c644285709107220c2b84881910215c243fc87f0ae11f2644485708f8f221c2b842118f8e08423e2c7c504211f0e3e482108f171f0c108400d8f1600323c3c78700191e0e3c1800c8f031e04006477d8efa00323bcc77900194b2602884c525850dd61d0837486f30e841bc437b87420dea20bc3bf082d12061e084809e2312cc788529d87864a7294cc55b25314a2615e9288a50f0afc943482b8ab620aa937c2bd24dd497e130925e9ebf0f0c7af526d878649b291cc55d247149c61319270a4d30f2493452c784864872962c769228148ce3059232a3ef0f1c8fb52058d3e48128ebc3c723ad45de1dd9176a347167c8d151e3878e478a8dfc3bd237d47562ad91d490670eb4419515f8a96457a18ac3ad06290c6e1d6831a88c3157c23042e984c60ba2176c26305d90bae13182ea8a37156c28d52c387860f72215c3c7085510961e3842488470f1c211435387560d4a1abc3ab06ad0d661d58358891f0f24247438587520e1214fc261053d0a6e130829a8543098415042ef84c60bba8a7c0b3229d125e1e4849689230f24248429984c20a62276c55d09d913ae2ae84ea89d31574274435187560d421aac3ab06a90cbe132832e85e3098c17843f3878a0fca213c3c7084d10a61e38428892b0f2424a44e58aba1392273c55d09cd148e2ad85228a3f156c28f451d8ab61472290c55b0a414a561e29294a58316bc8fc525d87924972925c263249545be2ae916ea33b0eac8ce52bf80ca479295ec8ab0d594aee169901e862f0a6414f85cf062d4ae68ac829f0b96102295bc511045d0a762b985ab252e0a7295ac03d07a94ace0ac92b1a4520f5215cc81505721f7645b87dc8ffb22dc3fe52af905a0c8a956d2a50d594aae32f8688a5531ab4953c3d5254b209c45852a3826249aa950c7b511614a7e032929323c94a762d683dca53718e431d858ea5330744415529780c601b420443118ea60c44117529580da17541f95293820e040c014529180c601a40da43d587760f52947c0170af20392946c3ab0d86062c1aa528b893e12d4258900c89270f242495275831a49d2944c25f008a497c2b980e4a50f097c2e591ff001e0a7a942c237250706ec0f1528183a203ec117527f847221f40f187c1903a1f02607c09b049a06b2590c65b0cb2163a571c3ab03160d424c1c98316422b9c1af8ae296430dac1b28c0e93070db41b183691641248e93f892306d6260a93fc36d06d224d293ec5cb0c0549ee031804301413f3e217843d1f9d489e2d89226a4f31ce43a08728a4d70eec01e815724520f52249c69f0925305e60b926aa4ef0f241e184cca4eb157436483ef09d5431e8598ffd094e431a249c147092549ce204845907e5263e4c78a1106ce251a938c3c70c3a163a937c04500c6)) (q (ReplayFast.packedGroup 6 0x504c1ca83a7131e0e4c1c3809b249603fc18c806305a2305c201941f284614945f2880b10f2158411c823f15ba4efc682c4f315ad2f96201941f17ca44cc98a93bf1a094c561038239159e4db456f4d0596de34145b584f316e92dbe5bc84f316dd34162b08877114618ac98a932c97cb100ca0f93bf09fa13d46828d8117ca4fec6c154258c5e18ac656542384c6146c29083c9091602dc014804309a1507e2aa942309fa507a5f5c53b0a7a14a45f554238c86505c89990cb1f9a5086587862b16153f367e6862f16ed44cea0b8ad3166250845804c17a496190c031925f0afa305c2aa8403283e13f4a0b913328322b4c598942196ae08e43788fcd2659507e321941917ae357c29f8d04a7ab120c2724c17a4960bbc01080b7182e4f542915417a82e14ec29f8ad2a82f2d5c29e8adea267190c5808b0f22662c2a4c7c393131d3f36318862d16a534166478d5b1a0a2d546af862d0de208fc996498f84a203fca09898f08ca1e224c7d1c50806506c3ba8773072a3f341ca941b0ab247143ba84070136263a898d34503160ccc0d84fcd8ab2190ca0c8c8f1ab6352c5eb8d5f0c5a14e4865498f8c86263c27e9416931f3f344c790e9283a1b74898541d8a7614f429a8be0a83709448f05419a7063f32a0bc4f9169944ce7e6862b131e44ca685c6f10dde342aa0ac62d0c56323aa09d1a10e764782a08c00f0032038aa07c16b035d50363b2862d0dde14ac38a530d848a2044986540b85e6381a99cc2d32671502616986f503864c34a03c37b100e204a9dbd3b707a5501630982eca807091498647e585a60bf43f287e923e2205c182872d0f2150068f8881107654ffe0648f6aa7fb06ec37a852d06f64f1e9e381e4a7f71514315875904724dd490cd21926594fe611a8759019647d28efc2350f561efc8ef53f581964fd29fbc0ef27eb08d49f9d37527e3459408c53a18eca090c9d04107820e0a5418c53ef82c205bc01453ed890613a29e8c66527a14fae30d82eea7d308e49ba53e78dde1c529f2d3c703c54f8e29f853b17ad4f860c78350a7bf213443b53dd832e13aa665c0ef01da332a107c2d3041d4cb63ad932ca7b74a4c18c53d987920f1c28e53d7844a46829eac48303314f4e27a8d7ca7a3042c18c52738eb208d431680c924e54f3e3e18850a79b01c408d53cba5ce046a686c6f10dde34329e4d1e127831ce439d93c0a78f1efc40548c783761bc446381e4a5af18b43ad92c725ae486643b873124311f6e02487daa78b063491853c3911a22029e0c28b063208941ab53bf890645ba9dec1bf06f14b8e08592e2a7771e8c41453b98f0e1f829dbc5e5276b223441053b3a59a02829d8c245239d4ebe2ba82eca6f34de422a53ad90ce21ca9d5d31325894ea63c881e5274f1efc40c53a581de04629d1d35507a94e8632780ef24e547d6315937c8fef21e42b0417f81b247d20bec17f02fa0c8c3fb8782838b07140e38028a73f0634275539d90ce212a9cdc3df08ad4e1e32880ed10e221dc8f887a91146488c9c38118a73318dc44dc7a311354e5e3ae9364a72b3e6c7c9842d1f2d4e4e4248454a72310c4858538f8d8a1d4a9c6c40d2717195c22a46998d321d4a9c4c65706094e1e17b8674a70b179444687cca7074e0c21d843521554e0e856843121794e0612381b4a6ff120c28f874109d14df6076865124e54dee3ae8790a6f34b9c08c4655846a19549ba537781da04629bac53f26e71d6c2b0537190ee228c3d4887123e203b432891db119e0abc08d536f83764db6378837aa6d7184c175518b8aba462a9b4c75d26cf1e4438a88af10254d9612080cd267d4d8e0b3815d00514d86169837aa6bf05ac0d9535d890648e29adc00d106a0fa296bc76525ae4b1a9a9c0c926a54cee3b3933aa6b30c4c18c866105dd4d5e105933ea6ab1f54414535381da0b4c08c922326a347c43d2534f8dea1034285534da2c60d5a9a5c48b10554d2607c8456a61314fc44a51d18e0a148a44ac23901924b1c984887704161ea408c46b98a46148424185588cab1bc40dd83a10a7e1d6c11c887110e620143dd88af06f60de40f181e50e2a1c4c8e880a50c121a4c09880cb0c6a22548c887f510fe0b7419186b90caa22129a3c24d02514d160c58354a68703b499f53418092037299fc7912626046299ec65126774c6497a8674918f1c543e088c6a673070c37a837a82270a9c089533783ca1ef408c533583160d5a999c06323c94cc617a905aa65f1d6c29d8631265b4b5c2b051dfa3be0792995c5cb23c94ca69898790a64f072429053258416193c22a5323837a14cc377850aa6430be48d191b10c6d4c2611c9308a63f091c0b58204a5df1bc48b8865105a6227c8f8880525de0c12107c6f10e2a083c45f91f106094c760e987050a4119e63a484ea8ce719e43968672a63708e42b05319846e4c5e3b38790a62b1cc433a53138f562062988c55d0906457a987c0ff23414c363b48790a61719242305309a58e47bc0f2530781fe4b928e7c769239e1e42982c18b03614c0e4518676a60306ec0f251418ed2450297fc04125fb02c407152fb83ca4be68f78560a5ef1cac3c852f5903622a23dcc7bb0f714bce2589098a5e30d9c1d852ef84160dea976c645255545061b39140a5d71584974c879114d4b9e42487a4a5cb197c8d052e38cca) (ReplayFast.packedGroup 6 0x37446ea8ddd1bda166402d825705e6029409a878704dd2af61de9257157a02946db8de91b192af61de92571b1e39346db84d50942030c55e4de9877a0bcc052826d1b6e1f2c6cf919709aa0f8a6e4cecd1c92379470a8e851d8a166417981310d2a128413784811b6321643e94dad87520eac19782270e9a36b46d883bf014e37a46e48db71d9a392470a8e850b32096c30582f304de13ac3e5925710fe1a547624dc9877e0ea41d5832f044e1d346c68d8f1b4a365412b860b05e61664275826f24ae1f2c6e48d9e9bd30efc1d483ab065e089c3a68df51ba237546ee859904ae182c17984eb04de495c3e58ded1b931a5443f4db780b60ea41d5832f1b6e3804705825b02621de40d0879300fd36de02d83a907560cbc12b8db7232e1de41f481330262370e26992571d1536de3c987cb00fa0334a244db19bd23b047258d9d1c323a241de825b05e6029402d81310f0e51226d6cdc91b5636fc6db8dc31b1236b46d883bd04ba04c402d80a904e21e1e3c387d2a96f0eac1d694b58baa01b415054b3a9661b7436d8ef4a9673aa436b8eaca96317ec37054af87560eb4a56c423084a52ae2be80190541475e30891d6a953006406e53a7a74e078aa53c1a500fd52962d492c8a94711643c454a1a74609caa4fc50d23ad5276054860b082d525e3e987b5292d526e393949984060e6aa4bc1a302ad525636b84b50d59524e25e83d4995f32bc1b28b12a90b067ca42549189ee11faa47c3a9075652360a3869f065d522e308863ca91316a47af4ce79a6a0d9467354878fe62322a42c3a9075a0e9c5978b1305a62bfaa41c3a9075a51c2a40cc8106ba31baa3fc3a9075a4daaa3ec693026251f419187f90fea1ed4455815706d61ab2a3ec35f06ba51e2a3dd2a102ad48b6349813128f60c8c3fc87f50f6a22ac9168156a8f70d841b1947982ae4a843565477814a0352a3ac79f0f9d51ce30e82f0a8e302bc174546f82ae45b4138546d8b7651ae02d83e8a8d316ec92454678d2a519609a847ea8c71cfc3a686e2a8c322743e8545f8d261ab2a2ec73f0e9a1b82a2dc171036151661d583ad28af018c14c54558ca219d2a29c3a10de2221299fc241267d514601f83cf289f4d54137544d84c6098418a469d8eea4a7a34cc69d0d31512e3788714a89300ec1365447819608d40f253cd8bb24f3420454458c2618f2a21c0f9271551060c681aea87f1ce43a48688a8771c3c3fb88c4a86b21e44078561040e142aa18c0310562168ca17c07f285746e48d9542983a61c1428f54278ed61b8aa0ac0fb01fa00a2989d3130765504e0dd86f106f150363ad852b0ac14e9612193a4a5231aec0c2834897db09441db4b8185a64dba0dcc25101fe06e4a09498f8a8a231a369c38705dd06e612883b717da11a407f898f015e50d4a1582d104c60e548f087390e7a0e4c1c382ef0afa161ca1d81b91702503494886d2a81b50a457b862d15e52e060dc898f04c602bca15825101fe50d48f08739070e0bbc2be858728760edc234857524fa47e41c9873d17da0b441ca943917021b4c03491bc970350a4a06862d17022b6aa06cb7916ee177479f9375856240b25c0c23926ea18b44389427166d06e64c78263015e50ac12880ff286a478439c838705de15f42c3943b076e11a42ba927d23f2184c0dc8ae5a87a50e20dcc1b9047209441c391e10eaa0edc5f6942b131e02fc1ca8b8115ee2b9429f88c69703263c13180af2856094407f943523c21ce41c382ef0afa161ca1d83930e7a50bc36948898b4a0f52369c3a7239a466c14f41b9931e098c057942b04a203fca1a91e10e720e1c177857d0b0e50ec1db84690aea49f48fc861324960e4c39b875517da0b441ca9415214a50f45c98b8116f62e3c56383a10de206e4450940d28622e1c369864f111150ee0208063286e497aa18c251072650ac2348b8f23c21d54a06866f0c9e2e1aa06c38724960e4c12880ff131e02bca1a830d2856118407191590092466a0dcc6f1100e22bc1bd8715281a06e42928521171950565c88d0fa87a42925f6cbed131e02bc687838705de184c85253c78a56355a687c46909fa50c4a0a8ca90c62356a5f6c4fd286208fc12880ff131e02bca1a942b05a202fc8f087730eea0e4c1c382ef0aea184c8fc927d287650f4a0a8bed1a1e14fc9b781bb278d50f681782b3219d50ee3ad8c07183e2e4462a853f0c5a231aa1ccf3521460ad48115431a8720e4ca18543984a21d548f0543184a203fc4c780af286a0c341688263017e0e541d39431076e041c8f087390e7a0e1c1778587239a50dc0269439233a360e27e84f51b0550e611f831d069a08bc0dc94390ac213f427d852509a235e2a1cc87110e620143dd83751a0e2eec29e81e4a86f458c014832906a950d61c39358a867191c2755431a856263c05780ff070e4d64177857d053e50be00780e2a39b02bc13191cca85b02bc071542b84a2263c1c98387279202bc177858501c6004c024804b065e0ce29fec04b059d471611c93fc931f471404e898ea8532bf45648b0f101b06ec11c93750de22032a13c80526dd508e7ce82f92059507e7c882f920454db69b691070db644fa9b6c6d70dba442298ac19709d94536377932ca26740c48a690d2982f13f48a44be5828a0504117498fa38a03fca0d873b0eea1dcc39b875504a2))) (q (q (ReplayFast.packedGroup 6 0x10bc01f82731b631f4c41383d29b5b0ea41d682f505d638fa0ecc1d9056a389a0ecd4b703b1369628680b1092a10a400d857d0541365e01987d3104e22f421e842f1b2d1aee01886ba9b2f16ec02d87cb0fa61f348cb8799111a229403f807d0bc608ec077866b26f12cd601887cb04e12b161d483ad0c3a02ec17841d987520eb475e8ed31c4e3bdc01f81d91caa1aec45e843d085e373476f80b128e51aee35d882883b316ec02d82f504de1f2c3e987cd232e1e6444683e900fe13dc2f240479c5652dc1d483ab075a011c2b985910aea15dc2d885a90b5a0a6c15082a300ae006400d806305e20cbc59a83d903b23b4c77a8e971c4e3bdc72a83bd0b760974018860905ea09bc3e5919710fe0fa434a84d324ae3baa0ecc3a907560cbc1d682f103b23a147058e911c863a4c1de85bb04ae00c430482f504de1f2c8cb887f07d21a446e141d987520eac19782270e9a097434984eb24ae365c56281d9093e3b12562c6d707520eb417885bb158a17947008d8b1115365e3498ecd1c423b9401884d5093e04d48d98db108fd362e2dd83bd232e21fc452860b0c12112c2138eda966b36a46d38d9b1b4a36346c78d950c120ef42dd86d704ae1a4c9e185e4958b16ec2f288930faa1f120eccecd1c2a3a1476980310d261b5c356946104e1011e02381d890d7159c60b8b4e83b3100c6c840c38ace13f45a74047808e0764061486396aa0de61bc8cee83b301c420081d90e7e1d3437085668d771f54138456789a613cc8a4437986ba0d9468d40c380e2011c71594b7044e08641d5874d075a13ac061924f036a2d3c30084fd1aa10c262bf832e83b3089c10c81af00a2159c96140c3808e1d3471594b7044e13ac39f874d0dce52cc6a840479c5652dc11383a90e7e0eac3a683ad074e011c201840109d6159c06182990536015c00c801b0afa15fc2da86e705e20cbc4668e451cfe3a747548d9706f23a94184869503b10de62618de11d5a0b6e09885f1254245d20ecc3bd09320fa441a883110ae07646f084c328ca3a920ecc25b07520eb401781310342003459a82db1631030e71580470806030c200856709320a8c0ec86bb06f2362c6d28da90b76165436b85e51116223c429889d0be23654a478d9f09aa04cc348847e8be316542f84379808e10040ec82a30932016c1bc8df51bf616ec2ca86d70bca222c8cb83e909aa37b4a4784bf1bba37c4349886a86f3016c1518499005e068403f87970f66218c1bc8ef5034252cc9208ee522ea523c0988e9086f30a8c017805b034201fc3cb87b3018a0de4a478e970262055a530c3e908fe297e42b883090bf16649c282708d770a8c71594b71b7e1aec6cd48018a522dc235dce2b296e37940d0802f1d9a1d3411384eb09321cfc1d583a70dc23b4c2ca86d716da2cac5a386bb030a297c236948f09b63a1442f880128fa4a4252fcde503423b4c36b83a916720eb458e8595005e126476284cb02661a4452f86a9231222c445688530f32223404185e909021e3e0e186f50f1d297e1d483a70e1252620ecc04708060762435c5950bca223c44e853b0d511f1601882708acf089c10c8171035d0e762d191b286f3016c03f8793232e16ec06283e909aa3baa1a5c01901bd030e71580c30806011c26182210e8e4b2428f873f07561d341d683a708021b841a58299053600642be842902e2233475384351d410d2e023840103b3130c964873f0e9a1b8411087470a3e52dc11384eb03b2366c6d28da91b42367c36b84d50a5235f20ecc2a303b10c2674e84d51d490766a5b8e631ce639ac73d805b0b7613542ca86d7231e0fa2097cac509ea29b2061ce2b008e10040618dd8825b46e413740c58b2a1b5c92940c38806364410c8227035e00d47158499018a068406182a30ade016c03f87930f2e46448cb87b30ace21ac097812d02b602fc1ce81d90196034452f8a610612229471083311d210c2607c86571b561f143f887ff10162134184834b27161cbc1bc923294c308ac10c83ab025229826d5c0f90421297e1158219075a04a452f486b806a055a2b3c0350acd15bea5b8e628acf04c403f87970f66055a061d4b707520eac1d682990536015c00c801b0afa15fc178832f034200d424c80c31d9a3924742825b014a04c40ab87af0f6a1de445885670ade525476940c3834200d424c83bd10d6097409881570f5e1ec43bc8795018601ea435c3bd0b6a00d47488e4304b602944358e8b09aa04cc9ad486b817e1cfc10c8221097e0814746886b1d2e077436b8adc8f0f29841af8a62818b52dc1d583ad0f0e0a6c15082a300ae03140d0803500fe1e543e68270818b00d476681a1018a01fc2b1942a8f0f16d43c38ecd018a0ac475440c58342016c1de8035093201fc3c9919707d21354772948f018a3a423c3c57f006a126415a87871b561f4c1384dab80b600d43cc8abd834201fa3c3c2b507520eac0d087871d0a0cbc095946e8f0f04c4a3745f18d265252062c2570262031413891b30b463bd2062c7cb0fa61de43da80c502b1011ea5b8227075208641d5874d075a49b4961800f0022004c0158051008e013414c82a1054615f42bf85b50be20bc46d684270852112c232850109d606bc92b87871b5637146df8d89034213542508b608f0f1d3411384eb24ae0ea41d5832f1b920ef455e8df51b16) (ReplayFast.packedGroup 6 0x1b9a742c1310d26055c90b83249cff0f3c731d3b50bc539562cb8e4d8dba0ab42f2412f89fa04ba6e2c595292921663da88591b890a1e02e82869b37029c21a8d9a9c970bcc7984e4980120fa2722c6fb0a35390e30986449c57184c3204e278e4e1912711c611084d386e27e8b4c9c331aa431585de9c2b1b5c2ef4e118c3a10a2705c54f0ab238060e485228f8b0ad43e24dfb8b76016c1f34df78c120bdc7ec4df18b7617926f6c7b702ad37a621e83d29bcb1b3498a4dd5806e00c47834dcd8042038a6d4c50d24d136363e98827111300fc4444cb58b4a36a2140cdb31c0e397c1408cb509a233761d483a7293532d624c8e772906169401f93a31b1a09ca140ce5f1c0e36241408db285b34dec3c58810850337541404283846e4ea2140cdcd1cb2376473d81310b4a00fc1dd804704b20ea41d68693274621ec8d98cdd05020a0c13e8cb505ae0b649654cdd87520eac1d68cdd19620b4c6354de18b4a00fc1394ddd8b4a00fca504dd5896637626e8c6110c893736a418e3e9173206c45c4899913a22626e4d20300fd36266c483311c0d3716a4881569b871a0c3214d899b1216942d18ebc9b7f182431a4da9807e36a48d94db78042004c06f4db18026008406e4da99b52011a6d6c3d7232a18d26c4c3331bb2011c72d82a51cbe00fc8d987d3104e524c2598d89008e00fc1529497236501e602c819f00f136a61528e5a96230d7c1b58b109b4f12c424e8eea9b4b1b643564da1a74609c26cfc2f904dd367630491549b37140c20b4d95a36218d26c6c2f51c7d1f863f087a128ed07666d891b2808f38ac1d583ad008e076492782bf0582396c72f8d95007e00cc6c64d9587560eb492782bf1c0e16941d583ad0b960a8402b924f05460b048d987d30f32529c6c84d8f83fa038a6c4c1331b11362e0d2840e9b13523c77548a5a4060f52351c03307aa480c03e4309807e1a8a0ecc0471c56076418494b70811182e1b2836b18cd13c62be864488df0ea41d583ad05d652ac1744309857a51620ecc04703b20c242cc85971c210c2675c85a51c4107660ec8e7285e315f431e41d99c56011c70381d909e236741dd803f05e246cc3e987cd104e22341848923093212f425b94b707560eb423785b50b760a8474e8de51d92003c02b801b2862066c100817888df52cc924430983b2381c01f82f123661f3444683ab075a370c1848063054215cc2be8d8b0bc50c26a5b8d9b0dae11ba178c03f0776095c1d483ab075a0a8c15a8299053651641848dc3001e00642b9857d1b2a0bc43498d8f1b121f2c8cb887f0c1622926c4c3a9075a0bc46c7827305e619146c4839901c536760238e5e9b2f16ec8bc4d8b8cd219022f0c88d0bc12cd6334864289e338ac0238e07166a13c444987d5236600fc75e4b3585460ad4a2c8da889e313c40238ebc89e338aca5b8ed30b76178c715804703b2381c2dd803f23661f4c41383d50f321f2c8cb84f10cd20eac1d68da900c60a84562c5730afa1902278c05b081e13c41f446bb86b633d2313c61123c5189644e86ac8adf12f4951446f807e189c8d9440f80b601fa0ecce5f03b218942b78e7308de388c01f840f1b4e51641518eab23661b64313c7cd111a51a2207c03f0b761a4c12e83bb00b60ad459a86bb232e21fc1ea83d307ce12dc252844b081e3bbc7738edb0a1a52ba237ce731c0e1a4c1d483ab075a11bc15182b505320a6ca2c8d9d003215f430482f11b1d18960ec86251c423a4401f948f06123b941518ac48c4b0eeca5b86251c2a3a147678257007e523c1848ec505461a4425291b30f961f4c3e88827113a248c46186af1b86189c43f46259cb2523c18482a30c4a388c773803f158b1294351d3a32365189618482a3291e16ec1dd83a907560eb42378e1b0d22129431282a10afa15fc197802102760bc46e88e01007a096c30492d107a918961dd83a907560eb402b80190036018c1978d8d0b0a248c178881f1c02096c6c5430987520eac1d682990536006c184446f807e095c2dd83bb236646dc3e987cd104e22341ea83d328d2178c351862510fd0766a5b83a907560eb40ec8ef51cb211bc00d8063065e15fc14d8ebd1da636a47138ef7054600cc6cb91b288df396472f83a907560eb4150857f065e04ec14c82a3291e52dc6cf846f1c2a3b145628de49b3f388c7738df7158b00fc13884a7274511be1d483ab075a0a842bf832f004216d42be82990546381c1dd8257007e09c43e587d30f9a365c8cb8827111a36b46db83d507a6178c7338625084e369443f844b08de0f8a0ecc1d91ce51a5605280d283b307647038e5f296e00fc34a8da71d9e51641518eab04e21f3444686dd28d11a566df8e67158a1a543048e3e8d2b36fc7338d9d0d161a5401f83ab075a369415182990536516445280190afa367c8cb8429103e14341e984391b413696562803f07560eb46e28d8f1b3e0bd413787d3104e0f4c1ea8439087a12646d08da51b11371601f83ab075a018c150857d1b5a09bc3e988271cd60f4c21c843d1cde527c6d94d9d9b7e00fc1dd8dc304ba22043e4917d0faa22941518270914b52dc1d583ad05320a6ca2c8057003215f46cd8d9d084e112c4524dbf881636fc6db4dc3a96e0eac1d685b50b760a840318d9a9b7f1d1c1d4875107560eb46d6857d0c3e0a8400c82e89b6f)) (q (ReplayFast.packedGroup 6 0x46ac3cf881f28ee150c4c14e258c12096c2c98e250776322c9198ee3094a1a4496889829c4b182417b825b0b263ad420a8eb7078210fc3868691235537e673a86d71cf9322e1dd84b71b3a46544c145db8c12096c2c983bb07a6207c411887f112e176c31a47a1817e1cf43a78689045a086c2af8403254111e6016925288ef37e41f083371c490f861fc8e750f420f8423c84771fb23ba223cc55d0abe16f42dd8e3488ef11e42cc82570ab6157c23b8605084511e62158e530f964a4223bc3c110fe1a4477c43e19bb6390430480a507f210ac3d08e53006e39d42cc82570ab6157c7ec8425084639b400c857d0aea484c73285bb07c210fc21e8e71259239821f0c3c10aba156c2af8c8b190a322423c83e108ee4b2a74ec6911d7d3a0e2628ef49c830fe42158e409ca70be41798e528f433a5c1fc4637980213d457043f987f2376c7418e9d006e39d42cc82571cd239e417c91a3086e181c0538deb0c6e126426287a09d3b3b2c2ad8e9c9d9739d424c9189006e398473e8deb1cda166436b869125513b0e2d8926c9d574ed41ea4e8f8ab6153c2aa849903ae0f5c9dd80d48aa7156c41488230f46154a741cddb066e38223e7d24110411e861df87cb0fa6209c8bc8eb51d7e1054348887e8c6f156c3e987cf0f42154e44b80d50c6e075c38485529c7716641374e359da24a5471d4dff8c260bba6f5c4c11d4d379e2de85bb1bfe4a5470b447b84ba21fc3498dfc88271de423d887e87f302fc10d822307f237cc6f582050825374e2ae855f0b7a16ec6e992951bcd104e21a8dfd1cea1cf43a586e10dae3a6c74743f987f2104c71a8e83086a455439e874b0ab61b847558ec30a06126c6b84ec39dda12b46a54eab8aba3a3c8a4816b1d3714b45eb4e8f8ab6355a741c3f9082638d421a91551cea1b5c77685030aba156c2798d4e9c6b39d47708e830dae38d2741c73d0e961b8271ad1551dae15742ad83f51d8613546be85291aa133e63868d4c96e315742af85bd0b7638d494a8ec28dd34f3c22a44158aba157c2de85bb1c664a54758441387f239d439e874b0dc21ba47598ebf095a1b5c20a8b711c66104c71982290aba1d2c2ad8d711496131c9028e8306b233e419e8e9a882716f412c86d7095a16541df85031d6a3a9c6cd84130d1638f25b8cebf0dae12b42ca83bf0aba156c2af92951d6216ec5b885031d6a0f249028ea71b363a0c209868b04ba38f643f92bc96e308a42ae874b0ab635c46be8a4b098e13d49028d9b16e215fc04f835524bd105673a8ebf095a1d2c39e86e10aba157c6cc802d082a38cc71cd2950811105675f86d70b2a16f415780590bca22444478799113a01fc8db8415098d1ba63a5873d0dc20fe473a8e390dae2f6c3744e399cea38e42de85bb14c138e673a874b0e7a1b8437486dd1d5d2f6e01c85970ab615ac2de85bb14c22f6c25b84c71dbe35c4412852b1dd52f6e01c8ea709324ab476f4a618aba157c71e92951da91ba621d80390b2e0eec2ae855b0dd23b842558edf103e20dc5308e39079248147538e9904ba21fc6ab84138aba157c2098d670a5a13d45ed816b1dcd38e62ad84c71dda140c6b84d9b8aba156c7554a618aba156c2b6868b1b363aac77646e98072165c2ad84b71dbe209444e86e9098e35c429586b08dd312dc2cb84158aba156c09e84970d161ab21fcce750aba156c76c8ef30b2a105424c8a6107f23adc3748ee30792481474786930dae4aa2374ced9082a39d47798a6107f21ba26d1c66908d50fe673a8ef30b2a1cf43a591551dc61b8436b92330aba157c77884d51d964a541fc8e391b46016415785e511221e6427a807e9de315742ad855f1afa359c2068d5094c312649198001000600e40168eb71b4645541fc8ee31d961a4426a8a60882b105401c802d1d6e100c6d144159de63a9c77186911cea165476c80a71de24a8c98a8eb7094a10c42ae855b0abe35146a38d3b07ae11e42098415103d4c56028929c9de33a9c7718ef1086e3bcc73a873d0e961b8424f93038dae352a951c25704ba387c19a8e8ea46715742af85bd0b7638e494a8eca882b20dc1df84150ef221fc02b83e124654a86094846aa523166401b827284e30acc1385241911a177a919c5b524263b2a90bd4772776230a23ec55b0abe47da1f1d19710a611fc23e856b081a0f8a8dbc4fd0aba13d46b643e780ba170c1f351b189fa359a3c1c8570f05463e21783ce8f0b1e1441244f18ae613c28c4c5ad259145e621883d6a2ab130c7534d9d85ee36727ecc55d0ab6157c212842300423cc62c284969bdb37b44144ef7898a1542215c55b0abe02ec30e842a9db7156c773840d1db53b9e2af8ee69deb156c2af8425084600442ba92c29ddf1cb42b04eeb913a1aa2773c4f316bd3b962ae855b1d413b7e21d83d69db713cc5b84ed382ae4a843574ecf81f24e22766c55d0ab6353c2958d529d733ae42b04153a452054a430c86110413b260ff80e09d8b1d9c32782411d833ab41d94ebd8eca4b1c75cd2e90ced1e063cf87809d5b4c0c40b4eab827a125a753c55d0ab63a9609e84909d430f249024e9d8e4e08042a94daf9b824a546d74e978ab6157c749c61108453a462a280cb046a1d649ab93a8800b168445588b10fea209c00283d49d1b1d7437793669b5b181c2ce8dac9d174e0c9ca4e898ee2) (q (ReplayFast.packedGroup 6 0x4f763168d1ca79f121c01453c3a72a2dd427d8d74a7772d1c27d8d28a76f074c1c253a980da4792901d20301054e8e316862f18714b4608192d0a72b13f427c8b62a5e3087c9788312a71b0ff4275538b88ca199a9c4c00f29514e162798b06a70710bc4355379961a13d4651537583fa03829b3c1ef01b54d6e21b8454a6af02b40f780e2a69f016c35153438db6415a99ec35f15f53c767f181a11e394bc61c080b726b14b460578312a57b080c26852b587be1022957d1e1049603824a0c941255b0894094528180b64a02954c20301c14a8e39d87490dc14a861459334928315d42b98751224a04a44a080ff0ccd4a4665684fd161d4a06019807d240622f2936cc090c562fea930cc7f190618ac63c525381fe0c4a920c4fd195119be43b88a30cdd48ce9199041086e3dba919c43d085e3dca89bc0af01bd4496109821f02513f7e892913708623f7a902c1250082037a8eccc05186a18c462b51cf88b6478a8e1c03d097a46ae34992449cc7398c1e951a5849204a28c7c1311b5d45e600c82eca2bf0c3417551558b2e4eda8a6c59d234936962ca8da49b43165c6d04079855601e26f4c0391bd136b62178daca29314ac8a6511da846433a77cc76726793bde1209342853b16c414e4ef3a8b2470a778c4b11d393bae2ce918e9c8317147204e31848638c26efc52d1bbd367e01b8d9e9dcf00ec8d94ee38b2e4ad272ac5bd1ca936ae1d28daa9dc303e49c64edf83864d3a76dc24126ed3b6612191ce9daf08ec9784ed1874a4762754c5a51d510b7617b82dc9d971dd48f04e3d832638f26eac03f1ba9260e11b937a87770eec4c149238776248a45bc25b116d21ee12b887a9c6b011471a4ec7829211da75bc55b22bd3aa601f83d29d4f013497e42dd814a182416e4e9d8b420f52747c50d08513a1e36693dc9d0717142e387529ca315247284e57815e02ac8d04e538ac24f7c22b4e518906393e0e4851e9c93091ca074e47843a08541024e418c1a169c2c7406780ce08ba71ec29106ad38de15b937488a703bc2294e35858647fa719c04705520a9475449418abe0404117493f927e25042c740c38da2030a521c4f5148538c607693f1258d38be11c8769275138b63b4911c9c4b18b43ac86749c3f03bc32784569c2702bc1774e038e761d0c3944df98ed61b826f9c773253d37be29492c69bcf12d42598ebe9bbf06f46e94dd7848650326e9c23903c936be34983229a9f15742ad853d0a5a353a5f1c55d0ab62f442948be29b3b14ac5ab4d6989aa126c6b44d9990a611fa686c4d528cd31062798c4099d304c434992af0be1322e2ae855f1cca4a547164b7183fa4d025b6c2bd008a0392530c4a90d59295636b85630ad63672240c823112e18ca20ac5bb0b7a36bc6cc8415093e298220ac5bd0b7636bc6cc8ce90bb22db423b8a550566376c1f08c8b0ac615ac2ad8da1082a11f45b88a611a1a22ac45988530faa46cc00184810a0648cc0ff8ef69b4300fc6d04daf96da11dc52a8ddb0b7a16ec67486dd0ac615ac8aa8ea714c2105424c8d9d807e4aa25b6c5bd0b7633a436e874b0bb21cf437382290aba086c2ad855f0292068c0d8894716da04cc0988d99240a3a1c94a8e2e96db08a410d8149036216ec2de8ce903461d2c2ec873d0dce1b742ae8b6d09de156c2b1856b0abe159c76d8b7123ee322c530803528f652526ccc55d0abe38dc94a8ec69a1b158c2b58da499d315742af8e9f252a38c2645c55d0abe36ba5edc5850aee191252ac55d0abe379a44cc0af05d9220e15a8d928f43465c724479f8f3620d22edc059285d154e26a8d7c88f7090c9404477866e376a1fcc46902ea03821f0c3f91d2e0f8423b83f91cea1d1439e874b1bfa1b8436b847b1be61ca421f870d1abd11ee6fe86d70856375c304825b1ba6164c1e38553093211ec25f8def07821a4471e447b893215742ad8de3099a0eec4c19205103e11ec6ef45538856375c2c98ef51bc600e42a984b107a90f8623b83e107f210ac73a85db1c061e7c70f87a11c26455470e92611c52164c36b86911b3a22645ed47a1991638a23cfc42b1c06182417b80a50b263a0c7098039087a37e22edce7508ee164c1fc842b0ab6157c3d0879f1bd6220c2ed8e47082a3ad412d82f70c120f044408ce922fa0c042128423003215f49098eb109aa0fa48df805b1c66366415e91e48bb739d41fc84770f421e7c4418deb0856176c52a849d1c9d29562158a551cad188e31185de94ab164c01c843d07a6209444e855b0dae1aa438482010aa9176e73a84770b2600e421e83f90f421e7c1e98823112e20a43d1881f23220eec44185250e7a1d2c2ad825b014a0bdc30485db1bee034c8d294770c6a21fc37083a106e234340dd82350cd619b42dc81e30f822322441cdeb0ada29544418593007210f42158e4f014a0bdc6fcd1a50e123a3a52acdeb1d3a3ad22a9c60905ee029421e80390aa51e7e3d08e75085637e43cf8e470072394421f859309560f4c412889d14aa395c5edc70d0d5129563458d9b1c9e220e3488e7c8f3f1e8473a879f0d16366c7128e7c8f3f37e43d08e750b261d1439e874b0e521b84441879f17b648ca3cfc3bb0c12096c3cf887f1de6207c25889829107182417b825b0b26105475b8ebf087e1c3452a91aa8f3f10f401c83bb0c120bdc12d888310fe) (ReplayFast.packedGroup 6 0x520424684e485934714a69957b0e861d24ab78e032a26567c1648277248e0b3435094e9051a5682164d56f0e861d2416490e9051a491c35094e92b4312fc22f559faaf61ceca0d8e030a4a5662246c48d248d5676816907f05ea433aacdd07b05ea40928e2c73b0e921b8c39d941b2af61d0c3948525238a151caccd3b12775182e3058afea38b4ec48e2550188ca5402756c7671d5a4c629efd3df2885565e1af8faaab2b14b46a3559384be09d4014533d8ece18bcab8867499c30d946704bb78c164cf45864acd959a2eda8e2c399071e4714a4cd49919014716ac984fd1a3632f46988bc9238a33faac9cb3b16262d0c59791c515a15646317957e8f731ee4647557790121fbc76753bba77613f4abb558f979e13ec56952b78ea21d3c8b78197256d2b361b58accab1b005401180e2ab170b4c76755419a3634d43178c80aa235444aa055898e861d2435055878b4e1902ac2c76707651a562d28694ab070274167554386be0dac5915511aa860daca88557baaf60274306865f0c82560613b85a7059d4bae3b292eb0ce955fe3b38674aaf719f4abd557da5d219caabdc60d27161902abcc26104be0b2aabbc4f9167d55d63df81deaae735b427a8b648ce31d9c3389571a5ea4c5a5b0c4fd09f22d82137c2f304dd55be1e283c3081155b60a384cc976f2edc1ae8adcaad74fb42aa448b839a122aaa0d541128d55a67618408aacf12242ac55658a761582ab1c09f0599558610e8225017a4582aafc5470e5155760a481b2a5f7090c065853d25f5556e02e8288aab318aca255157a2ae4dba463c621118d555e27e88e8822b04542b05555a2c206d2aa9c3eb1d0d55460a38494aa9f052419c4787aa9e1e1c1b58365154d553e55a8a6d06ba2aaaaa6c75b1ca504b6096807eaa97125c266554989ea335a097c19b025d551e09e84c6aa8b0cac3504acd95a20d7c5665543aa220d7c498554194220d744f1553fa20e3ebc21e90ecaa7b160c2c48666aa7714b468b5539827a05e26c0cd8109fa13cc5b555378b9a0fca808c431202154d631591488917122c2914cfb8c564cb2245c52109161562594cb2906be2d12673ccfb19cd4a062179280aa67091411c823f15a138f671e9436a55b0854956552d8ae654b2a98c01d0032003c148916300dd50cea409432aa5f34d468d8bc90eca545222fc45f0b9a1022a30c23928c154b62ba8666aa031604a804bc38ea21d0c3a7873b178554ae30a8426aa531d443a792f1815a02ac117430f8ea21d3c186830f25e1549e30b82eca9ff14f46174d2d816e08ba5e1d25b0541081e3b084f909e6349470194ff0a4a151c5e18d2d0472081aa92c33107092ace2798ab2aa4707ac0714b6189e62d82a90c3c90786131a9e7c3c9279d547e02480e32a3b00840bc551b84c6099450393b713cd546629d8cc0a2af455ca25435982f60d62a8bc61705d522d618688b4aa2b14f40f0551386620b3a727c5491c9d544649a836513b5543e3a481972a1e37941e2924704c209941ac550f8cc2198c3a483c929c2491c1308358a9631cec3a494b0aa1b027ca73550b84c2097c162419386aa0d4c0c991e4aa1314f464655078a9a1242a48c48509d124a64949491161954160b481b2aa07087441555018b0e199aa7fc7430e76153439454fd87d61392a7dc60d0c7d53e6130826506a553de2e28602a9eb504c0dd93e4a9e7183432054f189e63282a77c017004a038a638c35d18e1393e2448e4ea6b34d641a954ed83a60e6aa75c3fd059d539614594e4a9d31d0c3a484850d41539e0b881b2a9cb0cac1a954e3a7be1142a40c3c9078a1392305c60b29014d661958327248e00949ac54e184ca0f2434f858ea7934f2414588b4a9bf1cec3a486010dcd24a627c94911609249e49389290b1d26d64d889b50b1d53761958354a9b7062c8de54d986564d12a6bc4f5194153565ff84fb15c1534e131826124a5534624284e4a99f12148b754cd847229d2a65c5350a6e3242a64c4fd19b5531e27e8c58a38b0b4c06891c4a73b3b7c9ce8ee086ef1bc41bb54c589fa30da9f3c40d0dde4f9ca1a88c4a987226417680b302511ee627e8b0083cf053c0f3454b8a964c9a3c0c78101a9069e3dc81a6a9830df417554bf864e4672a5ec19706b152ee9689358a97301c4164527fa4fe1582a5bc4f518991e7e02d946d0f3e01f2a57c3950c8533ee1b5835d19f552ae14582c6a95313f4579477d8f2a1df2a50c2392601526e290851b039a495aa4cc4fd15fd4bc6978822ea71715d42b9938a9ad713d46b55497807e0f5aa4ac0730331524e64f853b190d524627d84fd193943a61ec85b29f5b1e247d5d0e91f623eac2178fac8e171c2c442547b98ba0dac57c547583a6072c24a5473832e0d5a8b2c03f23651a5601f8694822b459408a42878b860a1aa37c24701c1513e27e9378a26b44d47ed843122411a56a278ea884df00dc34a947504dd49069208b0aa5f337cc5d44207a5f2377a0f4c4f91951079e0f3820703d151a60658bfaa8cb2b8427e8c06a8c314fc9f491ef03d1492692493b5079d36065ba84f51b0151261be8338a86335d4693835f19e550be14f9252a8570db45a2542380d20a7a60acaf3184e0d7460a5367815a4d9a828c0b101bd41269ca8d749ef341247bc843120a1311657984fb1889503e6a4862d1a99))))) (q (q (q (ReplayFast.packedGroup 6 0x54b4968860301fa04a4126830f11a341d4824431184c20174abd9529255a44941ca82070e12043c3a1874f0e761d241808311049a2344466835529ba0ccc9238efb0b220c3c71b8f03238a3c6271bc2b11c6e100478b430f97f22b841b58c0684f341e48118f910c12167c4609321060210dc13c909c84db199c136833706620c3aa7bc5ab29ed0c3e1ca805d040e1d24956957b181e0d5446690a484db0e54333805d040e1d241368617210e4ab41ab957b214a2334126830f2985421e18695a284db199c02e826c9f6340f47d882f3210d09b608790811f3e3d0481790a505620bcc0d2826ca99f543ca67862f1c5a309aa94d15105ea454a8e2c8c11e4d3c5e80f8f6b204a10f48e24f019e2e3c02a87ce2d17f1533e7168c209e2f0bdc17c8f16a85f4ab48de5317849a4ab40d74941a6764c5a333d4f30b5a169c20487491bf21194a9681b90b5e164402e8207021e4ab44a0824d0cce1d24a7985a71bf216b4310872706aa4e66199938a8ccf4564333538b89a219249e193bb2707500c99dd2f52afd4c0e25084af2271405e25a84ad093e405a95bd2991c4541d671b9438a0130ac4153907484db00c49cc91b904d9400e2d09056a00330c427a8ae89ea72ba461b836b18413cee8009009094a400a792c36906c6319a791c2b11e410176234805c8ccf233479a90630cce408a6f0c133094e49aa139cde126aa3aa202ecf250e9201742008df88147168c869405d840e09cc79283c307321cec3a18f530e525044ac68f5f097e4adc02680e301464b248fc8709021e53dc1fa805d1e323f848189027205a423c01781a10189017679193031e863c8479f8f131e76165402e5303a0ce4c0caa8906c9e47423c79153038cce56842d18599227d4ade3a187490b9e0a7c9689545248d3c961398f531e4a1cec10391f90e924c0c2e292b6a6070e541cc8207021e1d246fc840908ca049ca08953728e656a48f588cc9e4b0e642e782070e861cec3a487291e4a4ade37186029e4b173cab7929708be047c093829f25a24adca8794cf0aa13c8e79182b3054a3c92791cf231e954b4e155901ca5a3173c8f25225a1a612f47fd4f5384e653ca791c2a91e453ce691285a30b4a42ca459c691248901761e08257007604cc25495ad115622cc3bc87d500ba46cc1548f529d4f3a9c25e84a722013a9e87884a921d5199e15395a484e73ce439d87430e5214941cc83950aee1d2413985a907b201347538dcd26ae37e42a8852324ae199c9cf95988ccf0fd4139cf39073215d42b9820704e6012c2d5833108121194a0880e30cce54dca1792d1233a508a908d0a72116410e34986ae84e71cec3a18f390e520e642ba85910ae6081c384810f0ea21d3c2d985f725a64c0c024833308ca047c09391cf26ae038c333822f25a2508c0c5833b1d0e45cca8f8499208609cc8179383205109ce6c0886b007e0f5441487d5236609cc3178f4105624292821cf372422410a981d2d31e7216cc2fb8575071e384c39d87430e5214941cc83950aee15cc103874908ca049ca088dcd0cce494c8e38e87226256642a3954aa5a73ce41fd85b2a4170bd47f451e3801249aa8ddd0b3096a3fba8b9c049098254e279cc3991e7142ee8478f3f2b5e3c62847d08f25a64072847c2b5054e41aa79cc5ad0b4e15e4a088f3908bd412679f82b31e31410e8b99049204e016c8215049a36646ec3e5800900b61fd485d8daf211d3ce62d685a708123734a0882070b5a4e2c09380ff0af21d443a78f392092137c241822f2a520e3c0ea504981fe1d443a7916f099a471c8e692529e731d242d38207258216b49c58df91b9a049c2ba866523c603fc1ca86210aee164408787510e9e1924ad884df092a08bca94851101c600ac02481af24164c0c79e8f3725c23ce4824842d27764cecac75303ab120ad48158fe1204a40a481884b9085a4c0aac4d0af217e3fe4864842d097206845a6520bab1246cc3e9920b1e7e3cdc9708da0ab1340ac8129029085a5622905c799104e020c90583d5095656ce0d08ff6ab6350442ba916f238e494c1c78e129b9b004c6e655af856a0aa4790504380fa1a8c3cb904b20862274ad6c6910d5d56ae7a08f1905ea3c9aad4d0a520c63cd481195a1854e5682ad3cf211e320a9479a542f840e1d242b985752a5a16cc1c783311c260d54a174f019e020bd477e4b2586be2c92725cf0f1c963c7aad2c0592375568e30b838f05d5568602c9550ab3f0c34a9355899e323f8481281a1240555ee39d87490dc555462cf91bb806246ec8d95203917a00cc901552fa0f247147c85513807a12f4922506780b6016483354e98d3e5542a6fc59f23654e660188082a38b182417b80a52732034a164c59d2411081e234873b283655ec164824d013206d495680bf23d606cc0b4814929be1d0c39d838f0e5214949d88207179233fc0dd952e891b0d7c71642c9813a1cec3a486e307320b2420091c50cc21994246873b0e8655ec394854708461494164838f28361d241fd95131c2653a415f9252aa274ab4275886b1b02544c317944f27622bfaa89d0b1218210c47cf54e98e761d0cabd87290a8e17e4a69874929de491ca6894e909823a8419c54e9899a0cccac4448d8e761d0cabd87290aa20b242fc91c529a6506c32483fb091a54cc49493bb10d64cf46c0448d8e92) (ReplayFast.packedGroup 6 0x45444ce513f8b3a165c2d0913ea007165c8014fd5893a12c47ea55fd8b4e57dc31e542b86d250aa69acb7506ce34d2afdc62f0c6235daafcd425195218c46c255f78afa15d430155f58b0615ec30155f38b0e15e431e55f198f2323c1b58b00aa6f098ca9b55ef9d0e21648a955ed8bfa3a22af5c6c306a957a61948350abcf027c0d94d9596421a225dbc59f1b2a367a3ebc3af176d17961ad827d20c50c8e5e7853f1a990a262de833d055a179444587d70fea0a240048322abcb226ca3b55e3809e47faaf0c55f024a11aaa36c4d528d9577e0579204abbb02bc6c7c0491b1d576e3ba8688abb308548f041d18d8213920e6c1d10399571602095c4abaf1b043b986e6abab063412381aeaba7085c76548b98d8248c236fc8b90dbd574602892c2839b07340144421890648449ea84e70e821b2410e86470b1e1084291536f8df6148a8e8c1d323a11c0e169936e8dff1bfc381858eaa3b0044a8e55cf8b8e1b142c755cd809a02c406e55cb8c1e184428d55c98faa1f12ae3c7712b114bf602492fc9b5313046d455c5816200a2ae1c13d00514bf60fe92fcab831b149cf4085810a46f220bc607082d56fe32785391d7156f629f8ed8a9ef03e4a7b55bb87561b0c3a955b98d661d241a4827b0631384605d8e10a7d7005401180dea287450c15053e58d9213aa1c1c38327d54dbe0dd93e526dd040e00c8103053e20caadbc7892b52109aadad0cb217a10dc7cd55b18d361a5c3a944ed8d8a1d4c34d84ecab5f388c3c495a982064682ad2c5cb053d568e11a80c903c94a2e07c928aab43195c13e88ceab331afc35e858eab1f1dcc967531384824c4aac4c6c10dc155462fd8e88a6274c4c08d52a18d864a82aa2c5ef2a89552e20e8460aa8b17dc8f34ed18ed61ca23f5c5dd0ebe03b48ed87eb1da1020e36084ea8103020c0008080a42f10f490b45b3a19a12ac85942a9855216cc15982ad203955062e88752838f4284852870d214d05760b3815d075a4a4c11781c726c554f6a2680292526018c18c553784c20c6aa97d24b063554b61208940aa1f09043c8550185a64ea2a7bc6572886056c1835487874a195ca438306a9cb4c4c08c54dd807646cc8b6d16d02a14ca6994811ca9b33bfc85690cd097a3fda178c57305e10aa685182a92045534685690c3094e3fdaa67c61908455246307863ea8e71d0c39b8688a89f17b42fa91e6a81342648508439214917ce2f985eb23cd4ea6767944302b7213c3f8415582b6000c0aa4eb98eca08e475c53998eca1d6c69b538ba15e3e7421890be80f300bc03c4de98b3a37a29bcc245281145ce0ff91728593188416453598d8a52429a4c6c729b94a9e36394e4a4231b14a6851cf8cae4d22778c0331de1367e2cf8d9ea2bf1b1ca6c4e4f8dfe393a2a5c6fb0a95454e366947290b317549d446178c2a473a209c3c108251716099885882fb06040be445faade117a188c3110c2e171468d461786b60da467745c586c6337a2d9d06b054a40b2154c2a920c5081e1b48b6481134de4a27938480bb0224201805c8113022402e957b072a11a42038125040e1c2419b85c529864844953420780ba0494090957b08d2081c203808901360e542d9874922a62334a7c838f2716454430b915f26b2545a9c5c30f287a48463a1873b0e52530c29293b12a81454e3579075a14a426421e8f909ea7454c6ad46afa14a42647c890230b3a1abc9aa91a29d533d4c75492111a353aa61b4836d16751abe1e98ea900723db22e2d0a7214642647c885950dae12c401c9074811311a4abd82070112171495c408980ba1c9ca67820714861884a7985910af215ec2d680890d5d454e27e8b528d5f017404d8395040e1d2435788cd27320d4a357d0a72132428c81190a120c612b46d04089872a017404d83992a66024404482070e121d0c3a7873b0c921d24779833b286e00849c5833302f2467424c91530d5e530c6c0937910d625040688bc89d373a6c6ab54cf824a0172a61c6db0dba4342908c36716a9454e8539099211600149084a43808a49524a2d153148625128a9c4fd09e624fa8a8d1512a52454c1798f9ea96f2c1427a8c98a37746ec25884b31ff9505627784fb160d4cee2c7892709ea269a990c2bb0fba2052968c61508454a9e7fd90b1210e434a6d0c2a91b41471603192d08a2f02e428b81d483b3169401f81d8a10f168401e84bd20eb4a9c3585049807246aa78bcf9d05523dfa357cf931f1e3e8434980050d5d3bfe77f8ffd096e3fba77fc4bb097242ca02ec46900b9304e1af8c129df703fc09445cf8b9e0a6a6b5cb3b09ea34525b5cd6b16c613bc5b54d6b89f635aa608c4bf1d852bbe6088af509e62bba608c4fd296d303e99d95848cdf1d9433785608ccf3cd485182af20c509e678682ad1dfd09b65748c2106ba304202ec66704f2380c2928331066e081c913826d072a0174384810f0e924ab4abd8c0f06aa53dc4668fed21463e4479a94cf213200d42c982af087a418c843952e9c6f2fe4603835f17e90c4661b8c2106be304213cd57b072a199c02e8207021e1d2495682790c2e421c1ab95a9119a093409480ff298509e602e92ad2af611941ca8667040e043c3a4827924a60d5cad495012a7a23341268c0f02be05b4a0a812884f30174333826d2af654a42328395040e1c242e782790622)) (q (ReplayFast.packedGroup 6 0x242cb369556830b053c1c981848d4b18bc51346538c5a3ec20c2c14f004a005c06e81848b7f03249fb44a58f56046a0c2c1850af2161c1e686410ede0e2c0128587089b0bbc972821723c111061e383c91c890f362bc85870c8906161e183c72832257c1e183c7283259c450c899f01924fdc1ca8a26829f053c32f9678829f23fcb388a0113fa0f0c1e283c70792090c7e58525108a28248e889e9079a053c50a875b0de2158443987bb115e110422681851422114c4ad854914061a9c387842f221d114e0659300830b59e42fd96792ce228047e5852511fe090c0a78a150eb615844388845141203bc22989db2cf60f241e391d113d20e840c2878b09de06ec501854912b5114e3618e8888833f2c29288ff0486053c50a875b0ac221c41e483c7108a28248e889e92cf2514c35984412aa22842220c3c507921adc35a89db1bca28120a7c3c9078e211450491d113d2156c7e5852511fe090cb388a0113fa59e407783ad0eda3adc37d854712b61d4c2918a03019606ec109821d088228443b0811503c201c40a4814f035e24d2220c6c109de28121e6c84514123f2c29288ff048659c450089fd01de009400b83c7079221041e6844308821d6c229444191fe59c450089fd1f961494077824310820f342238621108a2824b3c856110e61eec2204453942a3adc2a380dd140612747e4444187920f1c8e889e90a4a4c044ad85491c02280c39b92ab0bf613e450843cdace2280447f80ef13fa090c7e5852510822114504967911be0f0c1e383c90196256c2a585491c02285450186eb0eb615844388873109222bc22984550b7e194c1e6843d21550f3633483b9078e0f24220870f079a129435386a510fe44bc44586830bbe44b2422cfcb0a4a23fc1219671140227f4077840d22b618844209681088d21064208845109221dc7778454a2b759c450089fd081a3f2c29288ff048659e4077967f0ac221c4439884910ca210c22a8edf1336456c39889e9142a4774b41c39112b559fe3aa8761255617ec5084fcb91fe27f4b3c8025002e037cb388a01078e59fc5048529081a3f2cb40c0cd133559fe1e383c923a2599c9ec851b13d2256c10f86fb25ca2854168880cacfb139c502567bacde2812b3cd67108d559de065847aace31994b38567593d21bbcb39d1d1141159c61e283c702161182b37c6c1290159b61e283c92cd70634273566985a64d42b33c1c927b159961e183c7283228729a8d3a526a23b3ab31c4fd09ea598c51d86c11465598e27a94811465467e085919eacc31b0c1aa8215076d17ae2b9857f0bd63652919c5fb2b8d3de631592ea8a2b48cc7bc44958ea6145424a47218e421c6c3a9556baad6156224ad5b10929597e0c6945aacbb1ae42aa565b8a7e08e49964fb79f6e3dcc01c90409f6f00dc01f8fb6acb3143c38356578a7614d4624460d8c1a183c3a954a9a9523152b2ac0f90cae394ab29c537187144c6898824f2ca31ce48f0564fa48e163c30991a095db13e4576564d864e0e6ab25c71b09a159263619426ac8f1834309930e95db2bb427e8c46a2af1d6c29f9156ac874f44a959642ac8b0b9c330930eac871e2418a564189660c22b1fc15f03611b9e3b986e682bb091c0ae81b0ac7b085c0d8563ba7a21e22b1ccb9109fa2b1a626c4f909de3132a62d4c515d158de0c884e8ac6b43ac24f90f0ac6715642aa96318a1a1332b17c48b0aa9589e30996268adf16842b7562d89f2344ab15c4f31a2958a6194919ca07705a48d44101820203ec2134b3f9cae038a541d03b0dae40fa540ca8306be2a022e2ca67167d128625085c4ac4f37fc17580b306310c262d28308ac4b48a40aa5131849e44c2b11c0ff0631588611c852d0ac1587e317853d25d5533e3b692aaa97b062ca1142898d260a22958d2b102a9529e36694bc9bef1434a7447e18fc237da86ed0d31f420bdc8415089a21242247d94e4d8b7a393270cc0590556529a440ce1125c61092418c4d521b9144e28994ce8d53127c8704623853e0ef692780652341002e26a85bb077a1b5c24f86911c32002c00483e91062465c8be889d1116220431186a89c331a442dd859b09aa1b5c23f885510a622344558e18ac3b0a2c18c561b8d864cd2994c24101924ca2142c7f504b21a4c098887f0ef20a146d7538f8aba4e3ab0cc5ff2555585e3188b0ca31b1a64197463d8aee18f2104c40d0dea070c76f918d10d208244268454ac2b2dd43178b0c9d1f134474784cca8f31a440999478ab87339c5ba411d8086570a08bc11704120472257c4af095a3ff2a03c219044e06ba141c75d037a14cc14153cb8a5210348c653ad81de4f2c70f518d8ac24eb42854b33885e4632582d3190376501a533c3951666299c582839315aa03245b3853f01c2584e2ac8f9aac2303bc8f455598eb2556217fc0d10c620bfab07c063062d2cce599839516cd2cce582960d16c618b41c98ad50eb206e458b8651070e14fc1078b32ac1b1dd4a0d560b81fe494c8d0822f0cc6508aabed57d258d422617b90888fef1d943fb4d2d85d202cc696560986d24b12b03c27d01da194446793510235581615282a71e693c8e79190628dcf1b0c3735353846a4d4a79dcea71e75580e4fe89f9005124e649c8937005158063a491c506ad5256a4a822e8faf16242bd86448c171f5c30555ff84c6) (q (ReplayFast.packedGroup 6 0x26a40a4870293db14941e183c90a9a151c2668965147e052411c81bd24fe1da41ca818493d728cc27c8a4493c7278c4a78027003e009400b84f5127127a60b5927693c713bc50e49db89de13d449e49c789de28f24e0c0772c0d25560c28769048a28e490e887110ee212443287a9114627044e38a29264a25524e3c185048a28e490e88770f520f0c1e2967108ca271c483865101da4f3475e49c1881a28a4b388465138e241ca2a84371db526e61e283c7079244bc26a9126934b3f547dc849f1f81268e88884d52215266e9d3950e92bf032c718494f87860f244a749558a16141c39884d508a124c627d823f2cc61534a068a5691670f141e4966d2cde379449884fd13c520c61538f328d530f1c1e492850d5227bc8e88a3e8d5308dc0de81e28aaf1bbc3ae87128007155c19990970aae080435488311166268c2c3858102e215e42c5893f09fa0ccc1e1908d0b42266c34886ad248a22ac0018d989167155c3548201134614940b8833302920f0c1e283c707923794b3788b312de247c4aa836521aa3e8c86c843112bd22ceb3783c5079237944d2908b003e1604a8883af070e0e540a782a111661b6c81b9071054a0c224d2d66f078a0f246f283c321aa4384a8886db070e0e54459c94714ae27cc11994f490630ccc41883c51336135481990d721c600fc36d88b29347009c00b83c5079205e44b18333134659b45198831134a026c48389c109aa40d44dc8fa6938340cc7d289b9819237724d2c9a510630f0c1e283c91062437a4d2c3c5079226e426a9033134a3d124dcd0351e8e2696158830893470f141e490d721b61354b368a328aaf155c19c499facc624f22abd2770d52267c49e89a30b16009c1e383c90aae14940c581b1049a093c4838ed90309268e292858b004e0e541cc838f134a06144b1832f13da062c0dd81b1049a241c0648e2e933f1aa4b314557865e47441c6855693370f2484846a98d5212c424e83c30792431c19990e48d530f0c1e490c706660f0c1e486a921bd25ce111875292d716948b2495b8d860d4a4a7c171099924d6006883f0831245e2d29450922705c4264490f9be60612480c05d261d18d6303842f0c6923fe15f829e91e71b0caf648ed8b421a8a433c59d05ee18d48ca88bc90971d0439b86e28f1f170caad46a5819a045a280c6212a511106294939c830b0614013801f004a005c23296030a0228243528a15121e0874220854714060f141e484ef2cf9140650086a5142a053c4e08529081a3b849ce884b109227a443388712d0647743959620830b1a9450a8501088228240c280bf029e23cc50689c111fe009c00f8025002e38c429496028a03061405f88f3141a23fc0a789c10a4a38c20c2c8f3141a23fc0a789c1030a149471888ff0d4a28541e4850114123adc476450191fe2404280814f138223cc50688ff0d4a28544fe85510f1e0e444f449018d4a28542a688ed93fa032c4ad418591e628343528a1507860f242208185141218844768527098e280a479c027003e009400b9603120223ca487c3c707924dba480c8ff0486053c4e083c70792266c066937726a21e94169884913d23b84b3948fb84021332352c6a513fa18c44cd48f388c6280246fc17524ed1a964fe853b11be4cb43528a0d048611a447f46a593361a94292814f13821d6c46f9171114222bc38a46a58cd21a944ad87092cce282429595f3219523b60a789c10ca223fc474c24325d5237e1e383c90de259d2352c7090d4a57cc23188e88d4b237c47486a508ce2832474c2390eb627f42a2814f13820f1c1e48a010ac221c443988490f7622bc7709443141247444f49301086e512a46fc2390eb627f42a281d70e1200941e18017078e0f2447f80dd283215842aa887323a21eec22989e88d4b27f40a789c127f2119447f414f829e06e4352895b2ce228040a78239133627f429e8469141a193c31792ea8d4b59c40a781b9140200942c383c70792266c46f8a150d4a4c1c17789fd23a218c429d875b27ce2822352c14f0372266c46f8a15141a18b4b388a010af2161c31f83c7079223a48e886a491d3266c50a8a0d0eb2193c4f489fd1c4a48844508a09115e599c292884491bf15e42c388df0c82053c012858711d1237e0a780250b0e237c474c44d260d237eb38814f037228044fe899b141a18bc1e3854b0d4b28244fe840d218111361c682ee830b0f0c1e3941913f9053e0a781850d4a113235ac0db22a1113622686b4918f08ec03b811a8d6b0e5435a8525072625cc4b592d7129d1ef63af80ef0c9e177496f46a5829e06143de86a491171804ab746a58d6a1a9444580cb133d222eb3889a327ee26e2352c6b52ce21a9494780c903ae009400b80db046a14942c3888b14621d6c1c382ef13d6231c8a8488b819215e42c383c3078e3e5c7c993f7144e19142178f9e8d4b1a943ba85790b0e17fc97646a58d6a03240eb8025002e036cb3885790b0e18fc4458f9f0c5a1a92445c0c9145a4fdc528484183ae15523dec395029d1c3e3de8dde8d6b1ad4489844d8eea00942c3838708991ad635a88ed047214943b2856110e61eec479870f11f60f241e391d1121e06f429288408e1f149438748458c5a512a387c70f294121066e9870f81a2240235ad58f0d6906160a781850d6a37cc47484fb2a42241a35ac91709e6) (ReplayFast.packedGroup 6 0x420483690951ff614bc2a0803b026227340ac81d30f5e26f416b877900b248147a04557932606042c4857b0c82155a353c3992b19119e2c4857b0c82097c13193eb22a106064e18181137e119c9d885250a7a14ec29a852912a227544e289cd262207244e4931f09ea24aa233c181137e4ec4ac693eb1386008c2c4853b0a5227544e68467084e152a329c64f2afd155e12f826322a108ce2998556834f14f49d8418193261a9c495893f030225ec5f688f504be09843fb89cf108a26ec132857b0046162400a81a7072a563c4ea863f12a2036c31680c91f0a0cf47d441a784be09840c0897b0fee273c5f6857b004616241318015072a563c4ea863f01b6194a0c0c6a7125621144dd818104660e1c4de826106c222fc1ca958f13aa25444a4894f201205244a181a6929308cc12f903e917f1a9c49f892a908b0994130835306a21ce4aec46a784ca09843538ae313751a9e6f989d1049e3b2c4e7875f04660e1c4de839513aa1bc44c9862d0e2222fc402857b0b1218fc1c990a5070e26f4130895128260cf4836423384660e4c4a8423384660e544ea423383ae0e1c4de8265003a097c0118261002a1a9c4a4892b0466253c0a4895b1376264c4a192830f7e231442289cf0fee58344bd88f501b602841b080c900ee3c124a7c26504be0ce24a4cdf30d4d21163ac88448d4f099412f89d10d4e271449f892b128f05c419c49438a8a270a0d3c233034e4a0a49fc4fd13a122ce3eb915083a7074c45948098ec64c4a38cc76926251c5e38c872b0e2d1fa63f48808927b172c160925e800b1a4c00286ac927700f42d0922c9273000c3a095451bf124c6122864f108124b60ff80b1268112062b48480923f13e462049138b4a400a0a9c03d02a5243e2578ff6921721ec01d916c82a7054c1ea49078c1200cc8a648df8962127c88a449b895a12ac24d91189167099413187050709222e11b823511f9218611c853d0196045238ac53f0e29216e7cb90ab087a4302420c7671d811ffe121937c8fef17f41634783902e0ec23bec0cd02311d5e30082cc8e0703241698f868dd3581479146a99e02392a337c5d90dc90b661cf81bd05b10d5e36183568793432c59990bc878f3f7c7e79113086e3f021e2c77d00fd0f0e8c98df0874720643d5881c830b41e481182f5214903de83c902305e63e42079d6512669005e3ba92ce80070f0c1e48003002e59b407984c7133d03ce07980178cde03dc00183c3079213bc2798017122628ea00bc66f09de0e8c07b8017129e258a00bc00307920f0c26383c70a5a005c11c866f09de271c3548a392a6a287200bc66f09de03dc00183c507921ba400b8987284e0e54361818513be0d6c87e84d521e51ba60019520878f19bc27780f700060f1c1e4894f146a4f6428d922f080e48f2337c0f700060f0c1e4866f122628ca337c3a312ca000c1e183c90a7219bc88a84b1227119be1d189650a72000c1e1849d093e447a1d1c0f700060f0c1e4966713d20e8c3378a3f1466149ca68816901ed19be277839913d2000cb338a35138e19bc354c75b0a56000c1e183c50bf611a4204890700e2118c1219149145218840779665017e0452337c9e9143a000cb338a35138e14ac1c98954874703dc4f483a313d5162e788900f0936403207bc0032a4203da2c3c5fd059516063fb88a68af3408c1e8c6952131000e1e8820300050f46a778002879b58d4258849d22010ee610e81b0874713bc2798a3a81ef162c2bc85870b02276c51984fb127d005e04f888a8007000c1e183c9066e49dc8639663127a59b400b8a32803f21841e840178af2161c50e8e27002d000e001801f002e1c9c001801f079a005a013c7670ced00963b2864f0745007e4f18002802f0f0c1e283c9003e005c0128437004e3ee200fc3c50792007c4dc84311fa613547e3402789aa3ed2012c3c3078a0f1c1e489a2802f10f42178016803f0f0c1e283c9222e13548864017878a0f1c1e48fc309aa3f22001c6a92cde59b40018027003e009400b80f712710e8e44388792c41053e327866e81ef13f451140f3acda59bc3ab400380061aa438181d7078a52043a483c70792139c1128461043a1d0429188b3074605ecb36966f0a4a0ee41e1855109321e0c11984fd149628bc2068fb701e621a4432884d10e2510c2b089d30ed2053a079c1bd04ba47742838731026a519c374885b01e603dc006478384ba0ee41e183c7128e250c49d8761047206f420696211f6e21c4432878b0a0e03cc07b81350f06519a381d66d2cde1c0c3abc4fb09f2251a381c3c529021d241e383c909ce0894230821d0e82148c45983a302f61accb36966f0a4a1c0c48f893d128e250c49d87610a9a10344a486ef286a1ffc4438657125a053c1af95b88e0713f41e294810e920f1c1e484e7044a118410e87410a4659bc292896f149628bc498887110ca3b7c1c689f28d531aa451985250b1615e42c3858109f613e449f8a452762243a354c9ed0d5229143818965040249da381ca470eae14941e383c9047221048e889ef143e06ec37892fb121611a4996862b14811aa6292858b0af2161c1e1858107921c0c0c288df099a25940a481710d5224fc37287bb1026450430089888e0727b452385250b1615e42c385811be624fc11f83af029e272c1e183c9070e563c4f78965099a)))) (q (q (ReplayFast.packedGroup 6 0xd1c0c0825501520b4c4a688d90ca902a60c0880d1d9e02a43f8437381aa0604475890311e208e40dd82d327523b3c20587f10fda21e44278dab100e473c9b0872b0dd61bd42b0890d0a4a14e426c851b120a120c4844359830203b401180d5002a036c1ac837312c227fc4d0876914910dce0c08373129a26640dd876928064ec477b92fb12a22064408852d018e26543d5884f23e21adc40e437383020b4c9a88ecf019247c4986895886b306041ca834712e236544db43478302098c4b08703134107060668a2481ab0e4c0e040a98302195c378875b048603b41d288790f56213c6eb8561274a48aca2191cf0a7600b402d80d5068e135c46487f301510d1e8df83e90b82521a06ac3bf014e060412a8835105e1e8c006883b01aa06fca4e957726c1070647a81810382240c47e86570ed2500c9d88819102214944279443239e102c1a389190a6e14ac482890d0392074c28e88f909061fdca29434783020e442a588f911e24de448641c186e61e340c080ed0ed207044d09365142d07060c087691dee500c40c87ab103a00b440891f1109e4ec40eb86572886473c767928b086a029c0e0850501531adc05441c180b60efc0389403103620443b48243030203b41d282551192135c8df8835105e003441d949d0382149c3c58359068e05ec0ce89dd1c9224ba3c6c18113fe284c1c889e713320b4c9d48ecf08161fb42a588072672281a1b9c3730f1a236c4ec478d8eb6075c0c0940327623bdc40c88110a7614ac3d5884f23e2207450b80a9805a02fc0c0825f04c2098ca2191cf1d9e4a2c054949d107e1e343d1878f01aa423c39ac68322a10dce0c0875b06e6500c9d88ef71032204429d852b0f56213c8f8881d005a285c35bd443239e3b3c94595a1293a20fc41c879b22fa103c27a91be86e7090c0c089ff06e6279c0e98999140e50348a4887110ee47c43d48ecf05ee4e921b9c1810cae258c3ad824301da0e94132826104c61adc5078911130209f4ad0905b20c20dcc39a46b78302195c4b1875b074a1adc46487f32b162662488c75b04861c242fe8911129e1582488c25f04c221dc3d494b9245523d6488896911ea0e4c5054911922228ac6208a4f13e2282c47ac8f5276127c60c0838b135a27c46cac0c92cd131069fb80c91359305ea0c89c896c3274c0d74b21a82a52da566cb61229655ca033c06b00cd2af62fb85ef0b1d295e3b2931a94a3032c8ef4a4b8a764872524c0c9267d291e0e28204948b02ec30e82ec948303bc12080cd26ca103408c872d27261e9251fc64f267928f6a08812894770e14117830b257d28e606b80d913a528d624193ed0a8e540a519c24325a90006000800902ad28c639e873b04f6011c11791450316274c72b82a0945f02b4a9147d98472587a2f4c4c124b1179e29d8f788ac717a42b185e68b9b00bc55e42878b9a55020aec7d9050d000e001815c945b000cb2745eb800617aa514c00327b50476001811c944f000cae246ff80061bfa210c0030841288e00195ce943f000c6ca41cd8006073250ec0032a7905fe001817e838b000c0e245f3800617ca50cc0032b312856001934c9423000ca274a0d80065552504c0032ac1281600195929407000ca984a01800638f24fec0031c8127e6001943693e7000c9b149ef80064fba4f6c003239927ae001924693d3000c8c249e380064a6a4f0c0031641232e00188ca93bf000c90a49db8006479a4eac00322c5274e00191608c8f000c3234029800600a22c7c0030b1d25163c4888125a256a2287c69b0a1e125a2c6c58d0af616242c1894493a30e544db49278b1a15ec2c48583132a249c471c26504c22b8a470c18105a6275c470838d03a60e1c4a989e113a22762470c9d7071e279246bc8d711c20a0c47149d1846e14cc14182f71d19273e46680f6939b00e47ba4973808e38841568e0e844308844b949cb8eb247d246fc4ad11bd009e32880269393097caff49c78df6557a4e2c65f2c3902160c4808493870904ac249bf831e57a24dec769273126ee05783829373000c1808181252526d611c927e822b090c08a417d84ba05f24d4c3af1599269e0cd8c16934712d4981499f8dd2407481182ab1e31253e4a78a1293270e4c4cc49518006099413094a7134e16342bd85890b064cec279895093131674319498789664ac24bdc25f04c6407a3ffc7650ffd1fbe3608df88e6b1fc43f78211068a1cd24b7c9e7037625621acc181074a0994130876928062064408821106b222124b2c0cb1339258e37586ef0de2546a1a3c81123e220641d280ed0482233c1a3821092ab1d74a87898311d52546b0d89b48d6707242a4931e86b31acc1ac494f8a7627e24a4d3f10ac114c62988a24928700e4a3b493f846e4da2495c26504c2256a2a0c957019223e216bd3eb0fae15020c0c18104c2098c92982d691eb008c2c48427144214a429e853b149225a42a58a4e91b7099413094a70b1a15ec2c4858315c6256c4a248bf831a020a422c7650c9e4b749d246b584be008c13180150d691fde26b890885af060416b846b04c2098c90746a98eba543a353c0ef2625155e29f93b08a83097c13186a88a5f0da42ee884085af042c33295368303099412f857b0046162412a826104c6236c4c989c30302273c320862f0aae56340fe82030d4e075c4ea90cb205e) (ReplayFast.packedGroup 6 0xe3446b417b8152033c07a80d50546007400a819b00ee028416b40a98226060407a80ed01aa02a4225826504c623644db899707220e341c3894d03ca26641418533037a1d744aa82d901960304063899b1032204c40788af26464b6c11988d309521a4483b817d1d09044e067818101ea097c011826104c6005408981d701b61c0c0e0807100ee249c13e817a8383098c0c080cf01ea044c011801503ae036c38180d506e20e6c151801d04c2070413e8f21014237cc8318363136107061318181019e03d40898023002a075c06d87030546007412f8261124e066c05095a68227033c0c0825f04c2098c08981c105a6084682d901f054a41e20e0c9931299044e06780f50226060412f826300e201dc0e0827d054e4aec49341c184be09840bdcf232039044e06a8371075e0e6c06781810546099400e825f04c2098c00a811320b6418480e8f2105a602840cd816902f6249a089c0cf03020a8c00e825f04c6005413e8113203e3c6416980a10336249a089c0cf01ea090415283b1022620620bdd06f1fca0c7c48540f581ea035448c818104be008c131801511e20b4c47c81d3071a0e1c48688eb01b623f437785330a0224fa07ac0cf0546007412f826104c600540bd40d581aa033c1518181003a097c1308263002a0e3c1cc894d12ae0b4c82d901f04fa0a9c07a895281e3238c05040d5819e097c0118261002a075c1ca838f01b6222c06a81bb12de23e44cb854101e24ffc7bf87a9054a1e0a06ac0cf0546060400e825f04c2098c00a838f01aa23c447c82d302f7416c80f86b7054e03d647180a11e4d03563848395071e03543d5802303ae005406d80cf0302097c130826301da03c4381896501e9044e0c080ed0f560a9c08d40f59ed6044c7bf40f1830203b401181d7002a036c067825f04c2265c2a093ff1ef60a9c7bf40d58046075c00a80db019e060412f82611032035407680f127fe03242338f7f13ce0a941d840f1868e3b5c1d8835b124d035640c880b030223c447e80f111f1033e0c080d5038224641ca838f073223f447c88eb11e208dc0dd80cf10162064078d2f726c1033e0e080d512320e3c47c826504c21efc07880cf063e23dca5388e31256242447384f7122903c60e080d5123223c40c0838f11f20b4c132826320ed033e12a81c101aa2464478839911d6097c13288d5072a23f411b8181071e23e40dd817b01ea03c410880cf0ef21f2c182839d0382035448c88f103020e3c47c82d304c6420a182c1c101aa24644788181071e23e4169897a8423553c0ef417b8382035448c839911d60e3c47c81bb072a23c4233818105a623f411b83a504ca0984131817b11ee08441a0905c842306041d2826104c60cfc108417b8382035448c839911d60e3c47c81bb072a23c423388fd046e06041d2826504c20d440bd8210838303540c080ed0dfa008c00a81c1072a0e3c1cc80db060a0d0c4a683e907321d9c3b1896912da0dd62fe86e4868703540e08395071e0e64011801501b60c141a1838f132e06ec3b492fb13390d0e06a81c1072a0e3c1cc8023002a036c1829403103203240c087ab1db50c160f2818101da0e94132826104c60d1c4b7895913ce032416984671f123df4108834302f60d444ec41e5848208d44ac41c181aa0704120823514260e4c4b841c181aa26dc37e857b0b1207044fa81d3071a0e1c2a58a4d12e206f44db80c91426060407683051ef601c41ba88190f7e07921bac25f04c2543c3b1858714a50c165268971037a26dc06487a70f76079629881e4838303544db818101da0b4c1ba81bb12e20e4c50981c10f4a1ea48f88817060a1cb4a8741c1830207049bb437583020b4c076846703020e941328261042205ec1ba835113c90dd6130826306ea0cfe19f834320bd119e0c082d30fe2202c182873126c10dd60c083a504ca0984131837520ba202c1a0c211068242121a3c9d11331035605484630f1e06042a2865101aa0d1c12185e7072625721a3c1810ca2119c4cc83471339035606a81808f1f1c2412f826311e24fac459470f81924fca37ec8ef0dfa248411d870f132202a40c08463131a26143c6c6510bcd1bf64bb818104ca097c131819b0dfa252c1c6816912fe0b4c7f4901f20ee04c4a6e85a321051bf6471897d0e1e26444bb88ef03020994011826104c600540eb80c901b61bf41c3897f05a63e247be833d1f151c3e4bb88ef0302008c1318015071e0e644bf80db0e06252a37ec1d70e1226041cd828303a6262a35bc18111de09f447b46b5887e42c232ac53b276117064e387391469152e31f86b48a8b119c4d6451b84860462282c7650ced114e11a854508a513663eb89c88153368c05443738a7a257a1acc48309cd0d1e315952c81ab194407693f924e62672054c181068e03b405480d506e60d644a689590ed20fa69b2895c86b3090c0c08359072203249bb87a910ee205c9f494031426279c37e951a86b314b41ac93b113310e2e3dd95a286e7008c06a801501b60d1c054825f04c6090c1b9894d12ae074c1c5896712e214048a44373848606041b9839101924ddc3d4887727d20fa41ca89f487d3074c1c58a4c8723265c0e989aa86e70d641c3899686b3090c0c080c90e1e4dda1a3c0a901aa23ac47c81d3121a14b41c393b111f902a601180d5002a036c47a837306b2)) (q (ReplayFast.packedGroup 6 0x11f474b842b1cea452c10d811504461d3c1168aef014211a48d08d810eca193c2ee8d7d19ae08249d48e790fbe36d2227c14f04360454111840703361c541e58e75089e376c1f087830dba189437e47839d4611f46dd46fd8aba05c46b6444f8e2a165c20a83cb1bce3b8c93587a1103d08a603182c12655086e39e874b0dc615742af82290436359c37e84f928b6358208ac55d089e04540a7886b0452157410d8d5109f2516c6a247038e2a0f2c312414f84461cf43a58702822b1c540ed8e710452157410d874b0ab610c4217840d022a35f40a78b6928b6509c2a7414f8aba156c0ed873d0e9608fc37095510bb2053c6bd41158aba156c111807103b61d8427e811516d2026c56147158e2a39823a2c6d70b2a13540058d508e2b100c1114703880e1b8237ec55d0abe036a35dc40704450fa61f495128d6f15dc301462583b639c46f386251d7e37f424e8deb1dd918966f381db1ce212c424f8de31bd63ad22edc03110bd154e01882a70bb515162a287c4844739746c981a50446154c3a5873d0dc639f40ed86db27622d1a2e6d1831159161e349833d231e20b46d245538452086c0da454b85f210f434a4545a37200c402c82a700fd150653484f314d914ce17b9216872345dc40f87f502621a4c8c785a122ee0e4441283650c4914c62e588fe8a4f068c93545038b920fca233c4d508ce297ca334501882a385226cc03d2561119e26a91be87d31a4434983e91c3910462ae855b1d2a3a8477443e99dca38321d8c021092d0e468bb803d1bd90c7e4b585a526aa525a13fc3690d7508ce2798d7883b7076c1194255aa762ef20edc1db04fe0e6412a855b063e0e4213fc25504fe1574061427f84aa156c119827f046614940b582291c920e7620184d087234f1c6af43419a2e14ac68e4325987214ac619427f87320d1a119c23304fd0c7e3a595508467076c12a874b0ab614b46a784f32aa2355a0edc1db064a075c18f8171064a075c12a855b046614b41a0432583b60c941c8817504aa156c1a3439187320c921b8d201169e13ec6a24347868e14dc2938d58868f35342958d46868736745a8432583b6095418f832502e22b4a192c4f517c5088e39e821b23c1076e292821b04460c9410281db04ff0d0c12a82330e96509c2798bd683b71494111821b064a081413f855b04aa14b46aa864f1bb6076c1a187450e7a1ca43108941072a345a1a1c2550ab60cfe1a18bd90a562f4a192c525064a0cfc12a8ecd0e7a1d2c27983470a561b8c6af43478e7a1d2c2ad86e31aad0d0e296853f1ab10d0627a8b50867f1d1439e8728864b190c1cc82d50a4a15742ad8dcd092e132c18fc2550ab60c7c29c9594863f2f4c2938bce85ab16142bb864084ff09542ad855f1a7a14b45e6425584fe0954734427f885a0c7c16a83fb1d6210cc75d85a704fe15742ad86410b0a0c9492e8eb50a0635a2192c2d5086610b418f8ebb0b4e09fc32085850a4a13446cd84c6863f100416ac2551cd210b473082d507ea399216ac2d50806364a16ac31f04aa39a473a827f0e7a1d2c2af83251bb611dc06782d50dc211ac087833f0aba156c7148e1d0dae140c2a9433f80b601c4441803100fa1e7c3cd84d51126365c776432584aa39a413f802f029239d402d8071077e1494114873d0aba086c3a5855b03421b840d78acd1b02200426586d70bba3b942e68e990f26097409891970ef210446fd431f84aa39a42198e7884ab156c2af8e9704aa108a182c5ad0c8109fe182855f0ab609fc2118e68860b0c7c2348304863f10b4219874f0e7a3aec2008688860b10b421a827f0cd21a0c18f8e751b6a0c1419288831c110c9673a84151b2638242cc85e32b92224a18fc4031cc10c162d7864505070e64070427f84fe18441418e6885b3003c1a542d788d20382141c4351b6a09fc2be85850b12278c2ae855b050611a46db83f5092e3994736850309aa14ec6bf42d58b2a16647144283885a398213fc73d04aa09fc1418edd085a3aea141c43908663aca13fc5750b1216142008a1e84ab15f42ad855f1fb247dc212825500323bd4909827f087e37046e78dc70b3610040058e7484ff09542928dcb08020f84134c1490995095612a8ebb087e36f212ac4390876372a119cd4f17c50846294921c83cb38cc4b941d3a9560a2c953827504ee26fc4f58a2883831d64316871482f7180437241518a7638b207ac0f5162e044e27e8cd281eb13e427d8b1c81e32bb462384fb15e9036e06d8b5f09e62d6a06dc4f5236103562d084b708721c343c288c2819f130c98a40a98dae0f3c00ec825104222744469180802b044c06780f504be008c1308263002a02a406a801d070e0e4c4ab80db0a8207949ff40d5819e097c13082630421007605480f501aa007405f80cd09b10076054801d03020b540bd811301aa07040e981510465007606781810546099400e825f04c20054830902104fa20c407888e0846705ec0548113019e060412f802304c2098c00a823301b607f41c68fe5126609f447188e084673dac0f2cf7f054a03da0e9c17b0226033c011801503a60e3406d8fa083a70604130893311c6275c13e906e82a304c4067818104be008c12a8261002a1a4c19287f90ff61ed40e980db0406075c0a8815504d212ec81541d39ed63dfc135827f0f91070646e88e503a6) (q (ReplayFast.packedGroup 6 0x38d40d64a1787f63a1a509c775255d283e71a89de94170084174461f8c3e163a2afc55f0589281e57780f1140b121c273486f90de57f24ffcae709ea30924fad5670aa921be43792b893e306cc4f6c1710445279e02481b2859316842d282c920b1157e2e5855e93cb163426649df866e06ca4eec613288a286439186e293b3265c4ebc049145d27460fe951e861b0c3416249c982ca00a24dbc2c700c626da4dfc61108c126de1638e890e9a23524d8c60d0c7d05fe06b817e935b1b7488e47058e0a4eda4d5c22f0c1a1c1a4d0c76d0d11072e1988385039e072c502499d8b9a038a4cdc06707e5266694b82a0923f0e141cd47cb8f962d72111c91f044507564cb85cd03a91c961f4855e8e3f1c7c3924997824e047c11649958a8208ba4c9c74106fe0d52012c327004926361d68315234201944b948f5803223d24c5d3d108d522d63b983b7116a157247bc0d911ed261e01e8986930b456420449818ed615724bfc4690c8525f61ae8c1892f7531c57b497387d20a7a4b8c4b90b151c0630787010b1d23d600788f492df4e3c364858e841308242e284f51a4924264848d3892db0fbc2eb420989f608224b5cab115820d7c55449698812118c94a4967847e298a4b2d30f0e76506a4b1c6dd1fad25860d281a31e29257e173858e92bb012c89b4959889e495a392c725045d254e19b84d08fbf1f7c4a94957a02240524aacf631ed210bc7b2495386ca337a365cd2716c60d7467945418d961b1c2c7412f825e15024a8c6ff0a430734290494f8b0a0cba30cc619045d24fea24924a92671b3c117492f8c26163a493d48d099924861808181075a184c18688e288fb08bc1c2847d0d9d24662c6858e922b1c74391822e8cc337fc1c78642889b1984226410d81660432488ccb306ba2c72486c6450dee163a144c6d905111be630686f90c89242e05c8e22921333ac1b28b4891c7238c31f49059e5a3cbc2168f2a920709ec023847d069e18342c748ff8d9a065c2e689f891fb52d420448dd8b5e237247cc04b285923de14f81c513aa08b247ac01b143907c60fd81f104591c5609387148f671e5c3d9815491df02bc477934091e34b8c235471580921c54517874e91df02bc20a81f500d211da475c2472315239e2dd88d691cb3bc436b878f1041238e50c833e91c31184235401d8dae12c400e8ef091bb591c32048db809a037a46cc04d226d235e2cb8e6291ab17f43b8923d11e60fa415048d38b9a037a464c1c5045922ce4ed87289127274c8d4488b95262a441af8a9e910702e4116486f8e3a14023fcc7f92919201e0d188069077339c59495c2907334841ae8cf0906b40ac83e82f5219520c62d18ee6905f507c852482d8c8e139a407ca2309c9156e05c80b50ab5202e99083b2900f0cf48d747fb8dfe14823fcd31d1d411fde3b986e28f1f22342b140dd809206a40d585cd0f1e03740f5842a8fdb169ca4547df86ba0dac67747d784ee19123e5d3df27d11f261d5818b04591e9e0af816d13711e8e12680ff04591e8627984fd16d11e7e2d68a2c8f1f00542e6804913e603723c2c18d03611e0e4dc831a8ea7116494a474f80d20194116474b856a0c2239ec59522d50a262ca82888e4312f443792291d3902de05b822c8e2b049c23b47038b4e232ca484025804a28ea033c02500cd1bf601293b2850f0094143460d804a183224ac02509291be601287208007009400146bb804a5252356c0251a591a66012918c8c4b0094b0544ed804a13b22e6c02525e1163601295b08abf00948a1455d804a56ea2adc02522fd14060128e8288fb009434c4477804a27b2227c02517c910ae01292cc882b00948d34411804a1be21f4c02524b50f860128ef2867f00944ef4073804a01ca117c0250ea508b6012822e84473134623421b9eaa3d3c21d8f08841313bc5a041db94321b8a0a7c5950b9a1ab208acbeb067d00961118407029e045438a83cb03b639c473a821b004a37ac3128ddb1dc62084446822303b639c42ae855b024a08240708db72a0d009610d80250e2a39d42cb814f022a13541e5822303b639c439e855d0e963874092803f01c2075c0ff8ddb1bce4ac40cd86e1099a2b3210dc14f022a13540ed8e710436376c1f08deb1b8d086e38a814f022a135401287031cea3b8c412889d043608b471486d707d108b638a8ee310521f548d18e7d0e2a053c7718821111a209444e8597022a135436b90870be214043848b350821009673a814f022a135c26a8715079611dc6f38ee3104a208444e888d0e2a0f2c23b8de71d8e39d42cb873d0e961b840128eed1dca3a6409885271d5d009638a83cb1bce00f42cb855b0abe1b5ca8985f10a021a3c345822d099a361c8db8d651ae20094958422d8e2a0f2c6f3855d0ab63b9424b812b0a4e3a0210dcdc71dca373c2f88db884131c541e58de7007a165c20a822303b639c42ad95e10aaa19a40eb85df09ee4ac20a7c71504461aec73a85971916053c10d87031b82082470b95e108ee19a401e83d5104222342808ed484370ff4111414f8d76088c1fe814e8413368438a414f9cea322c38a859700721c0c1ea8821111a395474f411584360454734855d029e113c35d858d04461cf42ad855f1d2e108c2ba85850412027450f846a8413157c2ad87150aba053c22786bb03b6109400c801110d6) (ReplayFast.packedGroup 6 0x515c92f80ff0ae638ac18b46618806386c1258ea92132290c81182730cc203da31ec5850c7935b60099262942b46ec2688cf091eb21ac477c3fd1d0d145624c8d6c849723d412584071cba11a4231824b0f12100c20388f5165223bc7d5943f07fa386c00a88cd1d0e452c0978aef149e398428a804524de2852730c2b31bba42ba527c0cd149e216a477c8f50496100c20383fd0cd223bc72ec7752bb64aac1c3951691df3aa4853909b2132428c36b84b111dd392e1f187ae9bff3774725902891eb11a433e8e1b0496501447a80a1008637fc52194488f9f165c3e783d49c9737742188f6a9aab35547259045086a3dba725c42d08623dd26aacf73208210ec827424b8496281620386e491df16ec502424b91de11a420383fd1c3600541258045148650fca198b2f811204bc577886b243629a406682ad1efd092e59788ef08d2118c201840707fa386c6aa82a9298a51944e791510eea47840788e230cfa085412592111d1623ec1ac8e330aa92cbe4778469080e0ff470d8e871aaa0114521943f165d35562348089025e2bbc43580cd1aa9328e84e8f9108624262287c50f159923be234926f00c6118c1fe8e1b11de109c711857d22a2328c14f48ef88d249bc031945911de497c18b85d3042e08949c68ecb139e0222477c46907fa3a1c9378403080e022407b812f15de21ac9c580cd05663daa46ec46f11dd1e7e720879e8bb711a446e42b5856a176a516ce41145939260fe92bc90cf10f443344e38ba2138a6dac7391b691c8601e8720927712f449d4a29a89a28a2299c0390a6537b66f68e5a9887310c72d4e41a9a6005271ec097011e027400a80289c6718ec31c8469002a163a1f4c27b07d124d61df893490cf18244334e31895251e2312c3ad0c49002e2ca800a8ceb1d9433a47e185ee1f82714c53d1d712ede17c8bb693f353e44fc4e27a9da33ba710c4fd1a9538768ce829729c1386e008924c9c2f05c464c495f93f2457c4af4d9b9b36301a70ad02521620be47c94e0f9fc23fec17c8f609b2f01041a580a0861f365c1874e0d81124844494461f88d2005430f4927924e0ce213fc27f19c60d8c6944e09ac56346a3d3c7a7145d380626684d10a92125a591d1c1164537f668e853f177934e63b0875b1a7125c61aa94f913a91de63bc881f07a9128e2518971223137ee00c91e496870da41b38b5e8bd3148c2f487fa965f53e450a4b138a4612fc3fd444196862cbc58984411679304e6238c1318450fc657780f1286613a41f893ce8287050c1164ded808e0aac6c84b2396760d6c5914c43808e0a947034c3b9cee10f46d94c1b9836310c61d8441181535166a284f31a9537ae0c6939f0e9a13b2675cceb169125f64be8af69bcf4d642c74de58aaa13046f1c6ff0d41171e2c2861b0b8e08ba6d5cdab2471187e4f0861e9bb707ccb2e84d09baf08fc59d4bd997b23c242178f0e97b310f42188f56854f3cf483482a720550c8ea0e83228a1f143c2684323864614dc29c8bd89ba714ec29e8bca9b9f1d6ca1d49e38d8655421ffc8bf031a0ffc0da49db8c761db44f189db271d372e4f0822e85271db413d804704c20a4a4b7c96f045d17ae3b885ea9b8f06341ac4d939b262bfa6e0ca191bf11e8ea5e824d0e9e1e8c8f24dbd8dd2408a6ddd2d31e3136e619c838f065d36d613087410a820f826d5c74112dd109605c84248bcb31ac63e85e518c1369606b80d90051322664784f31911368e20284d09b4313f457c4afb86ce0d6c57d4d939c5a05ce587853b1601058e0b181730051328e7438088993332646c984ef1945326664c8c9c9b3b05b40af80289b3713cc6004c6f9e4a32041ad8c6e9b3313ccaf78c008baf15042eb4d979b2e32041b38b0c9b2f0da41b68afe9b2b2fe4570835d17e90fa602383e89b2713e464cc4f31931361ea6594929aff2c0427a8c889af7087405e89d4971b14a429e8b8c9adb124c8634d698042388a6b3c0f9290d33ae615836119d5358662784f515ed07ce26884cd03e614442aa4d5984fa4a2a673c39b064e4d125c4cce7170a14d45c44ce78a7253fa468c8d12871264e1cd899319cd13b627693e50b1d28162cb87cf079d25b60c88a0491f71b244b6454f8aaa23ec2a741cf817a07140e7839a9aaf197c8e24d559e2e3daa0dbc1b71e6d353ea0895a49a8f3e4c81282f320f52e0e5c88b7f06be2e0a48fc1fd123d01ae035818d07e534f638f91b49a5b003c00c93af01c933ce039844f099933c670d8d4a99df0e6c673c3270709335e998901c923f0ccc48f49e793ce2832431c4d123760c8c4318b4c99670db41b38bc8991720a48bb4c4d93a600a403981b0988336cc73b82f91c0d309619887049833108c60c842485d70bac1748c198aea00440724beb8a7a38b25f2c33106a92f8eacd90b097a742bc849856f1ff12da671f8e7705ea381a287c50f0999171e2e386ce85270a4c5ad4b5d8bfe0b3a561d47f15852d6e31c863b13b6265259ac71d0c1e1912594d43f1d112bb69f282a0958738fca058db2956341ec7c982f721612aa62cb8a918b2642c2534d079214a0bdc7c84a5f807a3f82529d09b25024272527cf9f085e3e4a526ce2d1a25028e2cf80a290c756cc79e47df90c60de4aa18b3a86f31f7c1bc4a3b834606947894a2f844a58f2515d5250735289611382190502)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x509c1178c570ee6305461394bf277e46741da8c1d1a16314418e881103864832027c5d9009e1c24a1386c1200218bc33988a7115221e440d8a87072a27fc98c8ae695d355f429e8ae787322b1a543c23f09ea487429e8c2c809f17dc2ec87f72746190c2008673114e22a443c881b009e2bdc9f483b515cd013e27d81a512c23d44184804f1e3d1fde37285d907f610043fb8a8715e62ba4317957d0a7a14ec563839915ed2a1e27a8a8718961b04a1391d91d77190c8524a8789f613d4543862f2afa14a429e853b185a1b04a13965727aa314a543d001185e1b04a1393d527460c94abe47f7950e11943fb8af315d22bac32789310fb22b9a3fbc4f509f61fdc62586c1284e476475d47f789f613d411f87f70c5e19cc4538879243a292c29e8c2d0d82509c75dc64311d930b66b0839917151fde8008c2d0d8224c43fb8c20950f2a2452d8a850c5e08fc27a8673150e229c3608879284e292c54648ed9e9a43dc877910900b623b2573cae72b1e2b1a027c04f01c927260bb89c89d6f2a7c75ac4fd14b93aceaf7924e9d6314aca068a3310e2082c43292da9ccb399495c4eaf83721194af783f29d4716f443f45818b0219ca750c5e717f53a7e27a94d70c56329274bc74f26553a463168b569d1f4564a1180829cd345bc8ac84e509ce174ca114e658b9636f2731c81b076934c6af7829910b20a6c0ca93e48ce3091432786708dfb4e8c8ec41f78ec6500476741ed808607dc0f686fc9a431b0402e876b127208ba212c1cd084933fe6908cbd1a624e7467f4e1b9c5a31f2471c5a70bde238a624c8650a0d308e624865518450bf606882fc96832d042798b468a0f06f4283458b8b164262288c4d10a2213326cbc82d1599335e0e6852290df335c836463fabee169c43787230c7d1e3611f878c897707e40f7822c824b21ac3178d8080bf017c09284ba9b2b00f49594143827e050a6b6c5d3122a0bc24abc3ab119a396a2c5c2a90612408a25dcd9700bd128ea68858b0976128a4aac95512ae10dc21e900a9a5b18542114cb3899a1344747850d1e61144628884968d6b32cc7c986b5215932ce659843908763e7a659d0cb087a3e6a597c53320f128763c4885a942b0df48a8485b9b2a216a502c4b31fd91866b1884d08c2b185430c4973a9b2143486344918a1a124247ace69007a00e47b046798aba25ca09dc13b2ad913b636187f688bb57dcac3424b9bf2190a02fc40300bd048633c84ec81b71cc49b440918dba068c57a4061a44a42c202fca0501b60e4c1ca83a700be365483a840707fa216c3728061012206e40908a45196603941988337053a23d450a963309a203c2030c24b080e1b941fe846b08ba116c6b68e1b072a017c7318045143a0114050806124de386c12580e51a5a15d4a618b2f085257e41ac90cf20da0ab40784e63874e32cc1c3924a996745440448e8728ca583c1544a059cc6036e6598a0500be365483a840707fa216c732846500be365442d9075008a092c07285750aee1b9473a8427119a0ae418780211d0e18bc56680db066e3802732c3fd080e011470d926f0142590c69686e5119a3a1c5974cb3948628124cac3ab1329036ea9980db15de193c975853d19662b72502ca051cc92cb61b3835b16593996732805f1b2a216c83a8e9108ca1e248a8830e9d23399402f907504960ae46ca885b080e0c3c8a8911d1d2e18bc92586dd287a0e3c7484e7da132408c73e8ddc9ccb092c02f8e9f0c22102c732864323a6190402e857308ca1b9473a95af26660e3c1548c07183e3034a808c3c9d2331645c88a8b1d2230a2732c62100be092c2038e651d42184432085730dca4ccc73a82a918aa30345458c07019a1ffa750c24b00be3a7e32187271d1539961fe8e1b04963994711964317a64b8c93d94489ccb0ff44874d959b2a4e447cf4e6190b60f1c6ff8d95096242c26cac42f1b2937fe42d8dff2162365621b8f9292fb25f46754d359bb239641c8c4bd07212f4e971924b233d0d5e116830b06ad2bee57d8d948acf00fc73243f198fe2c2c1b38c0485730ae45798e61184d0ae6a158d3480bf100c20386e50572159c02f825f008a1d2439d941b23c2386c9378215066e0cc41f891bb1cea39e4330ca1511e9017e15c8567008a017c0dc83370662531407291bb1cea39e447a829d1429017e2b3804507fa0ae412580a100be198250ac2ad0d5d23d67fc90d103462f4a357d06120ca3f9449d906e8cc30e54235846107260cdcb198a148acf0ae41ca866104961abc47a86dd191e3d4ca628d5f0c5a50f215cc661049601c420383fd0dca3aa4a6290a51f22426435790a3213600e47a985670b3a0f4c13385dd103e346c8cb92c5237e0ae2633ce150966383a57dcafb18ce0d8457f4e99ac9a0ce274bd1511d2b0e349254e8d9c1e12d48994e85811225b44944e83948a454247ad11d11e91ade2bf86b69d03429c7f684bd213109b6591826c921f467c23545b3921e16ca73ed2f3214d39e67c890a721324124845490f896212b485644af895e243c25a90cc8cc3101c37286609ceb530c85186d7214d39c65c88c59101a307a736c9eb063139a67c980351fdd399601c8f6a8cc31984731c24b295d39861b58c549cbb352c61785dd1a9123d68578273205919862038a430cc2092c47a8e5d0552531272ed45900c6) (ReplayFast.packedGroup 6 0x197c27f83550b1e1a042c644ff9d66197c72b8e69214e396c234858507f206145b8830b05ca0ce491f8fed028e0cbc25a86cd032e299c2088b3487f3197c340860f0c261834366898c878f11a41e3868306ab0d540c243c788d20f1c0c283f9015e236c257d2a909a10f1e32c85850bda17d485390230b463cd423480150d0203846db8175071a0ce491f832f0aa6240c83143bd809e1a0c41743559c2602bc5b89448857340ac1588f3c850f102423183f283df013c0b2c5fb0dc901d6a0b93b0809f059403a804f03de42ec913833706621982103c22f050e1b3a0f7c1650dca01d402781ef244e0cdc198880f09a2081c1ca8985233a360420492970c8617548e48eaf10d64aa4097862f12aa0f1c0668fa912763efa103c8cd233a102494b85d5252a47248d684651d524aa442d41ef82ca22a20cccacf25de2b2a0b2c075009e05940cc91fb0d6106660b281ef2bea57dc0cc8075009e1ac48ff80112bc6489c1988207127e1b4c46642078b560cc42a0835282cb013c03a819903de0ef40b283930dd105960278075033207bc1de927d0b5205940fe8203147646ec26882072775059603a81ef119a0ae40278199077a49f42d485ab2bea57dc2ec8ded02ca2bcc2578e992b561924701805d056214948188ebd0ef505961998049233a2b340b284ff0e921d0c1aa8971043a02bc677805d01c113fe2e589e909fe02bc44c8107005113fe8d09411265512be19c82b9119a0d3c74c871f09a22b349dd955306d20d9c5a18add2b7e2d921ded27d0b5216ac2c891512266385416886db0962086c1998a151c1e28ec59c908709b218fc5ba41ef809e01d435791fb0d62212cabd81ef06af1dccac7855d10c507beabd804f00ea1abc8fd86b10b9609840cc85d91bda13fc19c8a3b077a080c0fc81ef095e1d3c74b829f1cae0ca41a68029045a0d5c026810b17c620d42688b4d087219c21ded57b109647ec482839b1d3219e4a2483bc89ff55ec42591fb0d62172caee84fe920b26046a74863ab4a493c0dc93888dd30384a0881b9265513fe0fe89d72822247c4c0829e803f007c27f46b18dd236ea357c19900ea013c3589227066e47fc198802b120a218c8dd86af05563d0c8fe8f13245a3cca431d57b109647fc0098011001e0cc419b922704be4a1c99586c3130259848ce89d9157a0bbc350838d13ea1ad443149d98b0a1874172885b073638041b849058d620cc419b9227033201d40278905127f487c15586ae920b1ac4abd91ff001e4a1c99586c327ae2f92476cf411e320be478146b1809e01d40cc840122a20b44368821b06660df449f8c671c1e44cc70a8f3910b6068c26c908716a62cc431fc62d22ad086e8998e150962159c922869320420ac47994199809e086c22e8ded2af6212c8fd864305aa0e6448a898101c250446e686c11b7206644ec4361800201ea179c03300f5086e03a804f1bda18fcabd840106c20bcc10d825f0662238c2c289dd0d5e0aac7898f371e8615bc79942f3abc6013c03a8401043737b431f957b1096169c47691ad0c86474c1ca898116463554158890504360bcc783842d1e150d866f6863f109655ec27a836706c2190c1ca891513021b0467246718b8a2d8c3388b5884d7165c2ce910680eb1ac403a8ae911521ac403a826b15d3489c4ddc331116b3fb484c90a70ade422a355ce9116a509ae3588075009e37b457486ab137602bc57986d11b7a3cd47f690232b3e00bc13594490672429ca38914f1c62427ca468981116a0d3459ac4bb1d312bceafb94491c251aae355818493ff18b45bc46798cf227fcad24ae9905e1aae358804f1bda18fc36886ab244e47ec1988e811cf127762f791ff001e169c943932b2bd6089451646ab8b4e013c6f6863f11da1ac435580f691db098c4ee46ab8b4e37b431f864305aa2cd4a79839913021aaa35ece871d1d1ac619b86b0855f3ebc78282af1f011ac645495e30d7a1ac447695dd030923b6af186bd0d6220ba35ec8ed009207f4a1695e30d7a0612476d5e3105e1af602786432af6212c19b83990e4623b41c785ef0b4e509c35e8f71066e03da03ac075247d2b9e9ee8d1880eb0cdc02788d100ea48fa543c143065d01d6027840109f613f419990991e6a429c8458075235527fe3b98e9891db37b4a0886791b7922a6468804e901f2b34204919d22b11ac6732804e8d5737346dc4565a91a132a1dac6b10aca1aaa0e1c72709a1013e02781c3076a39d457a47f78f6602021dac04f295203c457784fd115231643fb862d298a190c40783b512c122a657794c5101e0e645c8480f8c5e14f43ec80d114ae193c3288873187a303442183eb233e102c22347f7847e13f402794a901e2316431694c50c86292c2f38f4d10e61cc40d088af200e07041dac1751721070e0278aef03860ed43fb83fb072a3a1c46647f795ea1b6ca5495fd15ee18b486943b58386176402794a901e212643fb845d298a18bc57483b48fef013c0e185d9295203c424c95fd15ee18b4a62853b2afa0ed61fd840111d9070e2ec804f295203c427e823f038606940d1845d298a18bc78a867302ea229c5c888790a7a48720e1c04f2bea57dca5480f115de1174a62862f09323d340d0900702ee47fc81e830921de16a41fb84c3101d013e37287f7009e311457984f5109655eca318c4b0d82)) (q (ReplayFast.packedGroup 6 0x35fc659885a803f038c2f7801f07f61af200fc4d3020e47fc01595e323f6489c07186d1004a454c1fd8083042a0edc57d9075213248fc740801e820f038c2fd802505c618dc5908ded133e0984425957b080235fc17582790d8659242ae87550ee6064c956912526922af4177810701fe59148d281ee85df176474b8e7d0d6a08c41f88525243a21dc451867323b63a7c57c419384f235fc2008b2107f609842fb85ef0bf611ac73086b503264b8c5e982ef2891064eb2486c304c217bc99581930032006c1958cb3157a05d420d855484f335fc2008b2107f655ec13085f70bde17ec927805504f20bbc5f6846515f63eb2177c17508d62f4c8cf86b505ca49c4708854714320cb46f242eb88020fecabd884b04c217bc2fd835705d61b0cb2482ef023e049c679831b020e395c8d088f70e2a3a6218dc1931d2e0cac4eb851085df11ac07082d9071a2f4c99542eb880255ec8e3805500ca0b6438a827885c7038c2f780250d82509c1fd80831d0e074435e8215133e0edc60494d517f22bec2418c030a5638b2071c025011224a417195f72bea038c91391fb23fe16ac0088603144617249ea87b90852216a071c2e32bee0094a3289290112267c07885cb1a6239a424183fb1d0e471ca11800f003213ac39c87410e922634177944902ea13043dc888101c65062171c401004a24a424c946501120fec74392110cfe1a1c3dc82e323f6578c175830f20e90bae1c9839523c2085426883590aa90b8e2fa85ed08d2267c8e38055001e49c489b8dfe850f4ec463c4279a892249a0f7ce9902ee27e2081d57b04c6184c47140f18b5249f2034c0d1019a29c2027c66502160c6a012c069244e0094027840901e225a4171915881e3013c0128069244e07bc2348669020603c44668ea922a62bbc09780cd04f247e416c8573050d03c68318f350cce428c84c85bd01e2165c01985e309323aaa081c04f004a01a4913846308d20e4c1ca80e1066e0cc48dd8e751cf228ec3308102855f489c00a91f9009615cc1a5829f077a23fc26881fb04a509e61578279056e0aac7c140918c323062037c4cd09a21374ab54069804a07bc02788d115de03c4a6280691cd2120c242806f0122063c2618e7515ea0a5e51d923e831f09ec0238e6908d2005420486850cfa0fbc8ac84dd0c1a08bc4ed94bf0e0d024688e882f22a202447088e0f0986216a037ce69090a120c13d804711a211a4070839302ea01bc8eb818f2bde52fc36682970cbe38cc34289aa831f233491f909d08c62bc42068aea80df11a407083931cd21214241827b008e118c874947323ee01bcaf78197052e187c18584ba80df4564466840911b20612034c02511a207bc02780f1298a2bbc234801522a601a4070818f05d60f641ed83550c8a184c30889cf0eea47841098215042e0fd405e806f140e00a21aac3951cea233454580cd1f210bae027846903de009446880f115de454c03480e1031e2b0c24c80150812162c231867d07de23344ed83870206589c0d28d4706123c620c7d11d105e454436e88cd072a0b441c38e7080d30e4c0ba88cd20c63cd4811923f0a8a428a012c1ef009e009491391ff23f6578c008801300d22b343418cb3070101a603480252bc647ec91381ef009e0d540c742e3866246720c7c683031e437451d83310db624fc57a4069809e07bc01282eb0bda2bbc6f6846923fe004caf191fb0b56489c00a850f031e01a4171867b0d02184c4ca42e38bda2b3433f868707022794938406980d20b8a175c2eb06ab285c94342ebabc6489c0c791530c7e0b8e466838705d5063e91f89ba8207296c5638af70b7e2baa02ac5cb0c4500960f7804f06aa0e0c01280f1159a37b435885f50bda39a4759818f22a2015470e810280ab45443588eb31cd211a400a82e705ca13fc8ce96291d0e0a5419980550051063e32f8469002a1a041fc8918804b0e0c1aa81ef009e11a400a83c715de37b435885f50bda009432f873500d20a54257858f0a820cac9a48339042a063c0ba81771d9600a4171839b0eda2d6c5088d3c895f184c30e838188d204bc2008a4f10d501a632f88cd0eea171c08140258bda17d42348015249e479400c80692692163c39a82e90c360e341c3838104a60092081c8cd02061b4a1e3c38306aa07bc02785f50bda0f1c25785530c7e39a41858485145a44cc36d8af5034a23b231fd1531066574c46645538bea17b42578469002a1ac4734830b090a163c51682e505ce13fc8ce86cd1d0e0a5419989f900ab0fdc02a44ffa2661b6ca468401043512be32f83ad08d200548a891a107f208946f343c7809e0e0c1aa81ef1d6657bc35888cd0eea4b3c1ca83870e6a0b449b591330db639c21c1c35503de013c23480bf078e03c45668ded0d6217d42f68e691d66197c72b84af0616237419c8383289252341a6834f29c208bc25d84110eea3a62257c65f01e211a48d080e7042e3b2c9dd836906ce1da499f8a6c878f0d540f7804f08d20f1c57786b10bda0b6414f932b0cbe395c46d84ff0616237425744ff88d2197c72b88db234208949a480e11b6e363c70043c788d217d41e388cd12ae45bcaf786cd1d0e454c70e829508220fdc1de92bd1d310f1e2348a12877b00540ba817704a623fa1aac1ef009e11a400a8e5b077a17d42f683c701e22b346de8e691d66) (q (ReplayFast.packedGroup 6 0x63431284010c82190c2be85850b12183c2f491ad02e20e3c2d98c1b03a9059e0c4846a81c7062402a801f0366578c2ec80910056038c6f9816725c605ac9a39151180a29fc5fc8bf30486009eab8802682d7059c232816a82cf007c02a8df301c606240d995e30bb202440158167268e45446028a7f17fa2fe43b282430c9e55c433b4167803e015407181890366578c2ec816f012200ac0cd816b29b602148de8317031a07f42008503021e063c6028b7b17fa059c5fd418f8da256ac0c28be30102419c3cb8803031e2e249d8836e831f126479c86a282d7007c9ba81b282cf193c71440e380aa007c0d980910056098c0c780e30222064c123816b02ce283405d85f72586216c0eacc3109de30ba0c9c0550bee007c0d9809101c6044402a8189031e098c015846b0326291430e93d11432172c938884b06661a840af81710922100435a85b3185d064e00f81b3005601540c480e3012204442358df30802176442d8b85186a308475683fb2615063e02a801f07f622fa0c4c5fb00a905be10c8107844e06d202ac05508ba1a0c02ac01f036600ac02a8103a37a06344f6405580aa007c0d995e30056040c87c80e122a2285c6cd410382de007c0d9802b020e040c4f6416f80aa007c0d995e3012200ac972816f031245446cc8c068313007c0b790f905ad05be23480f100aa007c33481b32bc600ac4f691eb02de091c8a88b7b180e2fe45fa8a7f06be42948118f9120f2032c3048bb682df007c2348103a8de47aa02ac01f036600ac08180e300aa4ae493a89ec81c7098c04881b3268e46f402480af13a50156081801f036602440158111020e285c1fd95f704c60ccc1118ae302de058402a829501c600a2083c0f1003e06ccaf1802b020e49d430185a90312301c5fc8bf506be408c83a83d0831320bc70a91330db612c40b88c468207040c083411184c60124057948313a61052083c02b13e2007a081c5f50bda11a413180f1003e06ccaf1802b23d6086412387db0206041c8a995ef0d9a0a540c741078802118c3c48107180e2fe45fa959717f5041e417885b0621040e2fa85ed04c6184c340867b0b1e16346d540f1803e06cc01591ed13d9031e1fd88e08123085c96c406d95022a2a02ad179265500ae015801f012206ca015cded020601b42fd85f700560154361957b122a190a02ac5cb249e55ec4908054805700ac00f8ded0206172c03694bd018e55ec36185f7036a091c2e58261067e339a063c02b003e031c20081b32bc639f4083817101e1041e97082b1206212c481240f198d60d6c63e40c78206007c9178ded0b961e8c0368111297a17dc36881b5048e4e2400781b32bc620bc0b892c3020d01b600f81030b9652f40da8247245e37b43d18111271201b400c81b32bc6031cafb923701e20a5474382ed22a2385a078c1030222031c07885cb0056007c9178ded0f4648dca5e81b5048e4e240d995e3031231bc73e40c7803e040c2e594bd04c217d4063865f13c24d2414d40c78d06007c08185cb297a06d4123922f1bda1e8c088938900da00640d9802b018e0a547438e172bc620bc8a88e8305d2100450a885b1c120da410d40c78222118c00f81030b9652f40da8247245e37b43d193890366578c0158055032631bc20086690f123eac6478b9d152a3e448529099213a031c27c8dac832720bc0b8833304fe44cc25686db0572529410d4111803e040c2e594bd036a085c0d995a5265604442fb957b0d86172c13091a1031f05b44af411182064cac00f85cb245e37b43d1811111e2040c2e5811101e2007c9178ded0f4648dc99595a5297a06d410b82610366578c46e818907f63a1c64c80e313dd062641791330db6041a088c1032656569400f85cb297a06d410b85f50312100408841898cbe172c1308681145a240c36393448223007c9178ded0206172c3d194bd036a085c0d9932b0cbe468446e95a502220fec2318e870f12216c6444111803e48bc6f681030b961e8ca5e81b5042e06cc995865f23422374ad295e3005620bc1fd84631d0e1e2442d8e0906d2041e199821a8207007c0d995e3133d038e05d890e8057007c0d9802b01230cdc468402b803e093c0da8189239606ccaf195a5133d0096332919f021654ba00fc01f0dca00ac071801f004a02244949465061e37b404887b911a2199c12f92271a6239a494b91c7081203fc2ed84870906137caa9919d064e25147d5812702fe0752048c30f2482519475b8f35214601dc2ee8b0c8057007c37280e3003e0094044892928ca0e4c1ca88d1244e10241f5802b28361cdc19b80911bb500ae04483eb07be490475b8103020e3d2c03b802b160604448f4410387be0fac08185dd06da584458141078bba040e5868c9500ee08ec9d640e388d2007c01286e5011224a4a328ded11a21ee4913840908c6038c187866710b239a415784850906063c4a28faa81c71dd41c9839523c20cdc10a806e803f007c01280e3020e040c91395e303de2c848d684d08207038c083801f0326100413c827b0e06011c081957b00aa26043214279804a267c31b915315f639f20f7c6c1284e190a0c9c0e3020e007c2d38025074e13b41ca8773020653ec4d880550d82267c31b410788ba007a071c683003d00ae5858a5d108a2c0a00fc025020e489c8fd91ff2bc60044009801f1642) (ReplayFast.packedGroup 6 0x259459f874300ba247a22dd39f193110a602c82f2882f2f6448842219cb634d473d40b988b602e42148220814f029c20b455f8abe0b3a49fc5390a6e2eaa49dcd2b19ee0d7c6bc493399da352c1af8d1285930b2490445198172109a214c519085124c689f8a912246166c8904917885e245a452c171013606ca179c2f300662292296c52d1c5d24be4978fbd1fb610e47eb492f925e448421d913a925f10fc21e911a915324c46a04839803e1004167437d86fa253ca6040a3814640bc2c9902c8e1732045d481a7191d0bc645482f08c7b19443ec42f1a9f60bc431e461b8c363a6a12ac2550a7a20e2335c66b0e15240e1228902924f3cf486590ad1f36219c83e492195662ad248ccaab154a09f45454913943a4542488cf511e9e10dc78348fb8cb623ea487d02d061242ba39ad0b3061240c20fdc0e103f6234a2ebc63b0c72175c39a490586124084821903091532b1416a94f30d9e245219fc33f1f250d061a0853b1151240e121896687630ec421448ffa15a0c2481548e5a19a3cf447290ac91ef03b407c8a9691e32c9459e48e38e924682440d3e31102357a470c08d16c1237e29f853d1575237653b853b14f9236e16782c7011e23661f482a09187100420182ce8bab17b42ea840891530d042948d32913314ec29e8b92910f341456e4881a7c614f45f8430b8aaa27d46f1410d86160432431cc23185d212e25684e6907314a45e248358a5214ec6b9473587561cd2381c703107119fe156867e901f390473641d39c82074a1f7c6c907dd12be30784ae90072b0c62045eb8b0617aa3edc52528311ece131892e8f4700542348a208ef700542348a36839f00640e7447d875211f238ac261146117a637f85e88bfb17f44db446f88de1c523bbc235266d1cf637f8b128e6b1db45ad444d889a549a132c2651205149e2598526800b1684002463d8c7a52443bb89328e3f38e4166471ba71a0b3c1fd84ea8e1f13f45644707913a0ed2382cb5909fa3592381c36b19c11ba64888cbc85db0bb456344ad843a089425646a1a80e1a82369c6cf043e280a35ec0cb153102a62ca84b101511ac618482fa8d5f290c00f46a1a46a1024a20899a8d3758ec522468787d6467a340c28b22a519fe36c873c8cf726e433cc9eb234119c62948b728c7f0254046802888bb1ce422e463796aa2dd45368373163918965ef8d29034e352a311c53d2ced187e468927d133d187612194cc8c3714f42948be886a32ed45ef835f17810bbe177835086c70da41b18aa68c07100c96481b287df0fbc27245ef972213cc5c544ffa2b2467c27f45e3829e1a4434990908afb06842be45db87ea3a1a2e7d17b1f3917261fa88e0827b04f441645c78b76171a24ec49d1226412c2ca90468b8f165c924456fa15e3fe4868856f2125027604e85bf8136017a2ccc4c70b32125a2a0c5bf0a822c722dfc4fd2a911666aa384d08b1705d4566457d8f6601fa2a9c73125d5151662c853f1721150627984fd163114769718e11233d145e6e98dfc8a231a54854450f8c9e32fa281c9b9234113fe42c82990b9e019423044ed8ca2221a220ce2d19fe13f422044e1a56e3a4a247c48f24ae35a4a4d44d384762702257c71b0d365962256c0bd0c8d127648985a30b32448a24dc49b0939117e22f9584824309ec8ac804709d61ce4090449d91be447c24e91388923177433944878bba476a242c1c90a3905160a285168903032c08b445fa5ea19ca22ec7410e921d344b74233846635ba18dd0a50636426220dd653185d09fe13f8c12882b090c38743f9a14a4264811854b1f210fc6076939687cf0b1400f40b798d632741af8c7c816702cc05b43d18b9a4d021e3c705148a47421ded0991f2210ec8504383859a007a1c0ccf506ba34a21b7c36506d6338a1b6cb0f18e2320a1abcc7906ba31a2034c069170a032454243558eb6242215cc2b911850d2e7c982f720f50cfe0ec8f6a865b3fec7f482f71ec10c6e79a8f9110ce41e20aec15d07cd0c5e4d48bb315a20d945e442ef844a35ea176cb9106ca2dfa175ca93153e0dac52e41cb83960e6a174cb9b01962a4a171c3d30902235a15cd19513110abe00f82958bfe0b3213cccf1044713ec27c8b548437346c27e8b3a80df133426f806e840f0cbca46963683df31bc71b41d5890613746964193a4da30120c7cc8f17f60d8c634418999d62cb44be416782ce03440668a7882cf2f3c0648ab6822316a496140f1885a430202ac4e112b100ae0779396803f0154372802b0222007c07891bd031a088a078c01f036605a408880f100aa00ac0c74111a9ce007a081c45f032503c61ca81030c8603c2081c69d003d03c600f81b302d20154372810300aa00ac0788e75180d03c60788015003e06cc19b8055012200ac0a4922f022206243e4823102ce30a45c88a8b0ed2500c52480c91032082caba416783aa059c4d641d58dba56720c4cb8302e239d46148a8b0312311a088c82f022206120c9c2070811040e00f802b020606ca0c7ce751516311c6148b91031314e476c4167812206cc08880af049a279a071c18d1d0e4f9414f405582ce119400f80550312038c0b3816f01220054abd88e307f626fa0b5c3fb08c1059e0c4801f0122059c9a3846a82cf038c2d38189003e06cc0b78091005648bc313816729b602148de824d08ee)))) (q (q (ReplayFast.packedGroup 6 0x15a42f0455d91a2478439c8be48a3b02144c444cd8de2596a1c2c7010f6609941c2441188d61044213415b82b6473a257c5290f424f4c400447da4d21bdc39443ed9136250a1e3d0a51f222cbc84c4327858e017a09bc137132d0b2e151805f11a107ce3ba92aa82771af46434103808606c2015c02b064e07cc09d846b0aee169c2d785ad0dca1c743918103078e1472081c46b075a0ff41f683eb003e040c16543c783e600ac193813b08d619941d685a70dca245439385af071e0f1c8cf8e4507fa026400f828b05950f1e22c8bd283e700ac0f9864286ff2a0c36e934283e716442d385af0b5a07cc19380e10e4e1c24372838f072a4dac25285b31cea1894385920709a2351c02f83330ace0f5415186ab10490c9e2d385af013a1292118c3990c85040e145810283e70e6409dc643005716b42d384690c761b9409d81f3072605d40b48463125239d41188ac11af2352c694802b1ac908c610085b283e704ec2d385af0c7619f423486690b5a07cc11883270ab216ca193c0e1064e059c37e85671f250c9e3728e75193908c62318171094a017c15184990dca15d4199839b1cea220447f84c10a9e0f1cadb91d083e711a407085a70b5e129409d80430dca18ec34285ad23c24a7c199821500be0a8c1fe81f3093208c426084e701121b9473a8735121e178c435812f0b7603347ca42318932169c2d784a500be0a8c37285ad1cea220447f41f38b4e1b942bd951d2a72365a09dc5ad046213342d385af094a1b9431d86850cfa15dc2b983390276523c0f98327095e08bc366834f1c020b1c1cd929f00bd07ce0f9833909a21334a469449071a0dfcb198ddb08f908c62d385af094a01c4372863b0d0a11a42d6855d0be646ec5608d791a96033408b87a910ee205c3548d29259e4784191823126e517ce8dd8c9c8abb169c73a44a5859e007a1a4d0a11fda3e4484c908b1176429a15dc0ed094909f62ae82bb17521c3c5cd827d159217cc3378349214519be15d8ba9127e2e9c13e8ac90bba26aa2f9c27d159205c420381b286930da44d542bb857621140bd8b7a857724fc5d3870f17361d9c13e8ac9010a29cc2f982bb0d4e2e7a15dc27d15920214539870f1736090449f8ba72b0a20643d585f3135220543ee834916f64f4413d866f05750d2613e8ac9010a29cc2f9870f173624fc5d3876726260834120958510321eac4d488150ffa4a845cb86e50bb22104399834904f64f4249fc93f16f609f4a868ac8927f21143878b9b0be609f4564808514e61da43538463173d21163878b9b04fa2b241ad8b97108a0da45d448458d865924673470f84fa2b2497c8b9d04fa1c3c56447ef80e206ca2f9c27d159201c40d9855d04fa05c4564455d974209f4564808514e6090c27c84ef17522e8c36088bf031a22e41ef8b9f01de15745d5893f2a9a193caa88ba68abb1b04a13427d89fa2ea40bd855d174e09f45d5875b047e2dec2f98b9b108a206443c8a4b173917ce2ae8ba704fa2eac2f98985173917ce13e8bab12fa2e722aec4fd175213d49198ba288ab26042f986e684fb1fbc5bd8455129a13f427a8ba917461dac49c86c10aba08bc5cb83ad008e09f45ca47ef89fa13d45d48ba30c021fba4d4d15d172921161b383b28c9305ec4c444558e9211545d386492aa22ea222ac66908aa19263248845173e02144d48a729337303c40c87ab109e4d6c08c4455975219244228455173d21163a493c5135919264cd8ac888ab266c564808514e603bc5d387650c9226c495185d90cee2114453884f08aa10d45ce49b193362b240428a730c923af42ec92a2933713f44d88ba7175213ec5d0823f09ea266c5d149b189fa52c45d449ad974613ccabd8ba89353090c07784fd13522b224d5d50d16f526a63b086490e9213cc27c8ba3174248e49cf848307be2e9472985291739266e5ce87650c921d242f38bab1bf228d42ec8ba50cee4ba4108498d82f6007a387c70f010a26141ca8baa8e1f2e9c34e870e9313017c00f49858a761d6c53982430ac221cc4579559070e2e624bec75b0a7611a40428ba7159218ac11f92190ac1021e042808700bd23361d383ab11990b7e30482de92e309146eb426fa0463e4483c8f3904dd259e25e831e92cb0dac64148e38bee5622274d16f09d2238ca5a4141a4ae49640a081b092bf0afc16182ae825b00c409649578cfa276a48fc91f1e7d12be26884af09991bf67d08f6b1f3a3e4c36b8a550f9d179657386310bc91ab6956812901fe1ab20c9c6fd032525560429464929f03f451e4125824a022248fc1a11ff101f603e92511be1244624181148e0b1d843824905810a1ee2452cfa1087a42ca382c76519511aae44e8904878f0e6c1e385548d4357eca0745e58c5e34da2c4c4bf25850a865e18d6d0541160eafc8d5f0c5a356a28ac08508d23f3404284690d55093620b81a112a904062cd859321a1026e51f8704813313742e886970d9d021604c8085013607f40d940998132026c00f4099813209340428469234a03ec07e8515080208044f985892b0e040460b451581324c5a126c09b010a05a42328085114a09340d7931701b228e42c1857b25861a8223bc1872c7d041e28a8338810b026c042824d020d021604d8084836b17945ff4085a85e007c0d9824d010a02440da804908ee062c91789df0abe) (ReplayFast.packedGroup 6 0x15fc8af829e809b04d47f785750b2212c402685af1ff604b445888271de23a741e78eeb1e2623d421c8ff31fee527c1fe8ff500163fc2096c04d0dae04d47f784b10b2204b2026c1351fde12c47f0804d0e963c4a09ac5b11ffa1b5c7f083f508063fc478985bb056901360268fe1007e0f2c8dd888910521f541388fec809b0f2c2ca809d0dae46ec1fe8ff1025a16ec2ca88ab116222b48cb8827111a3a742ef804d230d04b6a2f83311fd501ee1fa90b68003188409a82670002447485f842f086e00047de81350b3e100c1fa8f0d1f8a016c0968fae809b19a43714001a17e10bc85790d1080604dc25a81350076055c1fa8179009a21ec3e987d10f6a1e6444e8001076a1b6c115810f1e9606841b040018e1200047ac84bf04061562000c4b510f61f4c3da81a100021e6401d807b021e4aa2115d2a902ad013609b83f502f212d40ab804d0c5e4aa42348085123e431425f8b6282f304d40bc84d5216d05e625a859f02661a44250847f10f6214c31888ab093d04de0ab8ff9009b013409b4157a17e10cc8644135a17e10bc219813522364154761840309323d6c89e9227066e0cc42cd866f02f6406c8739103005e06840ab86db2c2d055e09886931da504d685f842f215e04d42018f3e826b42fc21784370ea2013409a8137898a07940ff8137045605e209ad0bf085e10dc3a881571fc604d41988ffe826b0fd4809805b1822406426a8ec3093216c412f8ffd0b3637d402690bf026a119c68683e31fce2154455917d07ca1034056825d0da2517a056d2110159097685f86070b36097460890190d220efc1fa90131d86126468688570ae216d426a813507c622ac02684e50cf611a40428d810c56127a33dcdf503f513962d8825f043a1cf46be86db200902b6272916f105a139c4b687390e8202b405782150cf61c920abc8150b62055c1fa904c82af20542d8815720a612fc0388f1d20ae12d40d986e506fe2d920abd057096a055a40ac42f086e1d441fa804d0b1200bc40a9129225606842cd8e310db643d240ac04d0b124b0c24c90c502af04cc01781a109aa392c0ab47519eee45a4761840318224b241fa84991e1a3f447b38fc51fba04cc26a83e30f5e45d224fc49f2b5904e60d08750826f04e409b8db0845707fc11544a18fa222743e9803b0d22128437e45158a2a0214234942090031a0c372474d92561d3231ac59d0c691ff60198e188fcb14d441a4055842a01523eec1052a9504362f688fa80cb019408646e188d21b8233cc469002a09ec023876d1b95187614f857f04c215cc33c8298848b0914a9980850c39073e00881ce85c7164c171461f8546187a090c261024105fe124817e88df047c237467b9c8219ea1e8c1e507a1015611280548f432b840428a7e8ea312cc2ce91e305e51d363618a008e8f082c97d473f80d209f4a348a7e8b4f169c39a86010e7e1a0ca7991d304f21a0c04f83fb08d60244230473f8e6a021430082788e6b101c00f470f848e291a379c5ad1ba1141608d92670a0917de2fb86e48dc7112c23546e1805638aa338c04b0b56257c072412d834a0ac409645998e4e163c26384d10eda1a0c38e8337058e09ec1f480471c6619f42c6458f8b1e0cdc461458f8c7618e43b6868308d2005433e8403059a163c39384ca8b1f09ec023858d0b1e1c741f4456588d20a0a253cdd9094e39aa257c21f042e0812220d29506a510b6a5a8aec81e310e407842778ae609dc8f243ada5de33021a1c3430a7619c21d4c86b095e110206ec1e501b908ae04280e083cb08ac1d4808522e6079472f8da7066e381c6c68cb48753079419b8e0704563374a418e5f125a2da473d8c431cee399c25889168457079472f822b066e381c73d8e6f096e0c7c21692fd1ccd08ae15181e51b12011c3a3873f07561d3462192c10e521b8c73d8e591cde39dc72d833d0e1a1b6c67e41e5845602140f2816904570ea44c441e583ca1d4411595cd0b910ea6201804704f6100416641e58aca0794023827b066e0b1a0f2c7510e7e159434480bf258207943a8873f0d121884234804707520eac3a683ad074e1b84a598c1f12323034614824101da396c3f281ee8acb1a0c2ff8e7b2bc6381c2348e770802397c6c4803f1cb21a4c06a8ec91cdd14868158f9b05f2432a190c6f306424ef20acc03d02b248a41eb43258dca101ca8242f1809a4142164c529064906d68a881b482ef100484c849908020fec04e810f02ee0b2400f8f3521360a8c9a742918546007a0bbc1771b8509be28e8395013a05dc3728465059e0cdc310808508d20a5c73a8b4716ea1c045af41778e46027428e8177058a0cdc20081c282ef11a416a85a704c2172c2c78611119609ec02389fd045e1c9c234839507320e3c2b2826f0d861b3493e82bf05220ce40bb852108021662137c5a70b961ecc130858f013a09bc150c601003d09be943861104f6011c13085a7010a11a4087927d05e20a8c19c964702ee0a84a5a8019282220b40678e8b0fbe09ba2b2c5cb0b4e0ccc13285648e17454c04443058c220c121a6c26102860d3444180288e0f0a7c2bf8a868e03193c9c146fd8d22298237bc60f12191af616585cb133d1aae8bb8707104919bea868ec28c4b16a4ae845f38b4600c415891b28bc70a9477345e1834a02022bdc1a1130d15a66cf8bb70f9a)) (q (ReplayFast.packedGroup 6 0x4a543948011015602bc05892e502ce52d426f919d03f6129426894e904ee2542394c3fd07f611a406f93fd003d019e23183fb07fa11a400a82af0e52019c9a04729a52a0cdc05580af25ca0b3c69847259c661ca2383c59917b51c0e0158a2c8df3131439442f5a1a60bd484146e391be237235dd0992046429c4b38fec8d5b58941dd46a5896244ca125c44f2b0e092a34cc3e923c9022e04593808d2b0d3c2e9829f003610aa33fcb4109ea13f4697467b9ff612e486546678cce297c8124667807e00ec7f741af82d2391c12381af040a087c045434783160d1a330ce75191d185627d87a081bb021406e460d819a09f22efc421258517362cb83d483db07b493245b58cfa53ca2d5c6d90b37168474e9245104215ac8c1458d86e248cc13c4495a0da10f47bf445b880e089a222c095011a27cc449426d9d52278c136443188020fe2189d039087a40f2150c00f00322382049c24129c9022e04280150126022c1a34113831a4e348f54103831a091c1a3810323d503d607a81130413101c15041138dca03d607a8cbb0412044c34e8b1681eb03d404d8aa304820c4c66992c510321eac6608e2d0a7a14a42798baf199e33340e4849501ce1df4630435f82d2579a189c20919a6026c1898b1706d632ec00b839501c204ec191961286273304669831319760da41af8c0b1962027c87c81a7175d0c4e34e820999a60c4c65d820906d60da41af8b17181632c404f90f908622eba104c0f51982066c66883131976026c55189c3102e228c40c88470f5631841208cd32b22033431783ad0412192c08c8673092203ac074800700fe1e4c3cd88371052248c22484450a521062218c1a719810c4e07a8cd108620e5466a951919a6302c2ee809b15460c4cabe4431849e334c04f91eb09e63332104c09b15461a9463041ad8bb2089a04dc09d0136007a0c0c08508d24f0c494862f04f1050e151817e8137116c10481810286026a0bfc3092131026e1d7808508d202742329533131a4f0c494809b04f1050e07f808504920e3404e8465234a0364a5d828b051a05fc6d281c50862050c19c8ec3035a1c7a22dcc61198211a46688209010a2c5c11e8a3f08ca3322117c22f0df612fa219c759131d08260c0845b08662fb4042820908ca13b42c68d1e8b2318b4975458d88d2349c3278d2b010a171411f85e71a25116e04284fd0b890c4e3158cc0861b03fc14592a703a6588c189880f013a16ac18644339a5206e466941918d82199491883eb233e064421981d0846f116c49442359346405c7fe40ad84fa08dc11a8a92808f011c056457d808e2a1a2b8c0470e0d0d36023834c8ab7011c2ad40b3808e02ca208c0470821157e02389568a5b011c3564501808e157a0fdc04703f507c602381f080ab011c02a41d5808e07520f6c04703d9050e023814289db011c690417f808e05fa272c04712b112ee02384ba89ab011c30a44bf808e34b225ac04713b512a60238914894f011c4b744a1808e267224fc047132d125602388ea88ff011c46a447d808e1d3a233c0470df1113e023860c8867011c24a4431808e1aea215c0470d310fb602385cc87cb011c2c643e3808e462a1e7c047089d0d86023842a8653011c9214073808e01ca117c047045d08b6023822c8453027493d41f5837a14b20f5c403003d019e02381eb02c607d4033416d8a7e08e49f491ef2601000e6f9928d06520214b0d898d0dca08a471a806303161b0c00a942700061e9c74c957b02da06ac1b08502875b090432780ef1336270a1d5cea9266a0c421d3cb3b00ee30821c0c2ab19210dbe015864486c3011c0598c4c868f011c12388c8867b1a744c442b59b3a06ca156c18b00050aae29f8e2c8553011c28083e905990a0639486fb08f909c60768a32844f089c154404d809a3fe2113c2a3244e0cdc19882198546086402f819b0cc222d2026c04d1ff9088602388d28433086433382b7055641aa10ccf211e7e0ab43334167a96a45bc94a413b82ce04ec13e41e5874a13b20d6c2bf23f505be0b7836f164e0d7c2e2416f87022d920a7c70311e22d7a023ce5b0442053c739946303ca011c0d68dd8808f08840a78e73080a3644a318e7b008e0eac19a816f1cb21b6c0d2833d165506b673d86db029e39cca3181490756089c1108405043206b46c8819f008e2cac19e83311cb10796023827b080a0b140b788cc829f17641408e5903ca3764a478e6b008e0ab42de8e7b0db21a44254814e83cb011c13d83ab074e079419a82c7100609c2140c047051239ea110c0471cbe088472d82811b1236cc72c81e51bb2097c73d42819cf60a0472f80391cb608842cb8047051219fc72c8891291e0cd441384a707a90a0672f8039017e08840238e5b055a381c4018e3b0f9a223472a4221856a39cc72f8dd9007a08841a38db31b120a04a418e591c7e39ec71a8a251cb6168425e947d290a36421a3ce5f017e30ec341834684430ad472f8d8904410c1e2ce82f707da36fa15ace7303ca36cc15a8e770d060c1c1a3ce5f087610c47378e670e4e1fb2183c1e51cbe0cdc7038c4310061a5215ace5f066e381c62181e50a9636ca138d45d03dd097e25e858684bb00bc2be422b860a118c71140a1813a028203ec05b00f905e63f2834682af34046a68d49075a321a09bc651060d04d61fe801e825b) (q (ReplayFast.packedGroup 6 0x4efca5f868122a62d2c5a88b31162a09ec37a8d66821b2cec962881910f21da42348a650482172c4358279021a158449b85250686120c1f785a707b2131a086c5cb10d62cec49b8e2d0a4a043432d855f1c0504362c785cb10d609e43b689370d121db406784b50b3218ec31c810d094e007c114964a8bdb14949d845cb8dca163e2fd8b3b0bfe24dc75485ed0bea38b443582790a4a1a0c2d3876d0b1d169e1a185a7282d163e2fa85ed11650e0e1c1858e8b7f10041a9458f8e960d4a1c1c5ff06a7100c2508e7506a606cc2df435388060cdc2508e75059e234461b40cf8806007c25082650cd21e8c1fa8401080616b45ae83831d86014c383858f078654341a980cf0b96011c43545cb909621aa067c40304ca2d74761950d094210040678e750b7f0a5c5aa44a188021b9221dcb5316961c0459d44338c5610ca1b0c5bf01c10d4e27887b285b7165c250423188d208c2093c469024d07761a98dd51e3600b47b741238ab6367201bc1231f7600dc8224123807e2732043c65f0cb619746fd952a801f00640078123010e4d9c1b040f7850a3e4453480f721420cdc7f681dd05b6099484c843b0c860e642ea42db94d203dc19b8fed050a1a0c85190a70662422c1a482db0b5f100c79a42859f2229a43938dc3214603dc83c85af066e02943228fed0c0a184401a909d077e16bc19b8fed214e1654198908b0be20b6c4558f35050a2db483145c598fe11a454945a98bfe1b1a2d3c6ff1ca1168e3b1875f18fd167e21c8f408ad3167c2b4450f8a1e3bc204cc74901321182298c9452959143e414879b0ff912ee04e926e89371264a6c92690935128672693b50b990b56065860c828f194462e4143810a11a416a87de80cf019c204401b803614c48118401028e006c0a195a487ef167c8774147893212841fb84bb028e3d7c79d44bb803614c419c43f7803614c47f685a907ed128624c801b2b4a0a8c298801308620ce40a3929d1e750fde7538147067105fe20083f7054612ec250817e87ef0fdc4c444bb857e1392160c2c100bd05fe8118e8102fd12861fb84a10452007a250c2bf0546408c2009099061212c485343f78b96066ca5e82a3057e0b0479a9023214e00c42d191b30fa61e644138ef121320fdc207909a883706349bf43638ed6271a182d47b18c508160b1820485931a64113427781ae275425d426f859230cc29d8c52827f595c20d4127805616d409f83fb0dca09dc1328643027e049c01586410c2246b4745826e85ab1ba430583170c7a20ea093c3fb013a007c232812707320e0c252871f296a012c0cb84a084df119432183950732021431085d512e23d4c10d8ef90a1e250209fc64304de46b4132809d081200ac32086110c8602142d3813f0732547c745413f813a09942048643235a0c1400f8601005616d416a8ac5027e0b12182c643010a188419b83990386536404d829715aa171477c8b6284cb190c1328ec304de190c20086e507ea100c182846b233e0d8a132c403107104fe1c784a90e460ce41328db9291a1b3c09f84e68b1708243724363803e0e6425283372bce39d414b863715b901b603683630b151d2e202801e8de717ec363c77110024aaa282c2430a0917ae076811b25ce510a2e8cdf300bd162e5458ab506b62aaa220d5e51b7d0a0e141864287870c142c786f287470f0ca364355a8e214b214dc2a30bf617ac955829b044d0d4e01c8033007e3bf21a7c2a31be6262211dc24104762bfa0a7c74b065626240a78399002e1d440e9834f059a09eca61846905d62c346568c8118c608ec3ae8791102247c4945846319290d3e23482eb03a601c4a618b0d195a3204631823b0eba0e8c3c8432b8e96530c4c4874b029e1d441a982cf11de0b3c04b82c708d200541a78a0106aa0cac0108acd02ea230c700434f869e0d562c5833886a726243a5814f002e1d441aa8331233a1e8415e835327c21b1c2018e0115990fce8ce83f30ba211023d0c1d308d228ec5368b47163a2d543b480cd1ded0d563a8814f02ea0cd48ce8acc829f0e6400b875106aa11a44818787029e182a1aac76906a9053e231814f01de0e643ef80cd274a1ea443b85610a764d94484477da71a02223a8c6e50e9717fc4c446e98dd22c4465740c3aaa6030a394ccc71abe4a2c8f986a88e33045427889508bab17545e884f30e31175638c87290baa13f456947298e522b4c3a591ec8e5313f438ccbd70c922f5c38c8bd50ea22ef43948bd1010a29dc76c84ef0a4a2f3c37294e702e2368a3a8cdf317ad1c665eb85fb0dca2f5a2eacbbd0baa2ef438c84f929ce2f3a3a7c6730c4249e23a5c08d013e1d2c1fe80e287ff093c1ff95d68e97027c22d8b848bab027c5c285d506d21c665eb92330e9517560428a77011a027c038818d0baa2f3445c93c507d62f5c3a480e3010a29dc12085d5179a1da41d988190f56063438c881d09f2039c5d68bcf08c2013c1ac8e108e972f54394c18d010a29dc45f83df0e5222e45e647298ece387c428881b2a1d175612080ef0d4e48ac404872d0f4a2f5c424939b117d0ee68588b332155084e10983b889cb38d400f44df9a8a13e42778d5084ef1b8498741fb849e4c1201dc6d7007620c442f87d10ad622746e241678c3a089a058c49909ca431a033c06708c60fd41fd83fd08d2005415785d5252e) (ReplayFast.packedGroup 6 0x11a431c876d0c761cfc07086830b6a37044ca82ed1f21009656380250df613d45c584830a3e3914232890a804b2e3c3108ac714e21cfc9d087ff170e2df401284f5171500962418e6907d650a401241338a4a2e3429e8b890266072424185ee839304cc0e4927926ba17ba0e4ce45253208ac263413392961bec3b58ed10266391426384e12b9616b450c8463049504ce37d8ed1010a18843b58a710912509c35f87250e7e2e3c9d087ff170e2df40858702824315dc2c2857f28460482006c525001a4ec45fc400d872a003208bc75b0e8e4fd2006c27d18124fa443987bb001a29fc5fd8453070e2fda006c00d04fa08e42348c05022e30240dc8bf30ca23a8208bc54717fe043c30a400d84fa08e46018555001a29fc2348c0517f6084443e881b072a4c645fc400d8aa2043c2aa827d180606f42928bfb0e7e0384006872b0ed21d843b28bf904d2301408b91dd10da1f04a234117837a102c2068bfd0cba10ec27f877701ce03b44198bf2801b2fec24c810f180606f411c897512f214940f0856110ea21c4439887710ba219442187a90232045c9d280e7041a03ac07680e9000e2ff45f986650392102c8cf81f908920864099800d1052248cabe8463180908661ef821883f30f7c205852503f20866284872f09b60fac60041f98c4205245fd897512f204cc23180710b9209341e241c984721584439884310e221940de81e10932141c2218447026616743bc41678546059a0dac16902f106c6aa9846a827b008409e410796ba007a058c39301620e3451782470392027c9828107064a0ce42be85710d6e061e11381419cea09a2083c165048e0724058809f03f205e41c68141040628bc0428015020628bc419847703624c14042801503360ce41be84930afa28242bb83dd020e105434181b4828328bc9828571067102c60fc824703924c140eb8085002a066caf381b3145e040c91380e509ca495494485770dca05040588393073224c413f8fed193213640aa823321e243ac87690ef20e61ebc31483c10d2209647514179810a005412381c903f24c141c9870f073206cc04f8179244e139472483312512536410c886282f306cc04f8085002a091c0e481f907321c3c1c9838d260a05e41128187031a289c19c87f90ae2132c11a845b10c505e6042801503f2091c0e4817883f302540d941c9810a0054150417984421c3a0acc1c90835037e32f878281571da469c404b88d203843388545009611a482884e9066e02ac0a7833102b102ae234804b01be02ac00a82d9038a07e433885450d12091c0bc857f0aee1c54ab191f882f3012c234801505b2037c0558347048e07141f186710a8a51cc1c68db7072641440b284e9066e0cbc0ac839904064c9c24d8497099e05e41e4893282b3075c84c909d214a3fb4845826b085e04c474081588a8b0e640b2804b08d2005434292c109e22f6c3eb82d901be113c0e280ab0a8a091c1f183470d9d151696082a309d219c419b814f2132428c7f6803d1d02429c73a859a8a1742bc7f790b320ca161c84644e9a44e0a8c234833709d107e6234833703f2489c15184e987ea100c33780e11d86053c0eb849905af3fb484d8f3504bb016c12e41f9809611a432e87430e7619c416b816520a24aa499381f9066e4aa4a6c91e11cea134464e8d711aca34a45608a411a95114620681bd09d24f2c285872d10d2213422844e98e561cc4a719620890f00cc01f8f1885eb0bd4818445788ae2d721c2c7390d290c1e21e830686171d7c24340558d2e0152130c57f0615073e13083848047008c0e744d78b2e39fa25ac4e909cd1276336866a890b090c75844578de617f222ac4bd0d5510ee49584548173135405c41db8bee076a20ac49d218e09fc7f690991bc2427a1c5c53f0ba90d0e16a8a9f01a229ea136c583191d036e06d894084d3301c134826d0a8a31645c8834318aa11a4545837b882a4fa4105838b10e50d0e1368c5904d22e449fd8c3684db09a45c88c370a7a4ec41ca8c2884d309b4614839904d23162136cc37180e0e241cb8c1f18b21bc43ad86310a76512c462887904da2a2c0428af5047e0432136c243265d09a632a8c3683eb14ec67d410d8eb65592061c1f5096a2cec03a80c3096a0432061c26905a212d459d839f01862d4c0fa8b570eb214941a18537169a09b4225864f0f124c9c242931d0dd6120c5988b4f28062064408884f100a22141bd84d70416115a136c1f516ae030c5a9826d01862d2c2328a6503ea2d5c1a1852504d212d459d8b530eb2500ca968813102e1cc445788a30e2219cc36b85d916aa48f474a932684d312d44b88b3b01862d4c21d9403102e228c3298b4b1282194413444b5960207d45ab80c316a612d453293090726175225ac1b903ea2d5c0618b5316022c5497783871661129e11c853f0c5a1644398965a887707d45ab80c316a609b63168b0084d34b8c58a41f58b162c040618b53072a2cec3b3897104da29941cc85d52632292406488951032082c0fa852510d609e43df8b5103be120c134426d8b162d540618b53072a2cec3b383990baa4c6440c887909f22d3443584650876588431085c116a108a62768370821b4ec459d40c3818611a45328395002e2c045ab85d501924fdc2318b4a81872cec2c78769021a163413686e516aa1f7c43586d50186))))) (q (q (q (ReplayFast.packedGroup 6 0x4ec469340f98eb614ec4a4409b82b203e40ab80f301360e646bb86a108ca1d6c29d8d630cae083c1c48d0881f303e4693815702a203ca07ccd2702ae026c04286cb02b2119409980f91ac5055e0428b63035a055c693836706d606d40bd8d7482af05645ee80f301360e546bb86a102ae0e1c68441ad835a349c0428bed278506b60428b6b035a02145b1877b09da13f46ba41ad97ba0aac6bb415785a62e043f482fc82a3054409fc3991aed04ce5b1836b1aea08f41c683991a1235dc169937b102247c4402830306ee09ec18e895a824316f48aa40f3990e286c0798d49026617542538d4d0242021406182291c4104860908133812605ec13c84df013e0512079c0f302660e4c6898469156e024c2ff839908c635345268d3b0eba1494077933f017e06bc13c95c706e104ce234812181e6038409d8f9081e703cc68981211a921a742c6412181e6344c6438121010a2adc94f876f1a9a4b5c1c98322824303cc6898c8702422adc0998d4b2b1e0e546a6832325ad04ce0798d1302422adc0618669190e024c1b28ced27920e1c07a8d0102ae4d4c1cb85d482432fb413c40f38126048455b8469010a026c6a480c30ca208f41ae836b19da352c36186011bf203ca090cc87021e04846a4813f0baa04ec099824101261da4a018a491032579c10587bf0292077a09fc09306be04ce04980c306ba0dac67688f31a9504861d78c87012619a409985d50242030c1cc835d19da0e340ab868106e10486049809f064a05a4123812082671d9c120809326524c640648a491032082c3df81df0292067caf380c28243466c49940f3827e250205bc52524f24f12049cc2f0126048407980851be62adc689824102661da413d81ad1016176405b41ad86b6000c67640f38186017c0908c2f01e6344c1b38f3481e703cc1ca8d4c81e7024c5f6858d01e5048603881208267021455b8227035a586c2fd8ced1a9246644c580f48243263404940b78dca024e0908469156e352c61784631a761d8407780b7080e024c2348ab70486352c2318d3b24561ea413c88170d3a582468940b7985e089c05b806307fa017c07184de816f30bc0908469156e118c69d80ef1a961d84099809380ee030c34e8d13016e024c26f818d270204ea099cd4b0ec2118c69d8469156e3cfc13c86dd0d3a1a9c68941219a9635243af8e5d185e09e40428ab708d6090c0908d13016e38b44e1813309be149440b93c5114612443a78cf8824309e494f823504f2021409080f30ede353211ac4690eda1dd46898ab7048230bc6a59609103221e439c87550ac2137c13c8323031a4e340a2c1692ba9048639c8d13016e021455b8d491cba3b1469d93c509bd03ce55b8c2f0e1235240a28d4b024203d43f5830b01da33b4453889f0f5647c44638137018609ec12780f2828b2adc6178d491be6174406180770c8604fc7a041219a9611ac27e810b27a2030c12784df1cd206c40909275031a0f8ca3a84ff24be4e040a24233984a0e6a115c22704d105563db84b302a9088625c815484330f2407883b8836b06d462b875b0a3a2a241218159186a064c012810d042221cc43e8b8f115e206c354944b184e0e2460e42118a7e0dea0dac211184e0e645c79403036a2062108c2190a3a2a2461a8159019a00941cb821084330e5429293b1184d06d628e8a89186a009452840b7985e0da46a5408b82de09fc04f816f13be02dc0b7827f013e022ca188b5d04fd022e0b7808512d609fc04581b506be0d420dac7670482032498c932914922064038820b0f7e55740ef408b82de02144b58d29016e022c1a889330c5e14f436e957c8117022c07a83990ca206d449d408b873224ec04581b5816e18b40b7808512d64c244748bc10a4a06d2045c0b7127634a40b7808512d609fc3278d1f02164c245e0808b031a13cc692421181c23e6a0fcc003003e02340fc92a3062a1e9c30e41f9803e000c49e957b062907869b686e504d105660ac8219161505660f08c9b02b213bc65041e182e207e412781e11952000c3b9838703661b94abd8477085638d44a341f998fe17b40b88159194213cc65481b309a207a620286e483c353c40acc15903c2326c0fc827d0422509c0f442118a72056436686c118da32a4246821083f30e640ac41e182b20e6410c8b0b02b2021454e827d0442151c6538c8d03c206f40fc86c10e0a5454b10814910ee1ea43f7848083f309f410c8b0b010a2a740ac8221191a151c65381f90486063427583df08a24f14649422184fa07e410c8b0b010a2a7407081e11f3507e60ac839903f1056610c8b0b19560884292853f0a6e14ac13e8c9b02b2329a110c23319360884115423383d2086458583ff04574ec463f422184322c2c127965e8433066c92086e5033618044c44211872a31fa0fcd50904f9078616a80c9191907265ba89ff16190626afc826c827f1a8464f862b190d04ce1b485dd0a5e0ecc39986de804b00941cc96570a7604cc012852504de0e4c09f8c57031205d46b08483099506260ac8c4f09e60594134413f827e2bdc0ac8c4f09e60c94134413f951a066c4bd819b1856358424193bf0d820624a7e83ad187d04ce0128085027e09bc29d899115ee13f46b08269090639441f7873711c61bfa012c8990a4a14f45c68b890df604cc0128ed12c71009637d894b004a) (ReplayFast.packedGroup 6 0x6e4042846901b6077c5bb40db837209441db80db09fa336c32887d91abd036e12883b702fd034e030801b010a09f40698c09161e03ec6418251076e036a07dc085161e0d9c716853d1921034e069801b04fa4fa443e881b13060e1c63c827d27d221f440d8983047211a40ac85e70c9e055a069c061003609f49f4887d1036260c43b88a308d205643b280fb27f60e6c12880d281f711a40ac8bf718e609441db81b918ee0c2c62d4061803611a4030825128360edc1c3875502c6056413e80fb27f631d4069d3e910e622bc3dd8871100a21e429f8239013a043c1d084cd101a05b437881bb2506504c05f80a5247600d4098812901a6039c3ce878b23221fd416e8daf068a07920b1c061013a09441c381b906aa0edc00d808502c6070456f8bb103322eea0e0c251076e06e41c3817f03be070465b86510fb2341a0efc085163e19443ec80c2838353240ccc2d3013a3c9c0d2907882ff02142348d8509fa2dda0b1c08508d203f40bf8adb02c62cda0bfc469047e05fc5dc86f1265e17520bfc09d08d2058c0bf80d10c62190ca308ebb029225820b1c163099905fe2348d0282c74fa443987bb0a7e528417b880c81fb02142538199047e03f439881f50ba903f611f84fd27c6164207dc0852521036e27e8cac80c3006c03080fb01fa0214a9980db02c61c040d384651a85058e00d80852a66018407d80fd01b6027456f84fd131a2fc206dc1630baa14ec06d41638a7e036a07ec469137a0214a9985170ac24bac43987310c9e22bc07e811f0382055e2328c7a823f11945df40fd88ca348a07dc061054611a40ac801b010a03645e38d37168a4fa429f88731a321eec3f3884301a2112417f81e70611036606c93b10a7e03c629d85d481b311a40784061803611a4030815901ae0364078cbef034e357206cc46902b218c41c593b081af11a42f2406181ae006c13e80610c5614fc143406184da119400d827d08d226f403080852a66011c04e8c651922325c27e853d284a595430092b481af11a413684fd02f6160a03cc08508d22b6c2ab8b4480c30c3400d8047010a11a4136807902b209f408f806080f311a4136809d09fa26342c14061a13205fc1c08c788037021400d8399063a02741c9897f00c201e407880d901ae03f40ab80fb02e6432a07dc01b072602141cc897f00c203c406c80d702ae027418e80790492077c57d860b01f6275c0b1847d0ead077e06b80d9073225fc04e89d5093e275c4b0415788d205640428399063a09b40c9811f0e9a1ee4a12862b12c9047e0ab836c81fb035c06c811f08d20564042839903fe07c432389d506da03f413681578c560d5a07ec085073225fc18e81d7013a03ec5838f411ff613bc0ab40fb813a2582078c09d063a02141cc897f00c201e42348159072609248d2912501fe03ec07e82050a4a0a1c9d88aff18ba1e346414079aa1625da030c01b07320c7412481d7008e027403c838d0a5a454490f8337065a43740cf80f100c2055a078c515069605546454079803603c403c4157821e1fda078c047013a02140ab838d03fa080c92589610432030a03cc0d9023e006c18e824903ae011c04e8085021e055c7a090b103fa4d5c1018ffb12c219ec86580c302aa0884078802510521ec430b950b12461e549878277219e01e428082bf20d9055e1cc809d08d209b427d8a3b02ea1a82095c5a121a5006e00d812b02ae03da095c157025505fe31584391c5a320a0abc39904624294136809d1e6a07f40b5412b87260e6400d8047013a02140938d9303ae13ec0ab81a11fda05d40798e1b0a4a0ef200dc249013a09741cc812b0dc20c7404e846901fe469485280d703260c3400d844d2c45006e06c8263049205fc237828d003608b2095c6e104c609240eb8047013a077c166835101fe3bec14690a5213211bc6d2859d1fda04ac1e78f3b1b290d46124809d04bb0e341aa41df8dc20c741cc81df2149055e7a68f4902ae3c120efc469032501f619c944914160df2023c09d021e100409383f5008e077c151936d04ba441c7a690f7221216541d1807d21fe00bc0188fed207a130c761425d813a077c20082cf1d861264023809d0546049c08790d3219e3d0412e85e083bf489c02381270802027457281e0808f0214234831d0942011c0da94c50c5e2552023c4a1008e0496234826d09fa0622023c09d08020fd409283952af2176c25082cf0b7e0b341cc8ec300a616c40ef8421008e304473a861b21410496250808508d2049218ec2a30a390c566c18b6e85430a84494404789ce011c956423d92220c8a0fbcd19198a34fc6ad823d03ed0c4e3b385a319010c0e000913485fb3cd484c8a53214908b64dc81c504590bb61678268804f360433f80270a810b6605293b905b90a860418b2084ff187c218426d810a1454061426b9d02426485185c72135097636c877e84b30c4c7b6415d8ca20572126c25d1fd9092e56d8b770f962c6a120c62b0a7655f211ac65101da14120b5c1a11fd9042e085816a8453414410c420fa4163f820efc08508d2182c317883a82af14cc794413f8b4a0fda099d4090d75045e9fc80f2813703cc09f8bdd0a7a04cc09f8bdd01362afc1ca81171aed04fe09f815701362afc12183af0e12349c0798d77021a398c43e41ad848625220abc3931a4d05460c688b88267)) (q (ReplayFast.packedGroup 6 0x91c0b4838d00c6027c096847701624c141979289128d01568a890dd065a0cc4558805504be12541c84055a12a3e3c17b907680a7132425180f2807f004400c80a08073008c32140379f22426401c80b88047118c0298403006e012c011803f072a0dbc19b861109a2536474580f2807f008c029803714860af4234804b080619f434180bf002a1b9401f808f00aa16642eb8337066216cc0b78348811f1a0c37280230056014c01b804b1486100c07d83bd01f90156521802b011e0dbc721860f039500fe029803714860af4341956280471c9c33e802b0d0a119c3a08053006e290c15e80450096100c05f8469002a0dbc5ed84f11c86008c308803f002e015419b83311bb6192417786ce807f0dbc308802b1c8619f434284670e82100c01f814f1c86290c04781ca807f012c34182850dca328c330403788d200dc954803700a600fc4c480cf00562624341832708ae1c9c721867d0d0a119c3a080630a4a01c405f8469002a025c04e814f2c5e155471e81cd017a574c71380d6813b0a1474280890a063a1c256842c80ab1d042ac8e0b029e015414282a0807f00dc33e802b0d0a119c029868308d2005401186391b82027404f8db4804711a400a80530d3a008c33e802b0d0a119c3a0836f17b613c47218611017e11a400a8095011a28242ac962f0aaa0d6401481cd0bd228bc05e402380560e640b4836f1c8628bc3088023088900de02980370d0a017c01584030cfa02fc2348015012a023401f861112163a4c711855b06de37ac37d851f07ca070c247403f80be1a7401584030cfa1a0c2348015007e18e46e085651d16036c6da84a881b715941cc867d017e11a400a82270bae1cfc1888f90807f017c01584030cfa1a0c05f8469002a19a4278895101b6089c13790ad219240acb20803f01e23fdc06e8e8a81b713c4721805f01b64cca01bc037019f1a0c16386850cfa1844adb8e9306de1bec14988da806f014c22b8683058e033c04b809f00c60a8c0158403017e11a400a86691d1603f401b87190b3216cc07940fd81f60e643dc8e4301ed033e04b809f00c600ac20186850cfa1a0c23480150aca577c07086271b6e2f6c1b784f10a06005c0a781c5089e1fec4cc86cd039e0ea201bc03701f9014e00f80ff019e17fc2d682cf00963b0c37285992a1a0f0c72186450d0a113c0298f91213a03dc21a81112141014e23480150b5a17fc1678ec30b3213c437b8e430786543438386e500a6012c06780bf029e047c2c4855510961cf43698cd6823f39d444083431f3504468c48e75021f0a5c58640ff8d0602fc20440fd81e2432207dc1af029d03c685a88e72159036e3d391a081b328bc08140d78f0e1f7c30580d38156459a05fc683017e04d41fe82cd07ea25a205fc1350d0a19f405f84a9089e0ff4ac08644817f1a0cae3868508d200543a086c90d9a1b1426e84e30abe0dbc308861307fa0b3c1668337009612d41fa821f042e148c8f08a2b0a9e12ba05cd09b2146239c84c409d858e061a028c05103d206ca028c0510dca1014a738110810b00840088a2880f3154c6e74075a21243c421790fa80c3426479a90a5120e41e202ec0b90a31011e79e859f1e6d009e01983d48037006c28e401d9bd222f4782401b80c2049c03a801d07f618042ec801b01ae0174023809d08d2043c98780271d0e050c03c815904fa241429e80d280f306148528f3521320cdc09c8fec804f018402e8075261e007430085d90036021406b953308d2009a03ac4650f120b4400e83fb0c02176409380d700360214234807901b201d474380891b0217641518047010a18bc33988a10fce216c85880bf22961ac206cc0852a6611a4305883b062e1f7c29e809280f311943c4801d07f6049c06b82a300c20174023809d021e01e407f830d06324a1c811813f05f9035e1ca806080f3007416886010bb2119400d808508d254cc03c80d703024eec22f93c281af11943c4801d024e006c0238fab11f205da069ceb91c5a051a049c62f0b0101e60428469018607dc10d84fd1151007604e82cd0dca007203ac0c30436269c13c84fd27624efc30d401d803a011cac18465013a0cc48ce871e803b560c13a82a3008e027447e801b010a01841ca8465024e01743848047013a240459f878910b61f7c8518f3521320074853406181a601d403c8061037209441db801b070e03f2030c06108d206d403c81b904a20edc03a80d30036011c04e8085024e11944a780d7044e024c2728adb282e2dd412580c304720a9c9ca932f0816244c6c085550dd61ae44eb8dda81af06e4128808505324cac8f2855d0ae61af48fc92ac812708fc093806108d206d403c8251076e01d40698047013a021411384e5036e13ec27e8f53024a121c86992450d1e4cba03cc07501a6006c2348093094e4fa429f807910e64ec442188af01ae3464b2d871701a21bb4a30844909fa544a049c0852a6611a40498bc70baa179c327811e812703c49d8407580c2006c023808501b603ec049807515be2f2c1b38e2d0a4a13ec27a8be102522f9a049c46901b234da03ac01b01b6021404980751691024e06d80d300c2006c02384fb09ea1194049853d0fb24ec43278d22812734740498d5327621494094c23d098d03ee5c98c2b034e30e206dc0d304a20edc00d808501b62b7c27e8bf081b7) (q (ReplayFast.packedGroup 6 0x233c2de805900a503060288d19023e090c13893ad1a22004ca8280738056175428b82550a7209ac079826d1c1101461ef80c100e6047c68c80c107be037c11a85d90026051402840df82d21fba028c0511c1103061ef808581863464328811f0486086c6b584fb0d823a1c07993d519be134c61086011bf234741a0859118f101ce0cd8d190056047c03986d1010a14940dc8516810b194407687650486158451981ad1d7a23a49b8826480e7066c2ea811f01da0e9468c8765048627dc4fd8d1b1c1258b40c681b106b2337c68b82550fd658840de8a33035a21c43c5802d00b603040c183c480a71824052802d00fe0f143c9919110fe0c8416f40139a32004c038811f0426014c00a82190baa01cc2ea85250a72145c12a934b01e5014e0098a2f013e308468c8071023e090c09383fd00a608541238085233e118465c96012c0e337a042c5d5023e107412a807388f6032463c405387fa100c0938013145e084c04f8c21080e3464038811f04861f241f18cdf2c0e32e4332919f010a1f7420f925f0afe174c1d88e0900a60c946fc85548027004c04f80728027010c0d481ab00e2047c12180e71a2a0234231809f1a2230849c683fd24561b34273801301c61e9466f811d23e2356405980df1971039e20386e509e6346a039c1ab00e2308408f8d19080e01cc13786e51c1101ce0b485d500e6058407380f30a7228ca137c4071a3201c400a855b04de1b9468d426f823e090c2ee87bd046a34443438cb8837306e476841438a7a032c0a192fa84db0fac6e3424980962d720bec53f258e21cc45787bb10e2201443e875b0742512ca0981bb26021bc440680c10e261a4c0be82490f1603ac16c426b86c603ca132c59308f1098e2d4847e80bb135402e41c18cd20c4a0dbc169038104f601181b6821719940854013802604f2130c7490709097e01194ce84bb008c8da422b8046576a0fad3c10385079e01186888387008cb0c4141804651ca09fc729027d04b62bb81f482130bdc2204105874e047a063c4bd09b101b611585d5191e032409f402b804646b4050806d09a2049c08280230056190430885b5024e050409680c729d61182082c109020a079a0a0c02304ca00e4393895300d904b639a86af00da1b9401c814111a2089c165808d02e228bc09687230e3a070c1f4879f0d31094e3b7929e8287082c0d6406d804646b413285b304a6008c132806d235a0974151817b02860fec203813b04233e4c7c88fa11f2a3c0c2d081a500b6009c0198dc8828739d40a18bdf193a08440648f931f363e747d0853d01510976036801f1486101c3728e7502862f7c64e826901924ffc7c882b31f39094e1cc803883e7008c0f9405180a21022128c7710046278c14d424b8cd2049a124c3a501da1f0a11fc69d00bd08de127809f23d503661cc80b8802b005431f401b80360362118c01b1d6d08a600d822881af006c06b422f802a0ad2063c01b018d04f600a813c8363006c0d8422d80364dd2091c015024508ae00d834283db006c0f64221802a177a056c01b0159087e00a8346820700540814219802a111209dc01b0275085e00d873e840f00541564205802a3672100c01b082107fe00d8ec883fb006c48141f7803623da0fac01504c107c600d86e283b700540ed4065803601920f4c01508b9079e00a89c880d3006c03441e580360f420efc01b05d1073e00d82ea839b005421241cb802a20b20e2c01b12b9070600a88928373005449c411d802a04720dbc015143d06be00d92a88333006c1294187803629aa014c0150051060600d8a7e82ff006c54c417980362a820bbc01b14b905be00d8a9282db006c54f416380362a3a0abc01b152d051e00d8a6e8287006c560413f80362ae209cc01b153504d600d8a6c8267006c53a412f80362962094c01b14c5049e00d846a824b006c556411f80362aba088c01b1529005600d8014803b167400e40ff8c5e03ca07ec40706a503c674083c680ab29a402a921a816339d40588fed2132422c8e190a6816346ec28580f1007a02c47fe40f1844e03c47fc906b21a2201c84940f185b616ac83740e19cea1b9411540dd8d3e36a206dc87114ad03661a1806905aa03441b48a7481a71db4231822e819f008ca3982c8817f062c00b9380817b008ca1f40b980360382058cfe51ff20a247f5408ba18e022a050c02304c9027600d82f080db008c00d828280c7008c4d0401780da05942348063153e3ad4234806d02ca018c33480170b8a05a4123809d260a222a04ec1691c5a14940bc406380da05940318469002a118c20380a1013e02741138d9a814301b40b280630e1601b40b2801700e2182c05094990157090c9d5922a8143325427e8b0280db01b42348015013a0284234801500da02740318023044e0c9c195804b07fa100c19b90751cea09aa04ec169011a0362036c09d013e091c0b48165002e11a4038808f02f24c14292854d015638b403680d3062102ae70480ab22ce2482050c5ff00bd02760318165002e19fc04e8469025e21ac066832b1f210276234812f008221ac89b8db701be0e642a083f10629023e0b480b080c711a4011806309760b040a7943f16520b2c20183fd0142053c0118469011e0272050d37502ea20bc11b409d804604ca047c38d04024aa419c882f01123834743820680c7) (ReplayFast.packedGroup 6 0x15442d804f073e070c3aa804b054619a479a9099214a3e4484e83b3005a007446b82e31022207c2dc85b7106e2214377805080cf17fc02e82cc80c32d7402ec01700e2015400885a90bfe097c32f81f302820ff404b809f00ba0af40fa920f14521a6c245811501ae029202ec05d013e01c400885ff04be09f40f985a90f7214f402a82a3004607d406b83f880bb0ff423180550046244c060882e80ab00442d485ff04be07cc20188c300aa022c4618ec30932100c1fa82a303ae01840ba82d680ab19bc461401188c6004402a8b5d052a17fc05e814100960a8c01186691d12017420485b107063b0c24c8e750ac6223c44e806f00c2019c384876d0cf2097437c868b0c060a5c8a38add1f42032c09a406fa14a3e4421b909c80cf2204ada92c90c060a5c09a8add16f2332c9fa4061a6be053a02ec5ff017a3a24231801100aa0a5413d802307be0fd442d8e751a82331c0ad928a802301545ae82950bfe02f40a0846301a201741cc876d040212fc0088019016a23640308199069a0fccab4876d0046271a030c055052a01743b685ff028202f42318201003223645ae80672a1a55a202ec05516ba0184037805d0ee203442ff950d01170cdc14b8e75168e2b742ab8b7880c301743b880d108c601545ae829500c252d429880bf029e03ec35981690a1a3b0c04540bf804642947c880a507063b0c21f8549214101860eb80d108c61e2402a804b004619a405f814f214a3e4483c8f350b260c1c01690990212176c21f8e2d0cfd017602a85ff052a2d74068814108c6079ca95801911b20174030840880bb118c2ff81e72a5602d400c8011017a017425f85b11d8604f472791d50c0604b40cc834c81a3118c02a8b5d052a17fc05e81410eea478411582152a5600645f288d880df118c3c48055004619a476185590646249a02ac403013e17fc02582a3004619a41ba846307fa01bc00b80a501ba16ec06880df10b6244c52282bd066e0152068c0d11f25037e11184d681bb3e54068c6dd00d9030602582a3004619a470a856711ce1b747ca90270ad242e2037c3fd08c60dd404f80710bfe02f400b80a504fa01bc76582150ef901be3dc8305039e01bc0fb876910c102962ff82a3004619a483a803680df31ec0b7804f01de21843b086e51901019606680d1276204ca025c0650bfe008c0258f9d00de0b5405280c101be441c7ae81a501ba034409740df80ca17fc0258f9d00de029423180010f12037c06e406f80de17fc05280c10546075c03d80e31d86053c24c8175049a3d2a071c0c116b90296025806f0bfe3e7405286e51cea01b2052c0c126be3b0c5ae406f80de012c1af80e280df0304157827b08c601942ff8023017224bca9f830308161e2406f80a505aa055c03782d504fa17fc34e94f703be058c2ab825f02f1029605c80a481c7118c03280230bfe0c0c3c4892f2a7e030403740df8bfe008c90d406f855e17fc0118409252e098c03794b503e6486c30540c1804617fc03280170806030206ec2d502ee13f427a816d246604e2060d0cf215e000421e92ff1f390196032809f0186005c1ba80b90bfe3e74053c4fd00d901961248463055e0e0c2ff82a3004619a48518f9d215e433c79f802d0b3a0f4c4338829104641fc3cd88970f12019485f8635014e16a40f9828d138a1f7c1bc840f240642dc064929502061752053c5ff04922d740118f3f1f3a00b48678383215e16741e98823112e19a4231886720fe1e2485f86070c661c24414879b214602f4157827b054603043b88775009e0cc4053836b0186103c9a294b5216d030623185ff017a050415783830552079c32c95272982006419488d9032e1c7a053c13f1a81012e02580b9002e2d72052c5ff1f390216122950503f9019e1fe83f510b2018622c878900de1d4c8b783fb252e0fcc01581270cd2019c03081d5059e1ad449383351dfe03ca030c459024e19a43c4875322de1db403080fb047a249a030c0f7077a071c030406f88b21d4c8b783fb252e0fcc34f86cd0056144c6fb80dd0a1a1e240d991f7084615d4093867900de075c0a780f08107005c05c40738dca1d12029c5af2131014621b80a6809f014c68d962d00a2013c0b880531a361d8400984631a22047c12181b31c1201c41fe8017031a48ac2ea83590f52345c43b962080a70144610825100250146009805102ca346a028c6d12c5a543410d401380a6004c0288cb91a321d9408f82430106346c704962d031a05142ea812707d601ccb35919f06b21584236840b1a2e31244384083824e014c00981511a2a13bca7380f280a7013c0bd821a809f013c6b58127018613f49198d1a809f014c23180511972467c08f80c308c6346427e8d1b020a35ac27d80830d82554c0e880f3032a11b49ea8d171c2212140278d1d2b4a37e2029c3eb1ad5014608f8243074a03b402980c300a21eb4052811b033a1f0a028c053023e34646b5805110a20212052c0530186047c4fd89f71a3235ac10d86c10ca203b43b282430fe61eb491188cf118e146c08d80a500b2308401686011bf234740608871113e4fa4a2a8e250fc206fc3c040c180a6047c68c8d6b00a22124042ce1f1a220fac042405383363464328811f01da1d9412189f713f6030403881272a0a01cc2b081ad1d7a23a4438938726e2164c8f888052446)))) (q (q (ReplayFast.packedGroup 6 0x418c83a8120806f002401e80cd0185004e0098f91034600240008fa10db619240314013800200e2008c02f0012000470a882f00263dac00880371c1e068c35680c9007b051c316804a806f004c7b5802f1c2a002400883bb104a2274417859d22661b6ca2f8333204100460178010802700bc70a86a500120be44c482a3105e454470a80010026383c18f885b006e528c108403780864544004805500de216c20384c107fa02ec89981cb006d004e18f81a30c6200f2006cb670c5a0032000c02f00260004015800901b201dc2908e15010212dc8994077866e00ac0008013001253640404013873202e4017802b0002004c03d838f072a126400483990e1201bc8a891330a4207744768e1505a2035402785d5018615b434782b9160a04940648077067d01ee19b8073805e1342009c00100260cdc1ce401380be0a8c015800107321c2405c840700de44cc88e801301523852009c3990056000405c806f01f90006039808304ce000424c839901720e542928989054601ec1fd840704224ec4009407b93120a8c039858b093200ac1cc80b9072a149400487091cea01b47d08f9d076a01ec456862f0f1d00062008000810701cc2a3802b073202e41ca852522a23844017885b00f501ce015800900e6020607f800c80f74ec40274073873201ec0a480b9005601cc19b801080f70e6405c802b23763b0c7464073873202e40158ec31c1e5294005403d8c5e00f2037c02f0d6901ae315800880d3193c0ae400d801a026a033c00d03690196006818880c700340e44061801a056202ec00d0b05016e006827e80af00340c94055801a57ea025c00d030d01260068cd8807b00345bb403b8a22409a017c401001500b6159803a8017100c000826709490006000800b204640c436c86e508062344176400b801a002c36e86e5005a3b0c050800908060d4c024802f098606cc01e4049801a0d4c37280a10012100c2d884c50c0600f614b96148017028400490a7007a30441a9909f07ea002c84d403d8142429c00486d70dca00b401e8352805b02840048403066e00fc0d9810e800340b420182911cea100c79f85b1214643441a9802b00120404000809d1f3a01ec21f802d1b1643243cb92c9182222747fc86fd218900fe00680d90b0500be004802f007e3e647ce800b07ea3e5201fc009087e430c86483f5001642d201ecf91087e428201bcf991f3a01cc7ca402f9f4210fc8664025801a4982011c1af09a1004e006801300ca077a00cc00d024d002600c90b10012100c7a04019a1a612c400c902f00123d0401283088013002400cc3370045002600480710949002600c84010011006620090b107f642e400c90a5056240bc8698ef109624a9401185a10db6517c19a90948047008c0d98ffb1e8242940cf8037005e0fd485c402f804606cc7fd8f41214a067c01780378012030a017c02f0802433a017cffb00463d04852819f005e0adc06290d28047100c7fd8037216212cc0114037880e00dc04f81e0806f101c8528ffb080642c4259803d219e343c55485cd0dba2094869889d28be0cc484a4025880e343a011cffb007a017c15190a52c8240bc15e82c320da0b6c867401d83ae02e2004d0d3216200248178ef110521f542f990a480130cdc038800903660092004cffb034242c4259803300460f5400e882921721e6c1fd90cf001201fc15b90a4801342c425981a10012054c0eb80cb01723e7a012c00d1ff6068485884b3006601c40c3802307aa0bcc00e84291052002402b90b920da1e6c0a983fb0102433c15185dd056e471c09a86e717d604a2011c12b216100761ef80710812003402d81a1216200cc25983d510521e6c03f82a305e6429470c906d024e00740e292e3265605540eb9410803b42c47cf80cb0af5006e02481ff04510066858803321a616841e988290f36362c85240179d4a570493440118d4a3852006c01d001a012c011840310b6004402f8407017a5544046801908c60ff4201801700e2012c334804f00361db4031825f1aae033c1d58036803717542ab801b18720da46af401b8baa38b415581f10156350a00cc011047d0036231801103d6007402a804b0046017435a80110036015400c803f00ba005c038808d024601843c48165001a089c0438095039a144c01280670eea07ec1f0406799de07ba012c01106720e3c13080d2801b012c0088025001a085c4b1826880c3012c011805304b201446ee405d802e01c42ea803f0f12006c205801117f6044464282390bd648ac62f87a903e607e440b804f2c12323a02ac01100be007201fc019080e041a00cc01109ca004400f80111832489c00d804b008a005c0728575084e059400c803f024618644b98c9d0276173a00dc1650022007c02a804b004645440088055009603dc02e80170036100c2038463066e30642e7861904661bec12e85250a1a26949d88d2880bb004419e405588c61e2200dc069003601b41b4804e80a32814029404b8106007600f8011803a005c1248010803b02e4008c05d00aa008c3348463003a1e2418d801108c600743c4806125ca08944a2805d0bfe097c0f982332702053a00ec46300ba015400885a90bfe097c0f980bd00960a8c011866910b61024033828b051e25a400e87df24720514035956b047a239200ec5ff002207cc02e80850046) (ReplayFast.packedGroup 6 0x156028800104fa00bc00180532a1a01542a180ad013e260c40c88110f7e47c4af3814903c6082c09b827b066e0f9a02ac17f022e327a029c02b00790146017802b0096002402b80010302019c1cc827d009b0dcc5fd404b804201266f982370002543464c404583420072017c02f009a0144024802f03360112017c02f02f6012a022c04500990146017804b09f2543407a404d8002318a024c00115f101160008da0805f0134022802f005601440358048805f0a8c029802e80a30a8c028404d854600bc02280030bba0134120805380020e546324051805e0d3c02540458002317a017c00300560024000802f0c56317a017c02f00023192017c0250056012c0178019008a331c1b484fd09e638b406180b7198500be0128045073200940158001009601447168525005d01461b48c62809b00040b1404b80022fca022c02b0bda06e2021c1a502d500fe857843d1f3900e64c480390022541201cc001061e00fc0478038807f00040ba803f048e4c140f7403f80020c3a01ec05700110096012800102de0e64000806104fa1d940a1804e8073000487c81ee805f02e40374025807200040128008805b06ec3ac853f005d009e0e7860b00c207040e980370609008e1c980b88043030c003c003007a001c066802b004201ac5874007800200f4121892500422c3c0b9862b021a272c43a887315f221744218449088e102c125844b233e0f7c1f58b0701f201e42f3820d01d203ac2d087330c9a192c26d847b000e00b2010c399005600f400c8023004218ac3178b0f04fa2c241b98af9004e2c3401f8459011224a49ea854724f1009e01583630ed606445904021804600f405c82d5003200ac12187ff004209f45848af90a7a295c43988430892111c1e5840b233e042c1f583fd0606105c2cb8089164250540138363103e2c3c8c895bd086622dc57f8afd1f1a1dcc17281da804300f4021853d0041010e00c802b15b2010c29294170a6a1bec56a8ed115ba0114236882b043a012c7228fbf08b20f641ed8221110d012e00c804300560f2c3ed845909e6139c56b404580563f4c2418886808700f43ff8acb1236112c1218765258e024c8b388e9035a21d443987330c9a192c10680e901d6001c42e88430892111c2cb840b005a467c1ef83eb09b62b5a011c03d05aa090c3b285291bde21c4439887710ca210c3d488a3008609f448d891d0c5e024c8b38675023211242cb80330e621934325820b01d203ac0118508808700f46f788730f760b546ef403f8c5e00648cf83eb270900f60008176805f00bc0a589b4806f19443f888a7119e19dc13d85d9006b0b1c00782cc805f4b1c43987bb048605f40a6928280530facb3540218eca090c96388e92afa03348b3887110e64e1c398864f0c9a192c0d6880510ca1f9c421820b01d203ac003844708920efc2cb8029005a142420c8935107e20f401083210f8d00b61df8023083224d441b883d103e1f1c23a83d48053095c12d82fa8047104c40f83d508e611c496540218fc61f5417087c505f500760088f34802700bc42d400b8022003c015800129860024051800b2376004c6ee90b3215e00b47f740138cce3f84702902d206240940d19513210e031c2b5868d0e1a1f3c24e80da802301c40298011002600046ee4013801e408a008c07100a60f2c007802b0932014425884ab22120f3481f9105002202340d581a900e2014c1e58123040a01d405983ed211209ca008c07100a607b48b982a30a963eca007c00f1c6a39d2007ce350dca00040b68061005601c400480650732003613e8623191d000e0308001801a000401c8003001e12640089489001500460068003001e12644e881af29b1003e00181af000600241168073010100360178013000600ac004801d0082003c0108029015e008c006818500222f8c01a870905ea1b6c22a4035800600ac004800d003a01040078021005202bc5f1859d0026199c008802309660f5c410888d10521f540c28a2f26ae00d401b809f00121674007800d0c3a21bc2f18e55080e40b201bc1fb0316264a01ac003003a01040078021005202bc0098a2f0056002410f840702ce579c02b4021804206dc6e64023801a083a00ec1b3002708b4001400d866e00bc0068fed214e4264009833121160074390400d80560032008c1af04510036001802f001246ec0088001006a38d414b8023001900d60088001005e0cc400494c30dca02c403184bb052d00460018009141e1b94a61803e800700d401b803900224544899804300061b94abd803d036628bc03e893d0631010e01b800900ba00d48998043001100de01a802b2266002438480371c1e00bc70a908700871b6ca0f4037806a00040159133006e00f60b88009010212c43128e14806f00040158009006e05c40404037806a44cc258800b1c2900d619b8013806a38d40d98012806b00d44ef8012806b004c0cd80450806027c015808d01c203943728e7512624a2414e833b040e0cdc02683310ade00d467481312166149c853403580da3e3a009c001002600e400486e51cea0172009c02f006a139415f8e35006a004c19b8ffd1e263fbc7f6850f1fc900d6000803480270004009803580720042009c001007200d40098001006d00d600980350292068c0d085af13120a5c02982a31c6a12ec0158e752146)) (q (ReplayFast.packedGroup 5 0x37cc315801f226201c40c7801c8017001c0248004800f26240008005000e0e5494880050002001c1c9827d070e00340054007800e003c4c64007800200141ca80070c924a42006c4fd00960012003c001000a26241c3839304fa1924005802b000e17e4203802300b61b6c009400b8002000c4d789b318ee00b458640058016001439a400b800a007c002800100c2003c0128071002a1b743728039001a05b2002c019000a283c0008019000a066c151800b29ce02441628209193217e400b818d00361c6c117874903d2009c0084019800a002c4ef84a48017027c002c029001610041518005002a426415f9063005600242ce90a7002a003c20090991e6a016401985d9000201842588ef10d460fec40f88290476426c8cb879b00d2170ca35807f108213dc64040058042002c01480010c160cec20081a50032003c79b8f4314764b8436d8335000a3cca014c209001700a400a8021066e002a014c03504f6000403086e50382073c30580290ca2233c3f891f10f56227c01786dd0ced00be0008b0d039e08ec0d2915c8033101c00c40178602005a003c00706fd00a60e9802e804f0b9c0174025800e40b200dc28d005d00660038f18802b001c8114013800e40c2008d1a1005d002e0228fec800f004401580130016001c79a826700020b3c200820901720e4c1af8203008e57c2009c02b0026002c20082a3000e002479b854b1e05001e0158009000e005400c801b0032009400a80310546537c3e988271de22292012c26700160b3c00a80310546537c3e98799041217e402d8d8b07f642a200cc0310546537c3e98799002a099c005801907f60b3a00cc267000200c415185791b1600ea003c00b0366010c003800b0366010c06140158802004e133800b059d004600f800b8806002c00c81ab02be06a40b4819b0022099c0f2808d002e00ac00a8123060200240598013067e0764460907a8033100c00084070022008400c839300461b9401284991251009618480a71f2500660008407002200640388267003a192430581cf295608ec01782bb004d002e203800a80230004201801100e200ac00e82b30012101c857803f04e5004600882a300be023420382b3054a41ac020802528ae0a7c3318e57036e0d82012c2a300be062c151805f20760d8200cc02b007a0e54000802507322fec0d3827c802f00040178003006e0e6413e8017009a060200bc17b013e00dc000950d1932579c04880190056554c1f58029278a005c39c80990a1a0a0201bc05306be01440008053000600bca86804f190605e43b38d87258e21e401b404f805e0144000800304fa01540b793f9009d) (q (ReplayFast.packedGroup 1 0x5fc0b8878509e604e2003c001000619241184003800200140038df304a6093c94f8739000632b408984f31949000e00180050002002c003802b0012) (ReplayFast.packedGroup 0 0x140008003000e37cc0b6824f09f2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33707 : (runProg 6 (evenMask 217) (s33707,get4 s33707 0) p33707).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h44 h48 h86 h88 h90 h92 h94 h100 h102 h104 h108 h112 h122
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s33707 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3579,(R Z7108 u92 92),(R u1 Z3 1)⟩,⟨(R u94 Z716 94),Z4524,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u104 (R u100 Z1856 100) 104),(R Z5202 u86 86),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R u100 Z2693 100),Z6174,(R u100 Z2693 100),(R u100 Z2693 100)⟩⟩,⟨⟨(R Z166 u36 36),Z3767,(R (R Z7409 u24 24) u88 88),(R Z166 u36 36)⟩,⟨Z925,Z4771,Z925,Z925⟩,⟨Z2108,(R Z5371 u86 86),Z2108,Z2108⟩,⟨Z2896,(R Z6404 u92 92),Z2896,Z2896⟩⟩,⟨⟨(R u79 Z335 79),(R Z4016 u102 102),(R (R Z7677 u92 92) u122 122),(R u79 Z335 79)⟩,⟨Z1129,(R (R Z4943 u86 86) u102 102),Z1129,Z1129⟩,⟨Z2295,(R Z5673 u102 102),Z2295,Z2295⟩,⟨(R u127 Z3163 127),Z6716,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4210,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u94 Z1481 94),Z5061,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u113 Z2532 113),Z5860,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3321,(R Z6920 u92 92),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3633,(R (R Z7202 u24 24) u88 88),(R u65 Z28 65)⟩,⟨(R u79 Z749 79),(R Z4610 u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1917,(R Z5259 u102 102),Z1917,Z1917⟩,⟨Z2753,Z6222,Z2753,Z2753⟩⟩,⟨⟨Z188,Z3827,(R (R (R Z7508 u24 24) u88 88) u92 92),Z188⟩,⟨Z969,(R Z4798 u86 86),Z969,Z969⟩,⟨(R u44 Z2140 44),(R Z5405 u86 86),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R Z2961 u122 122),(R Z6462 u92 92),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u104 Z386 104),Z4054,Z7766,(R u104 Z386 104)⟩,⟨Z1254,Z4980,Z1254,Z1254⟩,⟨Z2345,Z5730,Z2345,Z2345⟩,⟨Z3217,(R (R Z6765 u24 24) u88 88),Z3217,Z3217⟩⟩,⟨⟨(R u44 Z580 44),(R Z4282 u86 86),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5081 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2549 49),Z6014,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3378,(R (R (R Z6958 u24 24) u88 88) u122 122),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3671,Z7249,(R u65 Z62 65)⟩,⟨(R u15 Z766 15),Z4684,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1945 u40 40),Z5292,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R (R Z2802 u86 86) u102 102),(R (R Z6296 u24 24) u88 88),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨Z249,Z3874,(R (R Z7544 u24 24) u88 88),Z249⟩,⟨Z1006,Z4887,Z1006,Z1006⟩,⟨Z2169,(R Z5474 u102 102),Z2169,Z2169⟩,⟨(R u127 Z3050 127),Z6570,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4100,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1349,Z5006,Z1349,Z1349⟩,⟨Z2365,(R Z5794 u102 102),Z2365,Z2365⟩,⟨(R u127 Z3253 127),(R (R Z6804 u24 24) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z631 15),Z4328,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5141,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2608 49),Z6068,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3458,(R Z7000 u122 122),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3726,(R (R Z7307 u24 24) u88 88),(R u65 Z116 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4738,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2029,(R Z5320 u86 86),Z2029,Z2029⟩,⟨(R u127 Z2847 127),(R (R Z6364 u24 24) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3931,(R Z7596 u122 122),(R (R Z297 u86 86) u102 102)⟩,⟨Z1049,(R Z4921 u86 86),Z1049,Z1049⟩,⟨Z2231,Z5600,Z2231,Z2231⟩,⟨(R (R Z3118 u108 108) u122 122),(R Z6628 u122 122),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨Z489,Z4158,Z489,Z489⟩,⟨Z1402,Z5036,Z1402,Z1402⟩,⟨(R u48 (R (R Z2478 u40 40) u47 47) 48),Z5817,(R u48 (R (R Z2478 u40 40) u47 47) 48),(R u48 (R (R Z2478 u40 40) u47 47) 48)⟩,⟨(R u63 (R u48 Z3270 48) 63),(R (R Z6887 u24 24) u88 88),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨Z693,Z4450,Z693,Z693⟩,⟨Z1783,Z5177,Z1783,Z1783⟩,⟨Z2669,(R Z6122 u92 92),Z2669,Z2669⟩,⟨Z3524,(R (R Z7039 u24 24) u88 88),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3594,(R (R Z7117 u92 92) u122 122),(R u1 Z9 1)⟩,⟨(R u15 Z728 15),Z4536,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R u100 Z1868 100) u108 108),(R Z5207 u86 86),(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R u49 Z2707 49),(R (R Z6180 u24 24) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u100 Z174 100),Z3774,(R (R Z7433 u92 92) u122 122),(R u100 Z174 100)⟩,⟨Z941,Z4781,Z941,Z941⟩,⟨Z2115,(R (R Z5384 u86 86) u102 102),Z2115,Z2115⟩,⟨(R Z2907 u88 88),Z6418,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u79 Z344 79),Z4026,(R (R Z7687 u92 92) u122 122),(R u79 Z344 79)⟩,⟨Z1155,(R Z4947 u86 86),Z1155,Z1155⟩,⟨(R Z2318 u47 47),Z5690,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3177,Z6723,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z543 79),Z4232,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u94 Z1529 94),Z5066,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u113 Z2536 113),Z5954,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3326,Z6933,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3641,(R (R Z7207 u24 24) u88 88),(R u65 Z34 65)⟩,⟨(R u79 Z753 79),Z4624,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1922 u102 102),Z5266,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2762,(R Z6232 u122 122),Z2762,Z2762⟩⟩,⟨⟨(R u1 Z213 1),Z3832,(R (R Z7522 u24 24) u88 88),(R u1 Z213 1)⟩,⟨Z974,Z4831,Z974,Z974⟩,⟨Z2146,(R Z5415 u86 86),Z2146,Z2146⟩,⟨Z2986,(R Z6482 u92 92),Z2986,Z2986⟩⟩,⟨⟨(R Z400 u88 88),(R Z4060 u86 86),Z7784,(R Z400 u88 88)⟩,⟨(R u90 Z1264 90),Z4988,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u48 Z2350 48),Z5736,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R Z3224 u122 122),(R Z6781 u92 92),(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨Z593,(R Z4292 u86 86),Z593,Z593⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5086 u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2570 113),(R Z6026 u122 122),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3395,Z6969,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3680,Z7255,(R u65 Z66 65)⟩,⟨(R u79 Z786 79),Z4698,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1950 u40 40),Z5297,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2806,Z6314,Z2806,Z2806⟩⟩,⟨⟨Z261,Z3880,(R (R Z7561 u24 24) u88 88),Z261⟩,⟨(R Z1019 u88 88),(R Z4905 u86 86),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨(R Z2184 u108 108),Z5481,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u127 Z3061 127),Z6586,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z459,Z4120,Z459,Z459⟩,⟨Z1366,Z5011,Z1366,Z1366⟩,⟨Z2381,(R Z5799 u102 102),Z2381,Z2381⟩,⟨(R u127 Z3257 127),(R Z6819 u92 92),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4346,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5146,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2623 113),Z6090,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3467,Z7010,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3738,(R (R Z7316 u24 24) u88 88),(R u65 Z128 65)⟩,⟨Z876,Z4745,Z876,Z876⟩,⟨(R u104 (R u100 Z2075 100) 104),(R (R Z5343 u86 86) u102 102),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨Z2859,(R (R Z6372 u24 24) u88 88),Z2859,Z2859⟩⟩,⟨⟨(R u15 Z302 15),Z3976,(R Z7644 u92 92),(R u15 Z302 15)⟩,⟨(R Z1070 u86 86),(R Z4928 u102 102),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2238 u108 108),Z5606,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R (R Z3123 u92 92) u108 108) u122 122),Z6668,(R (R (R Z3123 u92 92) u108 108) u122 122),(R (R (R Z3123 u92 92) u108 108) u122 122)⟩⟩,⟨⟨(R u90 Z497 90),Z4178,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1412,Z5042,Z1412,Z1412⟩,⟨(R u49 Z2514 49),Z5838,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 (R u48 Z3274 48) 63),Z6899,(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨(R Z697 u30 30),Z4472,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R Z1789 u36 36),Z5185,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2673 u36 36),Z6138,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3531,(R (R Z7068 u24 24) u88 88),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3614,Z7135,(R u65 Z20 65)⟩,⟨(R (R u15 Z741 15) u47 47),Z4548,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1875,(R Z5238 u102 102),Z1875,Z1875⟩,⟨(R u113 Z2732 113),Z6194,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u100 Z180 100),Z3799,(R (R Z7495 u24 24) u88 88),(R u100 Z180 100)⟩,⟨Z951,(R Z4786 u86 86),Z951,Z951⟩,⟨Z2131,(R (R Z5389 u86 86) u102 102),Z2131,Z2131⟩,⟨(R u49 Z2920 49),Z6438,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z354,Z4038,Z7742,Z354⟩,⟨Z1174,Z4953,Z1174,Z1174⟩,⟨Z2328,(R Z5717 u102 102),Z2328,Z2328⟩,⟨(R Z3199 u30 30),Z6731,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u79 Z551 79),Z4250,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u94 Z1536 94),Z5071,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2541,(R (R Z5974 u24 24) u88 88),Z2541,Z2541⟩,⟨Z3341,(R (R (R Z6947 u24 24) u88 88) u92 92),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3647,(R (R (R Z7214 u24 24) u88 88) u122 122),(R u1 Z38 1)⟩,⟨Z758,Z4648,Z758,Z758⟩,⟨Z1931,(R Z5279 u102 102),Z1931,Z1931⟩,⟨Z2773,(R Z6248 u92 92),Z2773,Z2773⟩⟩,⟨⟨(R u65 Z227 65),Z3848,(R (R Z7529 u24 24) u88 88),(R u65 Z227 65)⟩,⟨Z984,Z4852,Z984,Z984⟩,⟨(R u44 Z2150 44),Z5436,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R Z2991 u26 26),Z6536,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u1 Z414 1),Z4072,Z7812,(R u1 Z414 1)⟩,⟨(R u94 (R u90 Z1319 90) 94),(R Z4993 u102 102),(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨Z2357,Z5745,Z2357,Z2357⟩,⟨(R u63 Z3238 63),Z6791,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R (R Z614 u92 92) u108 108),(R Z4306 u86 86),(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,⟨(R (R Z1627 u24 24) u30 30),Z5101,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u113 Z2577 113),Z6042,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3413,(R Z6980 u92 92),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3688,Z7270,(R u65 Z70 65)⟩,⟨(R u79 Z792 79),Z4728,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R Z1998 u40 40) u47 47),Z5304,(R (R Z1998 u40 40) u47 47),(R (R Z1998 u40 40) u47 47)⟩,⟨(R u63 Z2815 63),Z6336,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z267,Z3885,(R (R (R Z7565 u24 24) u88 88) u122 122),Z267⟩,⟨Z1023,Z4910,Z1023,Z1023⟩,⟨(R (R Z2188 u108 108) u122 122),Z5491,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨Z3071,Z6596,Z3071,Z3071⟩⟩,⟨⟨(R Z480 u26 26),Z4130,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R Z1388 u92 92),(R Z5024 u102 102),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R (R Z2396 u102 102) u112 112),(R Z5805 u102 102),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨(R u127 Z3261 127),Z6846,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4362,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1734 u36 36),(R Z5159 u102 102),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2634 113),Z6102,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3493,Z7024,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z141,Z3758,(R Z7331 u122 122),Z141⟩,⟨(R Z888 u26 26),Z4751,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2089,(R Z5351 u86 86),Z2089,Z2089⟩,⟨(R Z2881 u24 24),(R (R Z6388 u24 24) u88 88),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u15 Z314 15),(R Z3986 u86 86),(R (R Z7651 u92 92) u122 122),(R u15 Z314 15)⟩,⟨Z1075,Z4932,Z1075,Z1075⟩,⟨(R u44 Z2246 44),Z5630,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u63 Z3128 63),Z6696,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u90 Z501 90),Z4186,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1447,Z5049,Z1447,Z1447⟩,⟨(R u49 Z2524 49),Z5845,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3295 127),Z6908,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z706,Z4502,Z706,Z706⟩,⟨(R u100 Z1800 100),Z5192,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u100 Z2683 100),Z6154,(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3542,(R (R Z7086 u24 24) u88 88),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3618,Z7160,(R u65 Z24 65)⟩,⟨(R u79 Z745 79),(R Z4592 u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1897,Z5246,Z1897,Z1897⟩,⟨(R u113 Z2743 113),Z6202,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z184,Z3814,(R (R (R Z7502 u24 24) u88 88) u92 92),Z184⟩,⟨Z964,(R Z4792 u86 86),Z964,Z964⟩,⟨Z2136,(R Z5397 u86 86),Z2136,Z2136⟩,⟨(R u113 Z2953 113),(R Z6448 u122 122),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4046,(R Z7758 u122 122),(R (R Z377 u24 24) u40 40)⟩,⟨(R Z1180 u88 88),Z4960,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2341,(R Z5722 u102 102),Z2341,Z2341⟩,⟨(R Z3203 u30 30),(R (R Z6750 u24 24) u88 88),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨Z562,(R Z4270 u86 86),Z562,Z562⟩,⟨(R u94 (R u90 Z1545 90) 94),(R Z5076 u86 86),(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,⟨(R u49 Z2545 49),Z5992,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3357,(R (R Z6953 u24 24) u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3663,(R Z7228 u92 92),(R u1 Z42 1)⟩,⟨(R u48 (R u15 Z762 15) 48),Z4664,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1941,(R Z5284 u102 102),Z1941,Z1941⟩,⟨Z2781,Z6280,Z2781,Z2781⟩⟩,⟨⟨(R u65 Z238 65),Z3864,(R (R Z7537 u24 24) u88 88),(R u65 Z238 65)⟩,⟨(R Z991 u24 24),(R Z4874 u102 102),(R Z991 u24 24),(R Z991 u24 24)⟩,⟨Z2154,(R Z5455 u102 102),Z2154,Z2154⟩,⟨(R u63 Z3036 63),Z6558,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4088 u102 102),(R Z7839 u122 122),(R u65 Z437 65)⟩,⟨(R (R (R u90 Z1338 90) u92 92) u122 122),Z5000,(R (R (R u90 Z1338 90) u92 92) u122 122),(R (R (R u90 Z1338 90) u92 92) u122 122)⟩,⟨(R u48 Z2361 48),Z5752,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u127 Z3249 127),(R (R Z6798 u24 24) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z618,(R Z4312 u86 86),Z618,Z618⟩,⟨Z1659,Z5135,Z1659,Z1659⟩,⟨(R u49 Z2596 49),Z6052,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3433,Z6995,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3704,(R Z7292 u122 122),(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4733,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 Z2004 104),Z5312,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u127 Z2834 127),(R (R Z6350 u24 24) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z284,(R Z3911 u86 86),(R Z7570 u92 92),Z284⟩,⟨Z1032,Z4916,Z1032,Z1032⟩,⟨(R u44 Z2198 44),Z5506,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3086,Z6616,Z3086,Z3086⟩⟩,⟨⟨(R Z484 u26 26),Z4146,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1393,Z5029,Z1393,Z1393⟩,⟨(R (R Z2400 u102 102) u112 112),(R Z5810 u102 102),(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨(R u63 Z3266 63),Z6871,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z682,Z4426,Z682,Z682⟩,⟨(R u100 Z1752 100),(R Z5164 u102 102),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2647,(R (R Z6114 u24 24) u88 88),Z2647,Z2647⟩,⟨Z3505,Z7032,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z162,Z3762,(R (R (R Z7399 u24 24) u88 88) u92 92),Z162⟩,⟨(R Z913 u86 86),Z4761,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z2096,(R (R Z5364 u86 86) u102 102),Z2096,Z2096⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z6396 u24 24) u88 88),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z320 15),Z4002,(R Z7665 u92 92),(R u15 Z320 15)⟩,⟨Z1095,(R Z4937 u86 86),Z1095,Z1095⟩,⟨(R u48 (R u44 Z2254 44) 48),Z5645,(R u48 (R u44 Z2254 44) 48),(R u48 (R u44 Z2254 44) 48)⟩,⟨(R u127 Z3152 127),(R Z6712 u122 122),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z507,(R Z4191 u86 86),Z507,Z507⟩,⟨(R Z1470 u30 30),Z5056,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2528 113),Z5852,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3317,Z6915,Z3317,Z3317⟩⟩,⟨⟨(R u94 Z711 94),(R Z4518 u102 102),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u100 Z1848 100),(R Z5197 u86 86),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u100 Z2689 100),Z6164,(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3560,(R (R Z7092 u24 24) u88 88),Z3560,Z3560⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3585,(R Z7112 u92 92),(R u1 Z5 1)⟩,⟨(R u94 Z717 94),Z4528,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u104 (R u100 Z1857 100) 104),(R Z5203 u86 86),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨Z2695,Z6176,Z2695,Z2695⟩⟩,⟨⟨(R Z167 u36 36),Z3769,(R (R (R Z7410 u24 24) u88 88) u122 122),(R Z167 u36 36)⟩,⟨Z926,Z4773,Z926,Z926⟩,⟨Z2110,(R Z5372 u86 86),Z2110,Z2110⟩,⟨(R u104 Z2897 104),Z6412,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u79 Z340 79),Z4018,(R Z7682 u92 92),(R u79 Z340 79)⟩,⟨(R Z1150 u24 24),(R Z4944 u86 86),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2300,(R Z5677 u102 102),Z2300,Z2300⟩,⟨(R u127 Z3164 127),(R (R Z6717 u24 24) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4212,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u94 Z1482 94),Z5062,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2533 113),Z5862,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3323,Z6929,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3635,(R (R (R Z7203 u24 24) u88 88) u92 92),(R u65 Z29 65)⟩,⟨(R u79 Z750 79),(R Z4616 u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1918 u102 102),Z5261,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2755,Z6226,Z2755,Z2755⟩⟩,⟨⟨Z194,Z3829,(R (R (R Z7509 u24 24) u88 88) u92 92),Z194⟩,⟨Z970,Z4806,Z970,Z970⟩,⟨Z2143,(R Z5406 u86 86),Z2143,Z2143⟩,⟨Z2968,(R Z6464 u92 92),Z2968,Z2968⟩⟩,⟨⟨Z390,Z4056,(R Z7767 u122 122),Z390⟩,⟨(R Z1259 u26 26),(R Z4982 u102 102),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2347,Z5731,Z2347,Z2347⟩,⟨(R u94 Z3218 94),(R Z6767 u92 92),(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R u44 Z581 44),(R Z4284 u86 86),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5082 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2550 49),Z6016,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3380,(R Z6959 u92 92),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3672,Z7251,(R u65 Z63 65)⟩,⟨(R u48 (R u15 Z767 15) 48),Z4686,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R Z1946 u40 40),Z5293,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R (R Z2803 u86 86) u102 102),Z6298,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨Z251,Z3875,(R (R Z7553 u24 24) u88 88),Z251⟩,⟨Z1012,Z4889,Z1012,Z1012⟩,⟨Z2171,(R Z5475 u102 102),Z2171,Z2171⟩,⟨(R u127 Z3051 127),Z6572,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4104,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1355,Z5007,Z1355,Z1355⟩,⟨Z2367,(R Z5795 u102 102),Z2367,Z2367⟩,⟨(R u127 Z3254 127),(R (R (R Z6805 u24 24) u88 88) u122 122),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4334 u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5142,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2610 49),Z6070,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3460,Z7001,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3729,(R (R (R Z7308 u24 24) u88 88) u92 92),(R u65 Z117 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4740,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 (R u100 Z2062 100) 104),(R Z5325 u86 86),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R u127 Z2850 127),(R (R Z6366 u24 24) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3955,(R Z7604 u122 122),(R (R Z298 u86 86) u102 102)⟩,⟨Z1063,Z4924,Z1063,Z1063⟩,⟨Z2235,Z5601,Z2235,Z2235⟩,⟨(R (R (R Z3120 u92 92) u108 108) u122 122),Z6660,(R (R (R Z3120 u92 92) u108 108) u122 122),(R (R (R Z3120 u92 92) u108 108) u122 122)⟩⟩,⟨⟨(R u90 Z491 90),Z4164,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1403,Z5039,Z1403,Z1403⟩,⟨(R u49 Z2509 49),Z5820,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3271 63),Z6891,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R Z694 u30 30),Z4464,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R Z1786 u36 36),Z5178,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2670 u36 36),Z6132,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3525,Z7050,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3595,Z7129,(R u1 Z15 1)⟩,⟨(R u15 Z732 15),Z4542,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1871,Z5215,Z1871,Z1871⟩,⟨(R u49 Z2719 49),Z6182,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z175,Z3793,(R (R (R Z7489 u24 24) u88 88) u92 92),Z175⟩,⟨Z948,Z4782,Z948,Z948⟩,⟨Z2116,(R (R Z5385 u86 86) u102 102),Z2116,Z2116⟩,⟨Z2912,Z6426,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z346 79),Z4028,Z7733,(R u79 Z346 79)⟩,⟨Z1167,(R Z4949 u86 86),Z1167,Z1167⟩,⟨(R Z2319 u47 47),Z5699,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3182,Z6727,Z3182,Z3182⟩⟩,⟨⟨(R u79 Z544 79),Z4234,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u94 Z1530 94),Z5067,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u113 Z2537 113),Z5958,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3327,(R Z6934 u92 92),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z35,Z3642,(R (R Z7211 u24 24) u88 88),Z35⟩,⟨(R u79 Z754 79),Z4638,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1923,Z5267,Z1923,Z1923⟩,⟨Z2767,(R (R Z6238 u24 24) u88 88),Z2767,Z2767⟩⟩,⟨⟨(R u65 Z221 65),Z3842,(R (R Z7523 u24 24) u88 88),(R u65 Z221 65)⟩,⟨Z978,Z4836,Z978,Z978⟩,⟨(R u44 Z2147 44),(R Z5416 u86 86),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R Z2988 u26 26),(R Z6486 u92 92),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z406,Z4062,(R Z7795 u122 122),Z406⟩,⟨(R u90 Z1265 90),Z4989,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u48 Z2351 48),Z5737,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u63 Z3232 63),Z6783,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z602,(R Z4294 u86 86),Z602,Z602⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5087 u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2571 113),Z6030,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3397,(R Z6972 u92 92),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3682,(R Z7256 u122 122),(R u65 Z67 65)⟩,⟨(R u79 Z787 79),Z4704,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1977,Z5300,Z1977,Z1977⟩,⟨(R u63 Z2808 63),Z6318,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z262,Z3881,(R (R Z7562 u24 24) u88 88),Z262⟩,⟨(R Z1020 u92 92),Z4906,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R (R Z2185 u108 108) u122 122),Z5486,(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨(R u127 Z3062 127),Z6588,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z460,Z4122,Z460,Z460⟩,⟨Z1367,(R Z5021 u102 102),Z1367,Z1367⟩,⟨Z2384,(R Z5800 u102 102),Z2384,Z2384⟩,⟨(R u127 Z3258 127),(R Z6826 u92 92),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4348,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1712,Z5147,Z1712,Z1712⟩,⟨(R u113 Z2624 113),Z6096,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3488,Z7012,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3739,(R (R Z7317 u24 24) u88 88),(R u65 Z129 65)⟩,⟨Z877,Z4748,Z877,Z877⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u112 112),(R Z5345 u86 86),(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R u104 (R Z2080 u102 102) 104) u112 112)⟩,⟨Z2860,(R (R Z6378 u24 24) u88 88),Z2860,Z2860⟩⟩,⟨⟨(R u15 Z305 15),Z3978,(R Z7646 u92 92),(R u15 Z305 15)⟩,⟨(R Z1071 u86 86),Z4929,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2240 u108 108),Z5607,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3124,(R Z6670 u122 122),Z3124,Z3124⟩⟩,⟨⟨Z498,Z4180,Z498,Z498⟩,⟨Z1413,Z5044,Z1413,Z1413⟩,⟨(R u49 Z2515 49),Z5840,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3291 127),(R (R Z6903 u24 24) u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z702,Z4484,Z702,Z702⟩,⟨(R u100 Z1796 100),Z5186,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2678,Z6140,Z2678,Z2678⟩,⟨Z3536,(R (R Z7082 u24 24) u88 88),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3615,Z7142,(R u65 Z21 65)⟩,⟨(R u79 Z742 79),Z4550,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1885,Z5240,Z1885,Z1885⟩,⟨(R u113 Z2733 113),Z6196,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z181,Z3800,(R (R Z7498 u24 24) u88 88),Z181⟩,⟨Z952,(R Z4788 u86 86),Z952,Z952⟩,⟨Z2133,(R Z5394 u86 86),Z2133,Z2133⟩,⟨(R u49 Z2921 49),Z6442,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z374 u24 24),Z4040,(R Z7747 u122 122),(R Z374 u24 24)⟩,⟨(R Z1176 u88 88),Z4955,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2329,(R Z5718 u102 102),Z2329,Z2329⟩,⟨(R Z3200 u30 30),(R (R Z6734 u24 24) u88 88),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4254 u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u94 (R u90 Z1538 90) 94),Z5072,(R u94 (R u90 Z1538 90) 94),(R u94 (R u90 Z1538 90) 94)⟩,⟨(R u49 Z2542 49),(R (R Z5976 u24 24) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3351,(R (R Z6949 u24 24) u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3649,Z7218,(R u1 Z39 1)⟩,⟨(R u15 Z759 15),Z4652,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1932,(R Z5280 u102 102),Z1932,Z1932⟩,⟨Z2774,Z6256,Z2774,Z2774⟩⟩,⟨⟨(R u65 Z232 65),Z3849,(R (R (R Z7530 u24 24) u88 88) u122 122),(R u65 Z232 65)⟩,⟨Z985,Z4853,Z985,Z985⟩,⟨(R u44 Z2151 44),Z5441,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3018,Z6540,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z415 1),Z4074,Z7813,(R u1 Z415 1)⟩,⟨(R u94 (R u90 Z1320 90) 94),Z4995,(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨Z2358,Z5746,Z2358,Z2358⟩,⟨(R u63 Z3241 63),(R (R Z6793 u24 24) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R (R Z615 u92 92) u108 108),(R Z4307 u86 86),(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨(R Z1629 u30 30),Z5116,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R Z2593 u122 122),(R (R Z6046 u24 24) u88 88),(R Z2593 u122 122),(R Z2593 u122 122)⟩,⟨Z3417,(R (R Z6981 u92 92) u122 122),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3697,Z7280,(R u65 Z71 65)⟩,⟨(R Z810 u112 112),Z4730,(R Z810 u112 112),(R Z810 u112 112)⟩,⟨(R (R Z1999 u40 40) u47 47),Z5306,(R (R Z1999 u40 40) u47 47),(R (R Z1999 u40 40) u47 47)⟩,⟨(R u63 Z2820 63),Z6344,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z270,Z3886,(R (R (R Z7566 u24 24) u88 88) u122 122),Z270⟩,⟨Z1025,(R Z4912 u102 102),Z1025,Z1025⟩,⟨Z2189,Z5492,Z2189,Z2189⟩,⟨Z3080,(R Z6598 u122 122),Z3080,Z3080⟩⟩,⟨⟨Z481,Z4138,Z481,Z481⟩,⟨(R Z1389 u92 92),(R Z5026 u102 102),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R Z2397 u112 112),(R Z5806 u102 102),(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨(R u127 Z3263 127),Z6853,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4364,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1735 u36 36),(R Z5160 u102 102),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2635 113),Z6108,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3495,Z7025,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z153,Z3759,(R Z7333 u92 92),Z153⟩,⟨(R Z889 u26 26),(R Z4752 u86 86),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z2090,(R Z5352 u86 86),Z2090,Z2090⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z6390 u24 24) u88 88),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z315 15),(R Z3988 u86 86),(R Z7656 u92 92),(R u15 Z315 15)⟩,⟨Z1082,Z4934,Z1082,Z1082⟩,⟨(R u48 (R u44 Z2248 44) 48),Z5635,(R u48 (R u44 Z2248 44) 48),(R u48 (R u44 Z2248 44) 48)⟩,⟨(R u63 Z3137 63),(R Z6700 u122 122),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u90 Z502 90),Z4188,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1464,Z5050,Z1464,Z1464⟩,⟨(R u113 Z2525 113),Z5846,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3297 127),Z6909,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u94 Z707 94),Z4508,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1817,(R Z5193 u86 86),Z1817,Z1817⟩,⟨Z2684,Z6156,Z2684,Z2684⟩,⟨Z3543,(R (R Z7087 u24 24) u88 88),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3619,Z7167,(R u65 Z25 65)⟩,⟨(R u79 Z746 79),(R Z4594 u102 102),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1911,Z5251,Z1911,Z1911⟩,⟨(R u113 Z2744 113),Z6210,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u100 Z185 100),Z3817,(R (R (R Z7503 u24 24) u88 88) u92 92),(R u100 Z185 100)⟩,⟨Z965,(R Z4793 u86 86),Z965,Z965⟩,⟨(R u44 Z2137 44),(R Z5400 u86 86),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u113 Z2955 113),(R Z6456 u92 92),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4049,Z7763,(R (R Z378 u24 24) u40 40)⟩,⟨Z1181,Z4963,Z1181,Z1181⟩,⟨Z2342,(R Z5723 u102 102),Z2342,Z2342⟩,⟨Z3211,Z6754,Z3211,Z3211⟩⟩,⟨⟨Z565,(R Z4272 u86 86),Z565,Z565⟩,⟨(R u94 (R Z1550 u86 86) 94),(R Z5077 u86 86),(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u49 Z2546 49),Z5994,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3359,(R (R Z6955 u24 24) u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3665,(R Z7235 u92 92),(R u1 Z43 1)⟩,⟨(R u15 Z763 15),Z4668,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1942,Z5285,Z1942,Z1942⟩,⟨Z2790,Z6288,Z2790,Z2790⟩⟩,⟨⟨(R u65 Z239 65),Z3866,(R (R (R Z7538 u24 24) u88 88) u122 122),(R u65 Z239 65)⟩,⟨(R Z995 u24 24),(R Z4875 u102 102),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2155,Z5457,Z2155,Z2155⟩,⟨(R u63 Z3037 63),Z6564,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4092,Z7849,(R u65 Z440 65)⟩,⟨Z1341,(R Z5003 u102 102),Z1341,Z1341⟩,⟨(R u48 Z2362 48),(R Z5789 u102 102),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u127 Z3250 127),(R (R Z6800 u24 24) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4318,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5137,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2597 49),(R Z6056 u92 92),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3452,Z6997,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3706,(R (R Z7293 u24 24) u88 88),(R u1 Z92 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4734,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 Z2006 104),(R Z5315 u86 86),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u127 Z2837 127),(R (R (R Z6354 u24 24) u88 88) u92 92),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z294 u86 86),Z3915,(R Z7572 u92 92),(R Z294 u86 86)⟩,⟨Z1037,Z4918,Z1037,Z1037⟩,⟨(R Z2215 u47 47),Z5508,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u44 Z3087 44),Z6622,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R Z485 u26 26),Z4148,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1399,Z5030,Z1399,Z1399⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5814 u102 102),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 (R u48 Z3267 48) 63),Z6878,(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨Z684,Z4428,Z684,Z684⟩,⟨(R u100 Z1753 100),Z5170,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2652,(R (R Z6116 u24 24) u88 88),Z2652,Z2652⟩,⟨Z3506,Z7034,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3763,(R (R Z7401 u24 24) u88 88),(R Z163 u36 36)⟩,⟨Z917,Z4766,Z917,Z917⟩,⟨Z2102,(R Z5365 u86 86),Z2102,Z2102⟩,⟨Z2886,(R (R (R Z6398 u24 24) u88 88) u122 122),Z2886,Z2886⟩⟩,⟨⟨(R u79 Z328 79),Z4004,(R (R Z7666 u92 92) u122 122),(R u79 Z328 79)⟩,⟨(R Z1099 u24 24),(R Z4939 u86 86),(R Z1099 u24 24),(R Z1099 u24 24)⟩,⟨(R u48 (R u44 Z2255 44) 48),Z5650,(R u48 (R u44 Z2255 44) 48),(R u48 (R u44 Z2255 44) 48)⟩,⟨(R u127 Z3153 127),Z6713,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z512,Z4194,Z512,Z512⟩,⟨(R Z1471 u30 30),(R Z5057 u86 86),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2529 113),Z5854,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3318,(R Z6916 u122 122),Z3318,Z3318⟩⟩,⟨⟨Z712,(R Z4519 u102 102),Z712,Z712⟩,⟨(R u104 (R u100 Z1850 100) 104),(R (R Z5199 u86 86) u102 102),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u100 Z2690 100),(R Z6166 u122 122),(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3561,(R (R Z7093 u24 24) u88 88),Z3561,Z3561⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3589,(R Z7115 u92 92),(R u1 Z6 1)⟩,⟨Z719,Z4532,Z719,Z719⟩,⟨(R u100 Z1860 100),(R Z5205 u86 86),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2700,(R (R Z6177 u24 24) u88 88),Z2700,Z2700⟩⟩,⟨⟨Z172,Z3771,(R Z7411 u92 92),Z172⟩,⟨Z937,(R Z4775 u102 102),Z937,Z937⟩,⟨Z2112,(R (R Z5382 u86 86) u102 102),Z2112,Z2112⟩,⟨(R u104 Z2899 104),Z6414,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u79 Z341 79),Z4022,(R (R Z7684 u92 92) u122 122),(R u79 Z341 79)⟩,⟨(R Z1153 u24 24),(R Z4945 u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2303,(R Z5678 u102 102),Z2303,Z2303⟩,⟨(R u127 Z3166 127),(R Z6719 u92 92),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4218 u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1499,(R Z5064 u102 102),Z1499,Z1499⟩,⟨(R u113 Z2534 113),Z5872,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3324,Z6930,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3637,(R (R Z7205 u24 24) u88 88),(R u65 Z30 65)⟩,⟨(R u79 Z751 79),(R Z4618 u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1919 u102 102),Z5262,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2756,Z6228,Z2756,Z2756⟩⟩,⟨⟨(R u1 Z200 1),Z3830,(R (R (R Z7510 u24 24) u88 88) u92 92),(R u1 Z200 1)⟩,⟨Z972,Z4811,Z972,Z972⟩,⟨Z2144,(R Z5407 u86 86),Z2144,Z2144⟩,⟨Z2971,(R Z6470 u92 92),Z2971,Z2971⟩⟩,⟨⟨(R u104 Z392 104),(R Z4057 u86 86),(R Z7768 u122 122),(R u104 Z392 104)⟩,⟨(R Z1260 u26 26),Z4983,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2348,Z5732,Z2348,Z2348⟩,⟨(R u94 Z3219 94),Z6776,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u44 Z585 44),(R Z4288 u86 86),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5083 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2551 49),Z6018,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3392,Z6962,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3675,Z7253,(R u65 Z64 65)⟩,⟨(R u48 (R u15 Z768 15) 48),Z4688,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R Z1947 u40 40),Z5295,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z6302 u92 92),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨Z256,Z3878,(R (R Z7554 u24 24) u88 88),Z256⟩,⟨(R (R Z1017 u88 88) u92 92),Z4892,(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨Z2180,(R Z5478 u102 102),Z2180,Z2180⟩,⟨(R u127 Z3056 127),Z6578,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4114,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1357,Z5009,Z1357,Z1357⟩,⟨Z2368,(R Z5796 u102 102),Z2368,Z2368⟩,⟨(R u127 Z3255 127),Z6809,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4342,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5143,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2621 113),Z6078,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3464,Z7006,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3733,(R (R Z7310 u24 24) u88 88),(R u65 Z126 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4742 u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 (R u100 Z2063 100) 104),(R Z5326 u86 86),(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨(R u127 Z2852 127),(R (R Z6368 u24 24) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3971,(R Z7622 u122 122),(R (R Z299 u86 86) u102 102)⟩,⟨Z1064,Z4925,Z1064,Z1064⟩,⟨(R Z2236 u108 108),Z5602,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R (R (R Z3121 u92 92) u108 108) u122 122),Z6662,(R (R (R Z3121 u92 92) u108 108) u122 122),(R (R (R Z3121 u92 92) u108 108) u122 122)⟩⟩,⟨⟨(R u90 Z495 90),Z4168,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1404,Z5040,Z1404,Z1404⟩,⟨(R u49 Z2511 49),Z5821,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 (R u48 Z3272 48) 63),Z6893,(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R Z695 u30 30),Z4466,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R Z1787 u36 36),Z5181,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2671 u36 36),Z6134,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3527,(R (R Z7054 u24 24) u88 88),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3596,Z7131,(R u1 Z18 1)⟩,⟨(R u15 Z735 15),Z4544,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1873,Z5220,Z1873,Z1873⟩,⟨(R u113 Z2727 113),Z6184,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u100 Z176 100),Z3794,(R (R Z7491 u24 24) u88 88),(R u100 Z176 100)⟩,⟨Z949,Z4783,Z949,Z949⟩,⟨Z2121,(R (R Z5387 u86 86) u102 102),Z2121,Z2121⟩,⟨(R u49 Z2914 49),Z6434,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z349,Z4030,Z7739,Z349⟩,⟨Z1168,(R Z4950 u86 86),Z1168,Z1168⟩,⟨Z2326,Z5700,Z2326,Z2326⟩,⟨Z3194,Z6728,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z545 79),Z4242,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u94 (R u90 Z1532 90) 94),Z5068,(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩,⟨(R u113 Z2538 113),Z5962,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3328,Z6944,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3644,(R (R Z7212 u24 24) u88 88),(R u1 Z36 1)⟩,⟨(R u79 Z755 79),Z4640,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1929,(R Z5277 u102 102),Z1929,Z1929⟩,⟨Z2768,(R (R Z6240 u24 24) u88 88),Z2768,Z2768⟩⟩,⟨⟨(R u65 Z225 65),Z3843,(R (R Z7527 u24 24) u88 88),(R u65 Z225 65)⟩,⟨Z979,(R Z4840 u102 102),Z979,Z979⟩,⟨(R u44 Z2148 44),(R Z5417 u86 86),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R Z2989 u26 26),(R (R Z6490 u92 92) u122 122),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u1 Z408 1),Z4064,Z7805,(R u1 Z408 1)⟩,⟨(R u90 Z1268 90),Z4990,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u48 Z2352 48),Z5738,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u63 Z3234 63),Z6785,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z612 u92 92),(R Z4302 u86 86),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5093 u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2573 113),Z6034,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3399,(R Z6974 u92 92),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3684,Z7262,(R u65 Z68 65)⟩,⟨(R u79 Z789 79),Z4706,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1989,Z5301,Z1989,Z1989⟩,⟨(R u63 Z2811 63),Z6326,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z263,Z3882,(R (R (R Z7563 u24 24) u88 88) u122 122),Z263⟩,⟨(R (R Z1021 u88 88) u92 92),Z4908,(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨(R (R Z2186 u108 108) u122 122),Z5488,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R u127 Z3063 127),Z6590,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z470,(R Z4126 u86 86),Z470,Z470⟩,⟨Z1381,(R Z5022 u102 102),Z1381,Z1381⟩,⟨Z2393,(R Z5801 u102 102),Z2393,Z2393⟩,⟨(R u127 Z3259 127),(R Z6827 u92 92),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4350,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1729,(R Z5157 u102 102),Z1729,Z1729⟩,⟨(R u113 Z2632 113),(R Z6098 u122 122),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3489,Z7014,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3741,(R (R Z7318 u24 24) u88 88),(R u65 Z130 65)⟩,⟨(R Z885 u26 26),Z4749,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z2083,(R Z5349 u86 86),Z2083,Z2083⟩,⟨Z2870,(R (R Z6380 u24 24) u88 88),Z2870,Z2870⟩⟩,⟨⟨(R u15 Z308 15),Z3980,(R Z7649 u92 92),(R u15 Z308 15)⟩,⟨(R Z1072 u86 86),Z4930,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2241,(R Z5618 u102 102),Z2241,Z2241⟩,⟨(R u63 Z3125 63),(R Z6672 u122 122),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u90 Z499 90),Z4182,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1414,Z5045,Z1414,Z1414⟩,⟨(R u49 Z2518 49),Z5841,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3292 127),(R Z6905 u92 92),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z704,Z4488,Z704,Z704⟩,⟨(R u100 Z1798 100),Z5190,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u100 Z2679 100),Z6146,(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3538,(R (R (R Z7083 u24 24) u88 88) u92 92),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3616,Z7150,(R u65 Z22 65)⟩,⟨(R u79 Z743 79),Z4552,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1894,Z5244,Z1894,Z1894⟩,⟨(R u113 Z2738 113),Z6198,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u100 Z182 100),Z3810,(R (R Z7499 u24 24) u88 88),(R u100 Z182 100)⟩,⟨Z960,(R (R Z4790 u86 86) u102 102),Z960,Z960⟩,⟨Z2134,(R Z5395 u86 86),Z2134,Z2134⟩,⟨(R u49 Z2932 49),Z6444,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z375 u40 40),Z4042,Z7755,(R Z375 u40 40)⟩,⟨(R Z1177 u88 88),(R Z4957 u102 102),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2338,(R Z5719 u102 102),Z2338,Z2338⟩,⟨(R Z3201 u30 30),Z6746,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4262 u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u94 (R u90 Z1539 90) 94),(R Z5073 u86 86),(R u94 (R u90 Z1539 90) 94),(R u94 (R u90 Z1539 90) 94)⟩,⟨(R u49 Z2543 49),Z5978,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3352,(R (R Z6950 u24 24) u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3651,Z7221,(R u1 Z40 1)⟩,⟨(R u15 Z760 15),Z4656,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1933,(R Z5282 u102 102),Z1933,Z1933⟩,⟨Z2776,Z6264,Z2776,Z2776⟩⟩,⟨⟨(R u65 Z233 65),Z3854,(R (R Z7535 u24 24) u88 88),(R u65 Z233 65)⟩,⟨Z986,Z4857,Z986,Z986⟩,⟨(R u44 Z2152 44),Z5447,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u63 Z3024 63),Z6548,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4080,Z7815,(R u1 Z426 1)⟩,⟨(R u90 Z1322 90),Z4996,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u48 Z2359 48),Z5750,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u63 (R Z3247 u47 47) 63),(R (R (R Z6794 u24 24) u88 88) u92 92),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R (R Z616 u92 92) u108 108),(R Z4308 u86 86),(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,⟨(R (R Z1630 u24 24) u30 30),Z5120,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨Z2594,(R (R Z6048 u24 24) u88 88),Z2594,Z2594⟩,⟨Z3418,Z6992,Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z87,Z3699,Z7287,Z87⟩,⟨Z811,Z4731,Z811,Z811⟩,⟨(R (R Z2001 u40 40) u47 47),Z5310,(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨(R u63 Z2824 63),(R Z6346 u122 122),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z272,Z3895,(R Z7568 u92 92),Z272⟩,⟨Z1027,Z4914,Z1027,Z1027⟩,⟨(R u44 Z2191 44),Z5493,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u44 Z3081 44),(R Z6600 u122 122),(R u44 Z3081 44),(R u44 Z3081 44)⟩⟩,⟨⟨(R Z482 u26 26),Z4140,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R Z1390 u92 92),(R Z5027 u102 102),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R (R Z2398 u102 102) u112 112),(R Z5808 u102 102),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨Z3264,Z6859,Z3264,Z3264⟩⟩,⟨⟨Z669,Z4366,Z669,Z669⟩,⟨(R Z1736 u36 36),(R Z5162 u102 102),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2636 113),Z6110,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3496,(R Z7026 u122 122),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z155,Z3760,(R (R Z7342 u92 92) u122 122),Z155⟩,⟨(R u90 Z904 90),Z4757,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨Z2093,(R (R Z5354 u86 86) u102 102),Z2093,Z2093⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z6392 u24 24) u88 88),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z317 15),Z3990,(R Z7657 u92 92),(R u15 Z317 15)⟩,⟨Z1083,Z4935,Z1083,Z1083⟩,⟨(R u48 (R u44 Z2249 44) 48),Z5636,(R u48 (R u44 Z2249 44) 48),(R u48 (R u44 Z2249 44) 48)⟩,⟨(R u63 Z3140 63),(R Z6706 u122 122),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u90 Z504 90),(R Z4189 u86 86),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R Z1468 u30 30),Z5054,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u113 Z2526 113),Z5850,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3299 127),Z6913,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z708,Z4510,Z708,Z708⟩,⟨(R u104 (R u100 Z1845 100) 104),(R Z5195 u86 86),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u100 Z2685 100),Z6158,(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3553,(R (R Z7089 u24 24) u88 88),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3620,(R (R Z7174 u24 24) u88 88),(R u65 Z26 65)⟩,⟨(R u79 Z747 79),(R Z4596 u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1912,Z5255,Z1912,Z1912⟩,⟨(R u113 Z2745 113),Z6212,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u100 Z186 100),Z3823,(R (R (R Z7504 u24 24) u88 88) u92 92),(R u100 Z186 100)⟩,⟨Z966,(R Z4796 u86 86),Z966,Z966⟩,⟨(R u44 Z2138 44),(R Z5401 u86 86),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u113 Z2956 113),(R Z6458 u92 92),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4051,Z7764,(R (R Z379 u24 24) u40 40)⟩,⟨Z1235,Z4964,Z1235,Z1235⟩,⟨Z2343,(R Z5724 u102 102),Z2343,Z2343⟩,⟨(R u94 Z3212 94),Z6761,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u44 Z574 44),(R (R Z4278 u86 86) u102 102),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1553,(R (R Z5079 u86 86) u102 102),Z1553,Z1553⟩,⟨(R u49 Z2547 49),Z5998,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3372,(R (R Z6956 u24 24) u88 88),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3668,(R Z7236 u92 92),(R u1 Z44 1)⟩,⟨(R u15 Z764 15),Z4672,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1943,Z5290,Z1943,Z1943⟩,⟨(R Z2800 u102 102),(R Z6292 u122 122),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z244,Z3868,(R (R Z7542 u24 24) u88 88),Z244⟩,⟨Z999,Z4883,Z999,Z999⟩,⟨Z2156,Z5462,Z2156,Z2156⟩,⟨(R u127 Z3045 127),(R Z6566 u122 122),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4096,(R Z7850 u122 122),(R u65 Z441 65)⟩,⟨Z1343,Z5004,Z1343,Z1343⟩,⟨(R u48 Z2363 48),(R Z5791 u102 102),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u127 Z3251 127),(R (R Z6802 u24 24) u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4322,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5139 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2598 49),Z6064,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3455,Z6998,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3719,Z7294,(R u1 Z104 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4735 u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z2007 104),(R Z5316 u86 86),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u127 Z2840 127),(R (R (R Z6356 u24 24) u88 88) u92 92),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z295 u102 102),Z3927,Z7588,(R Z295 u102 102)⟩,⟨Z1046,Z4919,Z1046,Z1046⟩,⟨Z2229,Z5591,Z2229,Z2229⟩,⟨(R u44 Z3091 44),Z6624,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨Z486,(R Z4154 u102 102),Z486,Z486⟩,⟨Z1400,Z5033,Z1400,Z1400⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5815 u102 102),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3268 63),Z6881,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z689,Z4442,Z689,Z689⟩,⟨(R Z1763 u102 102),Z5175,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2665,Z6118,Z2665,Z2665⟩,⟨Z3510,(R Z7035 u122 122),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3764,(R (R Z7407 u24 24) u88 88),(R Z164 u36 36)⟩,⟨Z922,Z4767,Z922,Z922⟩,⟨Z2105,(R Z5366 u86 86),Z2105,Z2105⟩,⟨(R u104 Z2888 104),(R (R (R Z6400 u24 24) u88 88) u122 122),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u79 Z331 79),Z4006,(R Z7674 u92 92),(R u79 Z331 79)⟩,⟨(R (R Z1100 u24 24) u30 30),(R Z4940 u86 86),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨(R u48 (R u44 Z2261 44) 48),Z5652,(R u48 (R u44 Z2261 44) 48),(R u48 (R u44 Z2261 44) 48)⟩,⟨(R u127 Z3154 127),Z6714,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z513 15),Z4202,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u94 Z1478 94),Z5058,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u113 Z2530 113),Z5855,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3319,Z6917,Z3319,Z3319⟩⟩,⟨⟨(R u94 Z714 94),(R Z4520 u102 102),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z5200 u86 86),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨Z2691,(R Z6168 u122 122),Z2691,Z2691⟩,⟨Z3575,(R (R (R Z7094 u24 24) u88 88) u122 122),Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3591,(R Z7116 u92 92),(R u1 Z7 1)⟩,⟨(R u15 Z726 15),Z4534,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u104 (R u100 Z1863 100) 104),(R Z5206 u86 86),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u49 Z2706 49),(R (R Z6178 u24 24) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z173,Z3773,(R Z7432 u92 92),Z173⟩,⟨Z940,Z4778,Z940,Z940⟩,⟨Z2113,(R (R Z5383 u86 86) u102 102),Z2113,Z2113⟩,⟨(R u104 Z2902 104),Z6416,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u79 Z343 79),Z4024,(R Z7685 u92 92),(R u79 Z343 79)⟩,⟨(R Z1154 u24 24),(R Z4946 u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2317 u47 47),(R Z5679 u102 102),(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨Z3175,Z6721,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z539 79),Z4228,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u94 (R u90 Z1527 90) 94),Z5065,(R u94 (R u90 Z1527 90) 94),(R u94 (R u90 Z1527 90) 94)⟩,⟨(R u113 Z2535 113),Z5930,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3325,(R (R Z6932 u24 24) u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3639,(R (R Z7206 u24 24) u88 88),(R u65 Z32 65)⟩,⟨(R u79 Z752 79),(R Z4620 u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1920 u102 102),Z5265,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2761,(R Z6230 u122 122),Z2761,Z2761⟩⟩,⟨⟨(R u1 Z201 1),Z3831,(R (R (R (R Z7511 u24 24) u88 88) u92 92) u122 122),(R u1 Z201 1)⟩,⟨Z973,Z4827,Z973,Z973⟩,⟨Z2145,(R Z5409 u86 86),Z2145,Z2145⟩,⟨Z2977,(R Z6478 u92 92),Z2977,Z2977⟩⟩,⟨⟨(R u104 Z394 104),(R Z4058 u86 86),Z7774,(R u104 Z394 104)⟩,⟨(R u90 Z1262 90),Z4984,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u48 Z2349 48),Z5735,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u94 Z3223 94),(R (R Z6779 u24 24) u88 88),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨Z586,(R Z4290 u86 86),Z586,Z586⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5085 u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2568 113),Z6022,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3393,Z6965,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3677,Z7254,(R u65 Z65 65)⟩,⟨(R u79 Z785 79),Z4692,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z1948 u40 40),Z5296,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R (R Z2805 u86 86) u102 102),Z6312,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨Z258,Z3879,(R (R (R Z7556 u24 24) u88 88) u122 122),Z258⟩,⟨(R (R Z1018 u88 88) u92 92),Z4904,(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨(R (R Z2183 u108 108) u122 122),(R Z5479 u102 102),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R u127 Z3057 127),Z6580,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4116,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1361,Z5010,Z1361,Z1361⟩,⟨Z2380,(R Z5797 u102 102),Z2380,Z2380⟩,⟨(R u127 Z3256 127),Z6812,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4344,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5145,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2622 113),Z6080,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3465,Z7007,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3735,(R (R Z7311 u24 24) u88 88),(R u65 Z127 65)⟩,⟨Z864,Z4744,Z864,Z864⟩,⟨(R u104 Z2066 104),(R Z5341 u86 86),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z2855,(R (R Z6370 u24 24) u88 88),Z2855,Z2855⟩⟩,⟨⟨Z300,Z3974,Z7627,Z300⟩,⟨Z1065,Z4926,Z1065,Z1065⟩,⟨(R Z2237 u108 108),Z5605,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R (R Z3122 u92 92) u108 108),Z6666,(R (R Z3122 u92 92) u108 108),(R (R Z3122 u92 92) u108 108)⟩⟩,⟨⟨Z496,Z4170,Z496,Z496⟩,⟨Z1411,Z5041,Z1411,Z1411⟩,⟨(R u49 Z2512 49),Z5826,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u63 Z3273 63),Z6898,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z696 u30 30),Z4470,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R Z1788 u36 36),Z5182,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2672 u36 36),Z6136,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3528,Z7065,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3613,Z7133,(R u65 Z19 65)⟩,⟨(R u15 Z738 15),Z4546,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1874,Z5236,Z1874,Z1874⟩,⟨(R u113 Z2731 113),(R Z6186 u92 92),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u100 Z177 100),Z3797,(R (R Z7492 u24 24) u88 88),(R u100 Z177 100)⟩,⟨Z950,(R Z4784 u86 86),Z950,Z950⟩,⟨Z2130,(R (R Z5388 u86 86) u102 102),Z2130,Z2130⟩,⟨(R u49 Z2917 49),Z6436,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z353,Z4032,(R Z7740 u122 122),Z353⟩,⟨Z1171,(R Z4951 u86 86),Z1171,Z1171⟩,⟨Z2327,Z5705,Z2327,Z2327⟩,⟨Z3198,Z6729,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z550 79),Z4248,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u94 (R u90 Z1533 90) 94),Z5070,(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,⟨(R u113 Z2540 113),Z5970,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3335,(R (R Z6946 u24 24) u88 88),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3645,(R (R Z7213 u24 24) u88 88),(R u1 Z37 1)⟩,⟨(R u79 Z757 79),Z4644,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1930,(R Z5278 u102 102),Z1930,Z1930⟩,⟨Z2769,Z6244,Z2769,Z2769⟩⟩,⟨⟨(R u65 Z226 65),Z3847,(R (R Z7528 u24 24) u88 88),(R u65 Z226 65)⟩,⟨Z980,(R Z4850 u102 102),Z980,Z980⟩,⟨(R u44 Z2149 44),Z5432,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R Z2990 u26 26),(R (R Z6492 u92 92) u122 122),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u1 Z411 1),Z4070,Z7806,(R u1 Z411 1)⟩,⟨Z1287,Z4991,Z1287,Z1287⟩,⟨Z2356,Z5741,Z2356,Z2356⟩,⟨(R u63 Z3237 63),Z6789,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z613 u108 108),(R Z4305 u86 86),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1606,Z5095,Z1606,Z1606⟩,⟨(R u113 Z2574 113),Z6040,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3412,(R Z6979 u92 92),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3686,Z7268,(R u65 Z69 65)⟩,⟨(R u79 Z790 79),Z4726,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1990,Z5302,Z1990,Z1990⟩,⟨(R u63 Z2814 63),Z6328,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z264,Z3884,(R (R Z7564 u24 24) u88 88),Z264⟩,⟨(R (R Z1022 u88 88) u92 92),Z4909,(R (R Z1022 u88 88) u92 92),(R (R Z1022 u88 88) u92 92)⟩,⟨(R Z2187 u122 122),Z5489,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3068,Z6594,Z3068,Z3068⟩⟩,⟨⟨Z472,(R Z4128 u86 86),Z472,Z472⟩,⟨Z1382,(R Z5023 u102 102),Z1382,Z1382⟩,⟨(R (R Z2395 u102 102) u112 112),(R Z5802 u102 102),(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨(R u127 Z3260 127),Z6840,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4358,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1733 u36 36),(R Z5158 u102 102),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2633 113),(R Z6100 u122 122),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3491,(R Z7015 u122 122),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z139,Z3756,(R (R (R Z7319 u24 24) u88 88) u122 122),Z139⟩,⟨Z887,Z4750,Z887,Z887⟩,⟨Z2086,(R Z5350 u86 86),Z2086,Z2086⟩,⟨(R Z2880 u40 40),(R (R Z6386 u24 24) u88 88),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u15 Z309 15),Z3982,(R Z7650 u92 92),(R u15 Z309 15)⟩,⟨(R Z1074 u86 86),Z4931,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u48 (R u44 Z2243 44) 48),(R Z5623 u102 102),(R u48 (R u44 Z2243 44) 48),(R u48 (R u44 Z2243 44) 48)⟩,⟨(R u63 Z3127 63),Z6694,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z500,Z4184,Z500,Z500⟩,⟨(R Z1420 u26 26),Z5046,(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨(R u49 Z2521 49),Z5842,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u127 Z3294 127),Z6907,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u94 Z705 94),Z4492,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u100 Z1799 100),Z5191,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u100 Z2681 100),Z6148,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3540,(R (R Z7085 u24 24) u88 88),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3617,Z7159,(R u65 Z23 65)⟩,⟨(R u79 Z744 79),(R Z4590 u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1896,Z5245,Z1896,Z1896⟩,⟨(R u113 Z2739 113),Z6200,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u100 Z183 100),Z3813,(R (R (R Z7500 u24 24) u88 88) u122 122),(R u100 Z183 100)⟩,⟨Z961,(R Z4791 u86 86),Z961,Z961⟩,⟨Z2135,(R Z5396 u86 86),Z2135,Z2135⟩,⟨(R u113 Z2952 113),(R Z6446 u122 122),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4044,Z7757,(R (R Z376 u24 24) u40 40)⟩,⟨(R Z1179 u88 88),Z4959,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2339,(R Z5720 u102 102),Z2339,Z2339⟩,⟨(R Z3202 u30 30),Z6749,(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4266 u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u94 Z1542 94),(R Z5075 u86 86),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u49 Z2544 49),(R Z5982 u92 92),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3355,(R (R Z6951 u24 24) u88 88),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3661,(R Z7226 u122 122),(R u1 Z41 1)⟩,⟨(R u15 Z761 15),Z4662,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1934,(R Z5283 u102 102),Z1934,Z1934⟩,⟨Z2778,Z6272,Z2778,Z2778⟩⟩,⟨⟨(R u65 Z237 65),Z3861,(R (R Z7536 u24 24) u88 88),(R u65 Z237 65)⟩,⟨Z990,(R Z4869 u102 102),Z990,Z990⟩,⟨Z2153,Z5453,Z2153,Z2153⟩,⟨(R u63 Z3025 63),Z6556,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4086 u102 102),(R Z7817 u122 122),(R u65 Z434 65)⟩,⟨(R u94 (R u90 Z1331 90) 94),Z4999,(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨(R u48 Z2360 48),Z5751,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u127 Z3248 127),(R (R Z6796 u24 24) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R (R Z617 u92 92) u108 108),(R Z4310 u86 86),(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,⟨(R (R Z1657 u88 88) u92 92),Z5125,(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u49 Z2595 49),Z6050,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3420,Z6993,Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z88,Z3703,(R Z7291 u122 122),Z88⟩,⟨(R u49 (R u1 Z821 1) 49),Z4732,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R Z2002 u40 40) u47 47),Z5311,(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨(R u63 Z2826 63),(R Z6348 u122 122),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z275,Z3903,(R Z7569 u92 92),Z275⟩,⟨Z1031,Z4915,Z1031,Z1031⟩,⟨(R u44 Z2197 44),Z5497,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u44 Z3085 44),Z6608,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R Z483 u26 26),Z4142,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R Z1392 u92 92),(R Z5028 u102 102),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R Z2399 u102 102),(R Z5809 u102 102),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u63 Z3265 63),Z6861,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z671,Z4422,Z671,Z671⟩,⟨Z1737,(R Z5163 u102 102),Z1737,Z1737⟩,⟨Z2645,Z6112,Z2645,Z2645⟩,⟨Z3498,Z7031,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z158,Z3761,(R (R Z7398 u24 24) u88 88),Z158⟩,⟨(R u90 Z905 90),(R Z4759 u102 102),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z2095,(R Z5361 u86 86),Z2095,Z2095⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z6394 u24 24) u88 88),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z318 15),Z3998,(R Z7658 u92 92),(R u15 Z318 15)⟩,⟨Z1086,Z4936,Z1086,Z1086⟩,⟨(R u44 Z2252 44),Z5637,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u127 Z3151 127),(R Z6710 u122 122),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u90 Z505 90),(R Z4190 u86 86),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R Z1469 u30 30),Z5055,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u113 Z2527 113),Z5851,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R Z3316 u112 112),Z6914,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨Z710,(R Z4517 u102 102),Z710,Z710⟩,⟨(R u100 Z1847 100),(R Z5196 u86 86),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u100 Z2687 100),Z6162,(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3559,(R (R Z7091 u24 24) u88 88),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3632,(R (R Z7188 u24 24) u88 88),(R u65 Z27 65)⟩,⟨(R u79 Z748 79),(R Z4600 u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1913,Z5256,Z1913,Z1913⟩,⟨Z2750,Z6220,Z2750,Z2750⟩⟩,⟨⟨(R u100 Z187 100),Z3826,(R (R (R Z7506 u24 24) u88 88) u92 92),(R u100 Z187 100)⟩,⟨Z967,(R Z4797 u86 86),Z967,Z967⟩,⟨(R u44 Z2139 44),(R Z5402 u86 86),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u113 Z2958 113),(R Z6460 u92 92),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u104 Z383 104),Z4052,(R Z7765 u122 122),(R u104 Z383 104)⟩,⟨Z1247,Z4965,Z1247,Z1247⟩,⟨Z2344,Z5725,Z2344,Z2344⟩,⟨(R u94 Z3213 94),Z6762,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨Z579,(R (R Z4280 u86 86) u102 102),Z579,Z579⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5080 u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2548 49),Z6006,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3375,(R (R Z6957 u24 24) u88 88),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3670,(R (R Z7237 u92 92) u122 122),(R u1 Z45 1)⟩,⟨(R u48 (R u15 Z765 15) 48),Z4676,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨Z1944,Z5291,Z1944,Z1944⟩,⟨(R Z2801 u86 86),(R (R Z6294 u24 24) u88 88),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z247,Z3873,(R (R Z7543 u24 24) u88 88),Z247⟩,⟨Z1000,Z4886,Z1000,Z1000⟩,⟨Z2167,(R Z5473 u102 102),Z2167,Z2167⟩,⟨(R u127 Z3049 127),(R Z6568 u122 122),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4098,(R Z7852 u122 122),(R u65 Z446 65)⟩,⟨Z1344,Z5005,Z1344,Z1344⟩,⟨(R u48 Z2364 48),(R Z5793 u102 102),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u127 Z3252 127),(R (R Z6803 u24 24) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4326,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5140,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2606 49),Z6066,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3456,Z6999,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3724,(R Z7295 u92 92),(R u65 Z115 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4736,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u104 Z2009 104),(R (R Z5318 u86 86) u102 102),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z2841 127),(R (R Z6362 u24 24) u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3930,Z7591,(R (R Z296 u86 86) u102 102)⟩,⟨Z1048,Z4920,Z1048,Z1048⟩,⟨Z2230,(R Z5599 u102 102),Z2230,Z2230⟩,⟨Z3093,(R Z6626 u122 122),Z3093,Z3093⟩⟩,⟨⟨(R u90 Z488 90),(R Z4156 u102 102),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1401,Z5034,Z1401,Z1401⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5816 u102 102),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3269 63),Z6884,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z692 u30 30),Z4444,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1765,Z5176,Z1765,Z1765⟩,⟨(R Z2668 u36 36),Z6120,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3517,(R Z7036 u122 122),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3765,(R (R Z7408 u24 24) u88 88),(R Z165 u36 36)⟩,⟨Z924,(R Z4768 u86 86),Z924,Z924⟩,⟨Z2107,(R Z5370 u86 86),Z2107,Z2107⟩,⟨(R u104 Z2891 104),(R Z6402 u92 92),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u79 Z334 79),Z4008,(R Z7676 u92 92),(R u79 Z334 79)⟩,⟨(R (R Z1102 u24 24) u30 30),(R Z4941 u86 86),(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨(R u44 (R Z2266 u36 36) 44),Z5661,(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨(R u127 Z3162 127),Z6715,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z517 15),Z4206,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u94 Z1480 94),Z5060,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2531 113),Z5856,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3320,(R (R Z6918 u24 24) u88 88),Z3320,Z3320⟩⟩,⟨⟨Z715,Z4522,Z715,Z715⟩,⟨(R u100 Z1854 100),(R Z5201 u86 86),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u100 Z2692 100),Z6172,(R u100 Z2692 100),(R u100 Z2692 100)⟩,⟨Z3578,Z7104,Z3578,Z3578⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33707 ok33707)
