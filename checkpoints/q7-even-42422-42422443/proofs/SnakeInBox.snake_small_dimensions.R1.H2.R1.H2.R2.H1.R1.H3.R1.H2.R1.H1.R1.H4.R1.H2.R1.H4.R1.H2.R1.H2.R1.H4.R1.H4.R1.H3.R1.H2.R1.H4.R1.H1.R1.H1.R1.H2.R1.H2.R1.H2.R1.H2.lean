import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s33019 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195173) (lf 945857084065988664) (lf 57349)) (node (lf 121508719730837) (lf 1116976278524985368) (lf 121508719730837) (lf 121508719730837)) (node (lf 56630687883271) (lf 8855365006862502707272) (lf 56630687883271) (lf 56630687883271)) (node (lf 1892455) (lf 6936642379230459625480) (lf 1892455) (lf 1892455))) (node (node (lf 110511187370119) (lf 3293523) (lf 110511187370119) (lf 110511187370119)) (node (lf 2751782921) (lf 113260167282716) (lf 2751782921) (lf 2751782921)) (node (lf 100344827939109294114947084) (lf 122606687084582) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129856946281) (lf 666609716033650700) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7600842263877932630150) (lf 3416479) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 64325255864341) (lf 918844280247222312) (lf 64325255864341) (lf 64325255864341)) (node (lf 1810643) (lf 1099000914557960212) (lf 1810643) (lf 1810643)) (node (lf 8121147497) (lf 7453313349478921994260) (lf 8121147497) (lf 8121147497))) (node (node (lf 12282159239) (lf 1080943082922639376) (lf 12282159239) (lf 12282159239)) (node (lf 1531963) (lf 117661435084876) (lf 1531963) (lf 1531963)) (node (lf 12839492374438441861148) (lf 122608834707526) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2056439) (lf 7453313361573549899818) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1335435) (lf 3506479) (lf 103361072988220) (lf 1335435)) (node (lf 1319063) (lf 7896017195049270280216) (lf 1319063) (lf 1319063)) (node (lf 1035941177416278150) (lf 9298276015816687157320) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 62129453998121) (lf 6936741458422261956616) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 5033517067) (lf 3342685) (lf 5033517067) (lf 5033517067)) (node (lf 1053944579064422562) (lf 8265042150715703230492) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 131405532717199) (lf 1004418174752014344) (lf 131405532717199) (lf 131405532717199)) (node (lf 111830139851395719213236274) (lf 8117369110137863028748) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 5570207763) (lf 548904) (lf 5570207763) (lf 5570207763)) (node (lf 846777897163571348) (lf 1008919572671741992) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 1108007568553951382) (lf 1004406082405629994) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056315) (lf 909808493958610964) (lf 2056315) (lf 2056315))) (node (node (lf 101715094446217) (lf 7600869285471334072336) (lf 101715094446217) (lf 101715094446217)) (node (lf 1126003273486450842) (lf 131956025983066) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 139103053652125) (lf 111057654505546) (lf 139103053652125) (lf 139103053652125)) (node (lf 17249050849) (lf 828760195219259442) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1105927) (lf 3522875) (lf 1098987168515063878) (lf 1105927)) (node (lf 10805813401) (lf 8265060162915189489688) (lf 10805813401) (lf 10805813401)) (node (lf 1663051) (lf 9298167931624653324364) (lf 1663051) (lf 1663051)) (node (lf 16040943819) (lf 8117396129536604045320) (lf 16040943819) (lf 16040943819))) (node (node (lf 9887580933094851559428) (lf 3211625) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1974447) (lf 8855419025868775440412) (lf 1974447) (lf 1974447)) (node (lf 53331750395977) (lf 76972189941772) (lf 53331750395977) (lf 53331750395977)) (node (lf 13724918087124272316468) (lf 9002857861673805905932) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 83417800140907063963435012) (lf 16912769148) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 135802102669479) (lf 112161863598126) (lf 135802102669479) (lf 135802102669479)) (node (lf 1794139) (lf 1004418177570586674) (lf 1794139) (lf 1794139)) (node (lf 68727732019261) (lf 6936777503711955402790) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 12550643867) (lf 9298077826646756917264) (lf 12550643867) (lf 12550643867)) (node (lf 12685058205) (lf 8855337974269622157364) (lf 12685058205) (lf 12685058205)) (node (lf 140752589668572) (lf 134148203995216) (lf 140752589668572) (lf 140752589668572)) (node (lf 3408135) (lf 945853783786258482) (lf 3408135) (lf 3408135)))) (node (node (node (lf 7305658333200028598407) (lf 3391821) (lf 1098993765584830546) (lf 7305658333200028598407)) (node (lf 1315106070263562244) (lf 9150593950447406153752) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 1053962173398221003) (lf 9150566962934502342742) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 7584211051) (lf 9002920909869565952008) (lf 7584211051) (lf 7584211051))) (node (node (lf 1140973579) (lf 3506545) (lf 1140973579) (lf 1140973579)) (node (lf 6863008549520194945170) (lf 14362001448) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 63228026216531) (lf 846758100181942292) (lf 63228026216531) (lf 63228026216531)) (node (lf 8121147447) (lf 6936723450620822208532) (lf 8121147447) (lf 8121147447))) (node (node (lf 99516339626117) (lf 7526956208386795044880) (lf 99516339626117) (lf 99516339626117)) (node (lf 31339638497305) (lf 123157516910646) (lf 31339638497305) (lf 31339638497305)) (node (lf 9224371956933029675162) (lf 101162318291000) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153060609606975708) (lf 7748479278952925855782) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 51131384569869) (lf 9298239956233342550032) (lf 51131384569869) (lf 51131384569869)) (node (lf 581699) (lf 8855355989767643299894) (lf 581699) (lf 581699)) (node (lf 1876131) (lf 7248609375) (lf 1876131) (lf 1876131)) (node (lf 3195157) (lf 891813886658396216) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 90119) (lf 3326245) (lf 101162318364728) (lf 90119)) (node (lf 8117414157133615939732) (lf 100065759117336) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 98531217821732469624815622) (lf 8265105225299742343240) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047274535) (lf 666607518621007880) (lf 7047274535) (lf 7047274535))) (node (node (lf 110511187435657) (lf 3227993) (lf 110511187435657) (lf 110511187435657)) (node (lf 57727112241161) (lf 131951865233436) (lf 57727112241161) (lf 57727112241161)) (node (lf 121509793849485) (lf 1004384089891045384) (lf 121509793849485) (lf 121509793849485)) (node (lf 13577312605488510992464) (lf 666609717912698892) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10035389081661512728588) (lf 3383707) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 7852171285) (lf 1008916274136809512) (lf 7852171285) (lf 7852171285)) (node (lf 16443400341) (lf 1004406082137194534) (lf 16443400341) (lf 16443400341)) (node (lf 8121131065) (lf 828743702544842772) (lf 8121131065) (lf 8121131065))) (node (node (lf 1253401) (lf 98965710602256) (lf 1253401) (lf 1253401)) (node (lf 94905178124558541550665754) (lf 136353133035596) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14832853197) (lf 1004423676470984774) (lf 14832853197) (lf 14832853197)) (node (lf 2023647) (lf 909820588586516522) (lf 2023647) (lf 2023647)))) (node (node (node (lf 872488965) (lf 3309875) (lf 990895279094595644) (lf 872488965)) (node (lf 1269903) (lf 9150395792063801491480) (lf 1269903) (lf 1269903)) (node (lf 5436416071) (lf 9150512914241415659596) (lf 5436416071) (lf 5436416071)) (node (lf 108807456308923179341512744) (lf 765686710691774472) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 13624254603) (lf 3440993) (lf 13624254603) (lf 13624254603)) (node (lf 1433647) (lf 7896125283639350624284) (lf 1433647) (lf 1433647)) (node (lf 1071978770998018190) (lf 122604674154504) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16443662515) (lf 828739302619283468) (lf 16443662515) (lf 16443662515))) (node (node (lf 10403094675) (lf 11678277678) (lf 10403094675) (lf 10403094675)) (node (lf 1098981675319574676) (lf 1080981565829988392) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 8120967255) (lf 122606955659306) (lf 8120967255) (lf 8120967255)) (node (lf 16980599027) (lf 81370840432660) (lf 16980599027) (lf 16980599027))) (node (node (lf 828750302635278484) (lf 7527172381168909221904) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 33539064504349) (lf 136354475212896) (lf 33539064504349) (lf 33539064504349)) (node (lf 778331) (lf 1098989367538212938) (lf 778331) (lf 778331)) (node (lf 2105593) (lf 846774593460338738) (lf 2105593) (lf 2105593)))) (node (node (node (lf 4764917767) (lf 3547567) (lf 945866979402203210) (lf 4764917767)) (node (lf 10805780625) (lf 8265069170114444247064) (lf 10805780625) (lf 10805780625)) (node (lf 99739700883462732043010058) (lf 8043744299713359953998) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15772246187) (lf 7453331357280361742344) (lf 15772246187) (lf 15772246187))) (node (node (lf 86321394720907) (lf 3342697) (lf 86321394720907) (lf 86321394720907)) (node (lf 32439284441139) (lf 9150593952646429409308) (lf 32439284441139) (lf 32439284441139)) (node (lf 53331750395921) (lf 990868890211549196) (lf 53331750395921) (lf 53331750395921)) (node (lf 16980549875) (lf 76972793921548) (lf 16980549875) (lf 16980549875))) (node (node (lf 10182836931262867980292) (lf 927853684363739212) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 828762948696850582) (lf 100067638165556) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 50033349713947) (lf 97863783407666) (lf 50033349713947) (lf 50033349713947)) (node (lf 68727329366077) (lf 6936804525309719674918) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12550627467) (lf 8855364976076177129488) (lf 12550627467) (lf 12550627467)) (node (lf 1135011022429913244) (lf 8265060178308352278580) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 140752589668512) (lf 115455701016658) (lf 140752589668512) (lf 140752589668512)) (node (lf 3293449) (lf 1098976173398556722) (lf 3293449) (lf 3293449)))) (node (node (node (lf 22541666230281) (lf 3490127) (lf 22541666230281) (lf 22541666230281)) (node (lf 56627600613383) (lf 10469310492) (lf 56627600613383) (lf 56627600613383)) (node (lf 1053962173398212746) (lf 9298167937122211463254) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 7449731119) (lf 74774039101448) (lf 7449731119) (lf 7449731119))) (node (node (lf 3154239495) (lf 3195253) (lf 3154239495) (lf 3154239495)) (node (lf 8929061901273685835922) (lf 16643981352) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12470404365078690807826) (lf 1004413777510744084) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16712130803) (lf 6789167512429386874900) (lf 16712130803) (lf 16712130803))) (node (node (lf 1237015) (lf 8855121781696298680336) (lf 1237015) (lf 1237015)) (node (lf 11511308765289750364200) (lf 123157785346106) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 53332555817037) (lf 909830485197799484) (lf 53332555817037) (lf 53332555817037)) (node (lf 1139548161054572732) (lf 9002857875967457067046) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 86322065875085) (lf 8043483061248158040088) (lf 86322065875085) (lf 86322065875085)) (node (lf 15369609417) (lf 9298059835337991585850) (lf 15369609417) (lf 15369609417)) (node (lf 1990891) (lf 134148204101727) (lf 1990891) (lf 1990891)) (node (lf 3326229) (lf 9002902921859335503928) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1106053) (lf 3162411) (lf 8117459208518689669180) (lf 1106053)) (node (lf 270351) (lf 113259898847256) (lf 270351) (lf 270351)) (node (lf 113812943986823) (lf 8265123239698251857992) (lf 113812943986823) (lf 113812943986823)) (node (lf 16577781959) (lf 6567788562548890320904) (lf 16577781959) (lf 16577781959))) (node (node (lf 900803497552822404) (lf 3391835) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 57728185999369) (lf 7527082315773431414812) (lf 57728185999369) (lf 57728185999369)) (node (lf 44535523139655) (lf 1004403881100640264) (lf 44535523139655) (lf 44535523139655)) (node (lf 17181843694) (lf 6936723446222775697420) (lf 17181843694) (lf 17181843694))) (node (node (lf 9731956873) (lf 3539327) (lf 9731956873) (lf 9731956873)) (node (lf 134702591025331) (lf 927853678659469352) (lf 134702591025331) (lf 134702591025331)) (node (lf 2007189) (lf 1004418176765280294) (lf 2007189) (lf 2007189)) (node (lf 136905775554745) (lf 846758099175309332) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 3825410069) (lf 119856431841296) (lf 3825410069) (lf 3825410069)) (node (lf 103916399583387) (lf 131955220676686) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101305037) (lf 122608834936902) (lf 15101305037) (lf 15101305037)) (node (lf 8658067577) (lf 93465736773674) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 106501) (lf 3473719) (lf 1098981670956892220) (lf 106501)) (node (lf 1826959) (lf 7896107267041817853976) (lf 1826959) (lf 1826959)) (node (lf 4899528713) (lf 9150548943038434689100) (lf 4899528713) (lf 4899528713)) (node (lf 1925227) (lf 7305712368694143107080) (lf 1925227) (lf 1925227))) (node (node (lf 13624369291) (lf 3539297) (lf 13624369291) (lf 13624369291)) (node (lf 11745452175) (lf 9298077833243826683932) (lf 11745452175) (lf 11745452175)) (node (lf 62127843434573) (lf 1098953083654496264) (lf 62127843434573) (lf 62127843434573)) (node (lf 9224480056519836713138) (lf 828739304498331660) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14161207443) (lf 13691543628) (lf 14161207443) (lf 14161207443)) (node (lf 93694038668630720082395158) (lf 1135026961187029032) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8120885273) (lf 122606955855914) (lf 8120885273) (lf 8120885273)) (node (lf 16846315739) (lf 990873289130475540) (lf 16846315739) (lf 16846315739))) (node (node (lf 1269787) (lf 8855337954478412857360) (lf 1269787) (lf 1269787)) (node (lf 1423171021246464028) (lf 138555109113976) (lf 1423171021246464028) (lf 1423171021246464028)) (node (lf 1827035) (lf 120952453726271) (lf 1827035) (lf 1827035)) (node (lf 3162371) (lf 7748524321546269409330) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10134560903) (lf 3260743) (lf 115455700910160) (lf 10134560903)) (node (lf 15100813457) (lf 8265105198911463276568) (lf 15100813457) (lf 15100813457)) (node (lf 120410416455883) (lf 8265123242996786741326) (lf 120410416455883) (lf 120410416455883)) (node (lf 68727060930637) (lf 846751503716155400) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 112710479126669) (lf 3260781) (lf 112710479126669) (lf 112710479126669)) (node (lf 11289920815357093109778) (lf 9298275991627431346204) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 62127843385361) (lf 76973062479884) (lf 62127843385361) (lf 62127843385361)) (node (lf 16712114357) (lf 990868890815528972) (lf 16712114357) (lf 16712114357))) (node (node (lf 10268876947) (lf 1080977171206242382) (lf 10268876947) (lf 10268876947)) (node (lf 1107986125593821334) (lf 113261777895476) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 104576584825607806998102042) (lf 1004406083345154104) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 114852675792889672658419772) (lf 7748461264554416341030) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1286173) (lf 8855401004873196158992) (lf 1286173) (lf 1286173)) (node (lf 1548473) (lf 8855364995867386429492) (lf 1548473) (lf 1548473)) (node (lf 876647) (lf 1098993765584724050) (lf 876647) (lf 876647)) (node (lf 3260685) (lf 990889781804892210) (lf 3260685) (lf 3260685)))) (node (node (node (lf 79790579942186610048679940) (lf 3244369) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 10847144912192706764806) (lf 1116978477548240924) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 44535388921869) (lf 9150593986731289870426) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175194287) (lf 9003001974662858768392) (lf 16175194287) (lf 16175194287))) (node (node (lf 9731956871) (lf 3252619) (lf 9731956871) (lf 9731956871)) (node (lf 64325255864371) (lf 963869282075574312) (lf 64325255864371) (lf 64325255864371)) (node (lf 14698602707) (lf 1004418175557320724) (lf 14698602707) (lf 14698602707)) (node (lf 16577880279) (lf 6936777493816350752788) (lf 16577880279) (lf 16577880279))) (node (node (lf 5838659591) (lf 8264843985735028801552) (lf 5838659591) (lf 5838659591)) (node (lf 12416639129) (lf 113263120072776) (lf 12416639129) (lf 12416639129)) (node (lf 51133398229021) (lf 1004423675799896124) (lf 51133398229021) (lf 51133398229021)) (node (lf 1056831) (lf 91266713518118) (lf 1056831) (lf 1056831))) (node (node (lf 121506572230797) (lf 10200875032) (lf 121506572230797) (lf 121506572230797)) (node (lf 1679493) (lf 8043699260418551283784) (lf 1679493) (lf 1679493)) (node (lf 1876069) (lf 6789032397843495747592) (lf 1876069) (lf 1876069)) (node (lf 3490077) (lf 909828287046959160) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1138823) (lf 3359023) (lf 909830484191166524) (lf 1138823)) (node (lf 188431) (lf 131951596797976) (lf 188431) (lf 188431)) (node (lf 118211393151111) (lf 8855446071655795523656) (lf 118211393151111) (lf 118211393151111)) (node (lf 66528037642343) (lf 8117315064743311228936) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 2885787659) (lf 3195229) (lf 2885787659) (lf 2885787659)) (node (lf 102816082649227) (lf 7527172387765978988572) (lf 102816082649227) (lf 102816082649227)) (node (lf 100949364644900102929465358) (lf 1004413776705437704) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7852679251) (lf 765688907835981836) (lf 7852679251) (lf 7852679251))) (node (node (lf 10805715081) (lf 10939990040) (lf 10805715081) (lf 10805715081)) (node (lf 103916265447573) (lf 1080976068271767592) (lf 103916265447573) (lf 103916265447573)) (node (lf 7986667591) (lf 91266713640998) (lf 7986667591) (lf 7986667591)) (node (lf 1153058410315284664) (lf 846758101054357524) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 101715094462613) (lf 138548129792016) (lf 101715094462613) (lf 101715094462613)) (node (lf 138001260109979) (lf 131955757547606) (lf 138001260109979) (lf 138001260109979)) (node (lf 139103322218653) (lf 122609103142986) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658034785) (lf 7305739413381651562546) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1122437) (lf 3359035) (lf 108858899562566) (lf 1122437)) (node (lf 6509830173) (lf 9150485864056349065240) (lf 6509830173) (lf 6509830173)) (node (lf 57729796874249) (lf 9150566957436944203852) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315742763) (lf 801715507710803976) (lf 7315742763) (lf 7315742763))) (node (node (lf 42332338626571) (lf 3260771) (lf 42332338626571) (lf 42332338626571)) (node (lf 96218744414351) (lf 8265105201110486532124) (lf 96218744414351) (lf 96218744414351)) (node (lf 44535523123217) (lf 1004393985764278284) (lf 44535523123217) (lf 44535523123217)) (node (lf 68727597867061) (lf 7748479264659274694668) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 7748434236364146507923) (lf 15033720928) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107957927) (lf 1117024657037197352) (lf 101717107957927) (lf 101717107957927)) (node (lf 8120770585) (lf 1004411580500721714) (lf 8120770585) (lf 8120770585)) (node (lf 16846119099) (lf 6789167522324991524902) (lf 16846119099) (lf 16846119099))) (node (node (lf 3959644171) (lf 7896125277042280857616) (lf 3959644171) (lf 3959644171)) (node (lf 12685107381) (lf 7600959377255090946100) (lf 12685107381) (lf 12685107381)) (node (lf 6510321745) (lf 6980100176) (lf 6510321745) (lf 6510321745)) (node (lf 3227907) (lf 7748542335944778924082) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13355835527) (lf 3195211) (lf 7248609360) (lf 13355835527)) (node (lf 1466531) (lf 8265123213309972791320) (lf 1466531) (lf 1466531)) (node (lf 120410282221707) (lf 9150666037728258162766) (lf 120410282221707) (lf 120410282221707)) (node (lf 13429788193594314408012) (lf 891787500258377736) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 918813498284261508) (lf 3375473) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 102816485367955) (lf 12482723880) (lf 102816485367955) (lf 102816485367955)) (node (lf 101553901283135817486237712) (lf 1004393986301149204) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 9298276040563618513076) (lf 1098955282677825548) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 99516339658901) (lf 1080987066810892384) (lf 99516339658901) (lf 99516339658901)) (node (lf 66524279136309) (lf 131953475846196) (lf 66524279136309) (lf 66524279136309)) (node (lf 138003407855819) (lf 122607895183416) (lf 138003407855819) (lf 138003407855819)) (node (lf 114852675792886373586534460) (lf 9002839861568947552294) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 33537319477261) (lf 8855446040869469945872) (lf 33537319477261) (lf 33537319477261)) (node (lf 2105533) (lf 9298140896832749518900) (lf 2105533) (lf 2105533)) (node (lf 13060808272824844976194) (lf 120953527591004) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 3457297) (lf 846777890384609336) (lf 3457297) (lf 3457297)))) (node (node (node (lf 79791760605869320014209030) (lf 3162451) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1035923583015338118) (lf 100066027552796) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 59929625501773) (lf 9298276025712291807322) (lf 59929625501773) (lf 59929625501773)) (node (lf 16040911023) (lf 6567707499954620760076) (lf 16040911023) (lf 16040911023))) (node (node (lf 13892706443) (lf 3187075) (lf 13892706443) (lf 13892706443)) (node (lf 64324987412501) (lf 900819985864507432) (lf 64324987412501) (lf 64324987412501)) (node (lf 14698569875) (lf 122605479460884) (lf 14698569875) (lf 14698569875)) (node (lf 16577650871) (lf 801722104780570644) (lf 16577650871) (lf 16577650871))) (node (node (lf 12282175639) (lf 900799095143464976) (lf 12282175639) (lf 12282175639)) (node (lf 16711622837) (lf 131954818023496) (lf 16711622837) (lf 16711622837)) (node (lf 68725987057693) (lf 1098981670956818492) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105595) (lf 91266713714726) (lf 2105595) (lf 2105595))) (node (node (lf 103914654638221) (lf 927825091356852248) (lf 103914654638221) (lf 103914654638221)) (node (lf 47834058006599) (lf 9298077857433082495048) (lf 47834058006599) (lf 47834058006599)) (node (lf 7852630117) (lf 6124985639985762959368) (lf 7852630117) (lf 7852630117)) (node (lf 3473695) (lf 101162049732664) (lf 3473695) (lf 3473695)))))) (node (node (node (node (node (lf 90117) (lf 3227941) (lf 990893080071340088) (lf 90117)) (node (lf 121508719730829) (lf 1134990677302902808) (lf 121508719730829) (lf 121508719730829)) (node (lf 98531217821735768226848834) (lf 9150512912042392404040) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7449944167) (lf 7305577260705321746440) (lf 7449944167) (lf 7449944167))) (node (node (lf 84122371432581) (lf 3342675) (lf 84122371432581) (lf 84122371432581)) (node (lf 7046766631) (lf 117658213859356) (lf 7046766631) (lf 7046766631)) (node (lf 12249124504285802504204) (lf 630578720997998600) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 70926084186217) (lf 7748299120674179547148) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1187857) (lf 3441021) (lf 1187857) (lf 1187857)) (node (lf 4094074901) (lf 927851479636181032) (lf 4094074901) (lf 4094074901)) (node (lf 14832787605) (lf 1004396186532397094) (lf 14832787605) (lf 14832787605)) (node (lf 8658034805) (lf 828743700665794580) (lf 8658034805) (lf 8658034805))) (node (node (lf 14429642887) (lf 1116971880478474256) (lf 14429642887) (lf 14429642887)) (node (lf 33539064487979) (lf 119860458373196) (lf 33539064487979) (lf 33539064487979)) (node (lf 105181121531399715726917660) (lf 945864779774967878) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 2056431) (lf 828755795293700138) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1335443) (lf 3522863) (lf 103361341423676) (lf 1335443)) (node (lf 1319055) (lf 8043591147639215128600) (lf 1319055) (lf 1319055)) (node (lf 1035945575462789254) (lf 7896134317226884448332) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 66527500509225) (lf 7305676339897124077576) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 9597722763) (lf 3318163) (lf 9597722763) (lf 9597722763)) (node (lf 1053937981793255562) (lf 8855337961075482624028) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1071978770998051014) (lf 990866691188293640) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16577896691) (lf 9002812825677532119052) (lf 16577896691) (lf 16577896691))) (node (node (lf 5570256915) (lf 112161125400616) (lf 5570256915) (lf 5570256915)) (node (lf 1098981675520925874) (lf 1080977167783411752) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1108007568553853078) (lf 1004411579963850794) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8389615707) (lf 909808495569223700) (lf 8389615707) (lf 8389615707))) (node (node (lf 101715631349897) (lf 8264952072126085890064) (lf 101715631349897) (lf 101715631349897)) (node (lf 1126003273486385306) (lf 136354072559706) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 9298167940976811278492) (lf 122609103339594) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 2105597) (lf 9002839868166017318962) (lf 2105597) (lf 2105597)))) (node (node (node (lf 2617319431) (lf 3244349) (lf 990902974870585418) (lf 2617319431)) (node (lf 10805813393) (lf 8855355973274968883224) (lf 10805813393) (lf 10805813393)) (node (lf 50033081294923) (lf 9150666036628746534988) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040943787) (lf 828737105206640648) (lf 16040943787) (lf 16040943787))) (node (node (lf 81000833945388945089052676) (lf 3228009) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1974417) (lf 9150566931048665137180) (lf 1974417) (lf 1974417)) (node (lf 62127843418185) (lf 122604942393356) (lf 62127843418185) (lf 62127843418185)) (node (lf 13724936101522781798452) (lf 891789697402585100) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10182728842672787832836) (lf 963880282359513160) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 135802102669463) (lf 113261375242286) (lf 135802102669463) (lf 135802102669463)) (node (lf 51133398278219) (lf 990889780932476978) (lf 51133398278219) (lf 51133398278219)) (node (lf 70926889558077) (lf 801731998506172454) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 14698127515) (lf 7896134284241535614992) (lf 14698127515) (lf 14698127515)) (node (lf 16980091061) (lf 9298059832039456702516) (lf 16980091061) (lf 16980091061)) (node (lf 123709958095008) (lf 134155384815696) (lf 123709958095008) (lf 123709958095008)) (node (lf 3457287) (lf 990889780731052082) (lf 3457287) (lf 3457287)))) (node (node (node (lf 1122313) (lf 3359055) (lf 1098999263142936668) (lf 1122313)) (node (lf 160535408967684) (lf 9298167903037351002136) (lf 160535408967684) (lf 160535408967684)) (node (lf 981897982156300426) (lf 9298140915524447191126) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 7584211023) (lf 945830694042075144) (lf 7584211023) (lf 7584211023))) (node (node (lf 1140973575) (lf 3539313) (lf 1140973575) (lf 1140973575)) (node (lf 8929061901273753084066) (lf 14630469672) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 50033618214931) (lf 1004406080929234964) (lf 50033618214931) (lf 50033618214931)) (node (lf 7986798679) (lf 747678907372978196) (lf 7986798679) (lf 7986798679))) (node (node (lf 10537312389) (lf 7600743184681767469072) (lf 10537312389) (lf 10537312389)) (node (lf 66524279119913) (lf 131953610063926) (lf 66524279119913) (lf 66524279119913)) (node (lf 9224371956933029609626) (lf 122607895412792) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1153060609606975676) (lf 8117414160427787976742) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 85837127537679366701088780) (lf 85772107743256) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 614467) (lf 8265105215404137693238) (lf 614467) (lf 614467)) (node (lf 1925351) (lf 14966161512) (lf 1925351) (lf 1925351)) (node (lf 3227925) (lf 8117459206319666413624) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 155655) (lf 3162407) (lf 1098979471933636664) (lf 155655)) (node (lf 8117414157133615939724) (lf 102264782405656) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 98531217821735768159698950) (lf 8855401035659521736776) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 6912794663) (lf 666607518889443336) (lf 6912794663) (lf 6912794663))) (node (node (lf 684626317392527492) (lf 3277145) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 3825541129) (lf 136349911810076) (lf 3825541129) (lf 3825541129)) (node (lf 14832738445) (lf 1004393985495842824) (lf 14832738445) (lf 14832738445)) (node (lf 13577380161132323242064) (lf 9002677717688710758412) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 10035389081661512728584) (lf 3408255) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 93091568025198314593337364) (lf 1080973869248479272) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 2007261) (lf 1004411579695415334) (lf 2007261) (lf 2007261)) (node (lf 8658034793) (lf 9002839851673342902292) (lf 8658034793) (lf 8658034793))) (node (node (lf 1677910037) (lf 109960827043856) (lf 1677910037) (lf 1677910037)) (node (lf 103916399648939) (lf 138552156323916) (lf 103916399648939) (lf 103916399648939)) (node (lf 16980353243) (lf 108858631249990) (lf 16980353243) (lf 16980353243)) (node (lf 1958111) (lf 9002920928561263624234) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1409359877) (lf 3375413) (lf 990895279363031100) (lf 1409359877)) (node (lf 1826971) (lf 9297969744653746339864) (lf 1826971) (lf 1826971)) (node (lf 57729796874311) (lf 8043744298613848326220) (lf 57729796874311) (lf 57729796874311)) (node (lf 108807751456828358694338600) (lf 9002776794681489833992) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 11476787339) (lf 3473761) (lf 11476787339) (lf 11476787339)) (node (lf 11142328850567594852366) (lf 8043699236229295472668) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8781650092016033906830) (lf 74774039224328) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577880243) (lf 7748461250260765179916) (lf 16577880243) (lf 16577880243))) (node (node (lf 12013707411) (lf 12080930868) (lf 12013707411) (lf 12013707411)) (node (lf 1098981675520925844) (lf 1117010363385823272) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 6510272537) (lf 1004418177033715754) (lf 6510272537) (lf 6510272537)) (node (lf 16980599019) (lf 81371108868116) (lf 16980599019) (lf 16980599019))) (node (node (lf 828746454143238280) (lf 7600959357463881646096) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 68723570860085) (lf 138553498501216) (lf 68723570860085) (lf 68723570860085)) (node (lf 778327) (lf 1099000918181838922) (lf 778327) (lf 778327)) (node (lf 17248952545) (lf 846774593728774194) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 4765048839) (lf 3162439) (lf 990902975675990090) (lf 4765048839)) (node (lf 1319065) (lf 8855364980474223640600) (lf 1319065) (lf 1319065)) (node (lf 99740291179273090748661770) (lf 8265105228598277226574) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1126030764498567338) (lf 846751502105542664) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 112709673787531) (lf 3178861) (lf 112709673787531) (lf 112709673787531)) (node (lf 32439150206995) (lf 9298167905236374257692) (lf 32439150206995) (lf 32439150206995)) (node (lf 62127843418129) (lf 1004423672578670604) (lf 62127843418129) (lf 62127843418129)) (node (lf 16443662517) (lf 76973062357004) (lf 16443662517) (lf 16443662517))) (node (node (lf 10182836931263069331460) (lf 1008918477656555596) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 1107986675685277862) (lf 102266661453876) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 104575551798932480008470554) (lf 122607492759602) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 68727329235005) (lf 7305739406784581795878) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14698111115) (lf 9150512881256066826256) (lf 14698111115) (lf 14698111115)) (node (lf 516155) (lf 8855355988668131672116) (lf 516155) (lf 516155)) (node (lf 843877) (lf 122609640210514) (lf 843877) (lf 843877)) (node (lf 3326217) (lf 945853785262669874) (lf 3326217) (lf 3326217)))) (node (node (node (lf 40133852274697) (lf 3539279) (lf 40133852274697) (lf 40133852274697)) (node (lf 56628003266567) (lf 900805692213231644) (lf 56628003266567) (lf 56628003266567)) (node (lf 1679437) (lf 9150666042126304673878) (lf 1679437) (lf 1679437)) (node (lf 16175194347) (lf 1098953083654373384) (lf 16175194347) (lf 16175194347))) (node (node (lf 5301723143) (lf 3277173) (lf 5301723143) (lf 5301723143)) (node (lf 1482805) (lf 16912449576) (lf 1482805) (lf 1482805)) (node (lf 12470512451469747699730) (lf 81370236452884) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16712130791) (lf 6936741465019331723284) (lf 16712130791) (lf 16712130791))) (node (node (lf 3691192343) (lf 9150269686876188377104) (lf 3691192343) (lf 3691192343)) (node (lf 12416639157) (lf 131953878499386) (lf 12416639157) (lf 12416639157)) (node (lf 68725987057755) (lf 103360469008444) (lf 68725987057755) (lf 68725987057755)) (node (lf 1153060609204125884) (lf 945847186716491814) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 103914386186389) (lf 8264843990133075312664) (lf 103914386186389) (lf 103914386186389)) (node (lf 1876169) (lf 8265105217603160948794) (lf 1876169) (lf 1876169)) (node (lf 1925283) (lf 134155384815724) (lf 1925283) (lf 1925283)) (node (lf 3424537) (lf 909828285167910968) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1138821) (lf 3244331) (lf 891816087292264508) (lf 1138821)) (node (lf 221207) (lf 117657945423896) (lf 221207) (lf 221207)) (node (lf 127008023060679) (lf 8855419050058031251528) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577781927) (lf 6789149491433807593480) (lf 16577781927) (lf 16577781927))) (node (node (lf 900803498022609030) (lf 3490139) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1342130966965370923) (lf 8043591149838238384156) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 61028331806791) (lf 891787499385962504) (lf 61028331806791) (lf 61028331806791)) (node (lf 1990771) (lf 747674509326467084) (lf 1990771) (lf 1990771))) (node (node (lf 88520417976457) (lf 10939924496) (lf 88520417976457) (lf 88520417976457)) (node (lf 103915996995733) (lf 963882476215304232) (lf 103915996995733) (lf 103915996995733)) (node (lf 134155184259220) (lf 1004423674323501094) (lf 134155184259220) (lf 134155184259220)) (node (lf 141303956283577) (lf 7748479269057321205780) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 3825410057) (lf 123154966773776) (lf 3825410057) (lf 3825410057)) (node (lf 138001394393259) (lf 136353267253326) (lf 138001394393259) (lf 138001394393259)) (node (lf 16980386013) (lf 1098987168514957382) (lf 16980386013) (lf 16980386013)) (node (lf 8658067569) (lf 1098971775352045610) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 172037) (lf 3506487) (lf 1098981670956924988) (lf 172037)) (node (lf 999887088542466190) (lf 8043681219631762702360) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 57729259986953) (lf 9298122895628379537484) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449976939) (lf 7453286321284087955464) (lf 7449976939) (lf 7449976939))) (node (node (lf 13624500363) (lf 3162467) (lf 13624500363) (lf 13624500363)) (node (lf 16040452267) (lf 8265069172313467502620) (lf 16040452267) (lf 16040452267)) (node (lf 44535523155985) (lf 1099000913752653832) (lf 44535523155985) (lf 44535523155985)) (node (lf 2007157) (lf 9002839847275296391180) (lf 2007157) (lf 2007157))) (node (node (lf 12013756563) (lf 13825761358) (lf 12013756563) (lf 12013756563)) (node (lf 93696104730989123407855654) (lf 1080987063388209192) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8120967241) (lf 93465736896554) (lf 8120967241) (lf 8120967241)) (node (lf 16846315707) (lf 9003001981259928535060) (lf 16846315707) (lf 16846315707))) (node (node (lf 3959660571) (lf 9150485859658302554128) (lf 3959660571) (lf 3959660571)) (node (lf 1423205656064114740) (lf 7379508373079091216430) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 1827031) (lf 120952655151184) (lf 1827031) (lf 1827031)) (node (lf 3187075) (lf 891810589734125618) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208302727) (lf 3293511) (lf 120953259130960) (lf 11208302727)) (node (lf 1843361) (lf 8855401009271242670104) (lf 1843361) (lf 1843361)) (node (lf 129206509478091) (lf 8855446074954330406990) (lf 129206509478091) (lf 129206509478091)) (node (lf 110016824881924623630630988) (lf 846751503984590856) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 112710479093893) (lf 3309933) (lf 112710479093893) (lf 112710479093893)) (node (lf 102816619602099) (lf 11677319208) (lf 102816619602099) (lf 102816619602099)) (node (lf 62128917192721) (lf 122604942622732) (lf 62128917192721) (lf 62128917192721)) (node (lf 16980549861) (lf 990868891083964428) (lf 16980549861) (lf 16980549861))) (node (node (lf 99516339626131) (lf 1008923975214694486) (lf 99516339626131) (lf 99516339626131)) (node (lf 1515577) (lf 117659824472116) (lf 1515577) (lf 1515577)) (node (lf 121510733439179) (lf 1004411580903374904) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792889672658288700) (lf 8117396146029278461990) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 15944730714125) (lf 9150548910053085855760) (lf 15944730714125) (lf 15944730714125)) (node (lf 12685090977) (lf 8265105214304626065460) (lf 12685090977) (lf 12685090977)) (node (lf 942183) (lf 1099000918718709842) (lf 942183) (lf 942183)) (node (lf 3293453) (lf 9003001997752602951730) (lf 3293453) (lf 3293453)))) (node (node (node (lf 79791760533807327459983364) (lf 3260753) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 127005875364007) (lf 1134992876326158364) (lf 127005875364007) (lf 127005875364007)) (node (lf 59929625469003) (lf 9298167939321234718810) (lf 59929625469003) (lf 59929625469003)) (node (lf 16040943823) (lf 74774039298056) (lf 16040943823) (lf 16040943823))) (node (node (lf 11745239183) (lf 3375481) (lf 11745239183) (lf 11745239183)) (node (lf 4094074931) (lf 1008905279020367912) (lf 4094074931) (lf 4094074931)) (node (lf 16309215443) (lf 990873288258060308) (lf 16309215443) (lf 16309215443)) (node (lf 16577880247) (lf 7305712375291212873748) (lf 16577880247) (lf 16577880247))) (node (node (lf 5838921751) (lf 9297861653864642740240) (lf 5838921751) (lf 5838921751)) (node (lf 16711622839) (lf 117661166649416) (lf 16711622839) (lf 16711622839)) (node (lf 68725718605853) (lf 103361073111100) (lf 68725718605853) (lf 68725718605853)) (node (lf 1007727) (lf 1098969576328790054) (lf 1007727) (lf 1007727))) (node (node (lf 88521223348365) (lf 810731499300388888) (lf 88521223348365) (lf 88521223348365)) (node (lf 1876101) (lf 8265060189303468556360) (lf 1876101) (lf 1876101)) (node (lf 7315726437) (lf 6936606350433440595976) (lf 7315726437) (lf 7315726437)) (node (lf 3522845) (lf 9002920936257845018680) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1204359) (lf 3408175) (lf 909830485801779260) (lf 1204359)) (node (lf 778263) (lf 136349643374616) (lf 778263) (lf 778263)) (node (lf 127007486173319) (lf 9150593976835685220424) (lf 127007486173319) (lf 127007486173319)) (node (lf 66527500754985) (lf 747672311913824264) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 5033271307) (lf 3244381) (lf 5033271307) (lf 5033271307)) (node (lf 129204361715851) (lf 7600959364060951412764) (lf 129204361715851) (lf 129204361715851)) (node (lf 100949364644900102929432590) (lf 74773166686216) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7852679219) (lf 6789203536828359393292) (lf 7852679219) (lf 7852679219))) (node (node (lf 720655664502898824) (lf 10940022812) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 134702859493557) (lf 1117004865827602472) (lf 134702859493557) (lf 134702859493557)) (node (lf 5839052823) (lf 122606687453222) (lf 5839052823) (lf 5839052823)) (node (lf 136905708437688) (lf 9002857866071852417044) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 101715094462601) (lf 6715425569931664982032) (lf 101715094462601) (lf 101715094462601)) (node (lf 138001260044443) (lf 136353804124246) (lf 138001260044443) (lf 138001260044443)) (node (lf 16980353229) (lf 1004418179181199434) (lf 16980353229) (lf 16980353229)) (node (lf 8657969249) (lf 828760193340211250) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 10000375941) (lf 3391803) (lf 1098987168514834502) (lf 10000375941)) (node (lf 2214797329) (lf 9298059816646293913624) (lf 2214797329) (lf 2214797329)) (node (lf 7047028745) (lf 9298140910026889052236) (lf 7047028745) (lf 7047028745)) (node (lf 7449960523) (lf 9002812823478508863496) (lf 7449960523) (lf 7449960523))) (node (node (lf 42333143932939) (lf 3309923) (lf 42333143932939) (lf 42333143932939)) (node (lf 131403384938639) (lf 9150548916650155622428) (lf 131403384938639) (lf 131403384938639)) (node (lf 62128917192783) (lf 1004400582834143244) (lf 62128917192783) (lf 62128917192783)) (node (lf 13724936103172250681444) (lf 8117414146134136815628) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1220629) (lf 15033172035) (lf 1220629) (lf 1220629)) (node (lf 101717107957911) (lf 1135043453861691432) (lf 101717107957911) (lf 101717107957911)) (node (lf 1549304248956272712) (lf 1004413779524010034) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 9298289549712696230074) (lf 6936741474914936373286) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 6107389979) (lf 8265060158517142978576) (lf 6107389979) (lf 6107389979)) (node (lf 12685107357) (lf 7896107282434980642868) (lf 12685107357) (lf 12685107357)) (node (lf 8657838173) (lf 14966128720) (lf 8657838173) (lf 8657838173)) (node (lf 3285391) (lf 8117477217419641045042) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11208417415) (lf 3244363) (lf 134148204068944) (lf 11208417415)) (node (lf 3557105669) (lf 9150566928849641881624) (lf 3557105669) (lf 3557105669)) (node (lf 129207314800843) (lf 9298239990318203011150) (lf 129207314800843) (lf 129207314800843)) (node (lf 13429788191944845590604) (lf 9002902895471056437256) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 918820095555379338) (lf 3408241) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 133603213615283) (lf 13422362664) (lf 133603213615283) (lf 133603213615283)) (node (lf 101553901350691461298454544) (lf 1004396185324437524) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8121147507) (lf 1098955282677858316) (lf 8121147507) (lf 8121147507))) (node (node (lf 10537345173) (lf 1117015863829921888) (lf 10537345173) (lf 10537345173)) (node (lf 31339772715033) (lf 136351522422836) (lf 31339772715033) (lf 31339772715033)) (node (lf 120410684874907) (lf 1004418177973239864) (lf 120410684874907) (lf 120410684874907)) (node (lf 139105067245757) (lf 7305757421183091310630) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 33537050976269) (lf 9150593946049359642640) (lf 33537050976269) (lf 33537050976269)) (node (lf 1515681) (lf 8855446060660679245876) (lf 1515681) (lf 1515681)) (node (lf 1892581) (lf 122610311331932) (lf 1892581) (lf 1892581)) (node (lf 3490065) (lf 846777891995222072) (lf 3490065) (lf 3490065)))) (node (node (node (lf 79791760605869320014209028) (lf 3195219) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 1035927981061849222) (lf 102265050841116) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 51132727140365) (lf 9150666047623862812768) (lf 51132727140365) (lf 51132727140365)) (node (lf 16040714415) (lf 6789068428839538032652) (lf 16040714415) (lf 16040714415))) (node (node (lf 11745222791) (lf 3219847) (lf 11745222791) (lf 11745222791)) (node (lf 4094107701) (lf 918834384642424872) (lf 4094107701) (lf 4094107701)) (node (lf 16309182611) (lf 81371108990996) (lf 16309182611) (lf 16309182611)) (node (lf 9150697582724241866934) (lf 9002812830075578630164) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14429659287) (lf 918813493921382416) (lf 14429659287) (lf 14429659287)) (node (lf 136901614280857) (lf 136352864600136) (lf 136901614280857) (lf 136901614280857)) (node (lf 68725718491165) (lf 1099000917242314812) (lf 68725718491165) (lf 68725718491165)) (node (lf 2105591) (lf 1098969576328986662) (lf 2105591) (lf 2105591))) (node (node (lf 121506840682637) (lf 963853888912687128) (lf 121506840682637) (lf 121506840682637)) (node (lf 56630151028807) (lf 7896134315027861192776) (lf 56630151028807) (lf 56630151028807)) (node (lf 893029) (lf 6272559592575707807752) (lf 893029) (lf 893029)) (node (lf 3490079) (lf 101162318168120) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 155653) (lf 3260709) (lf 990893080339775544) (lf 155653)) (node (lf 6936696433977169445004) (lf 95667712540696) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 98530627489893313900199942) (lf 9298086864632337252424) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7986815079) (lf 7453151213295266594824) (lf 7986815079) (lf 7986815079))) (node (node (lf 110510650499205) (lf 3178841) (lf 110510650499205) (lf 110510650499205)) (node (lf 31338833174537) (lf 119857237147676) (lf 31338833174537) (lf 31338833174537)) (node (lf 14832738507) (lf 666607515869544456) (lf 14832738507) (lf 14832738507)) (node (lf 62129722695761) (lf 8117234002149041668108) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 44531361882121) (lf 3539325) (lf 44531361882121) (lf 44531361882121)) (node (lf 7852236853) (lf 963880277192015912) (lf 7852236853) (lf 7852236853)) (node (lf 2007251) (lf 1004400584578973734) (lf 2007251) (lf 2007251)) (node (lf 8121131113) (lf 8117396136133673811988) (lf 8121131113) (lf 8121131113))) (node (node (lf 14429905047) (lf 1134986279256391696) (lf 14429905047) (lf 14429905047)) (node (lf 67623924949035) (lf 123158993305676) (lf 67623924949035) (lf 67623924949035)) (node (lf 15101305051) (lf 1004418178912763974) (lf 15101305051) (lf 15101305051)) (node (lf 2056415) (lf 828755796904312874) (lf 2056415) (lf 2056415)))) (node (node (node (lf 729663413244969092) (lf 3162419) (lf 1098981670956695612) (lf 729663413244969092)) (node (lf 1826977) (lf 8264952076524132401176) (lf 1826977) (lf 1826977)) (node (lf 1035945575865442438) (lf 8265069198701746569292) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 108807751488355205487820872) (lf 7453250292487068925960) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 10403029131) (lf 3375457) (lf 10403029131) (lf 10403029131)) (node (lf 1053944578863022218) (lf 9150485866255372320796) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 999912930287337614) (lf 1004423672310235144) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16846332147) (lf 7305739392490930634764) (lf 16846332147) (lf 16846332147))) (node (node (lf 5570453523) (lf 123156241842216) (lf 5570453523) (lf 5570453523)) (node (lf 9002857885867424759956) (lf 1117005965339246632) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076798001593970114710) (lf 909820589593149482) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389615675) (lf 9002920916466635718676) (lf 8389615675) (lf 8389615675))) (node (node (lf 6789122479188201341064) (lf 8855247882485865283600) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1126002723126591642) (lf 138553095848026) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1826911) (lf 111057922941002) (lf 1826911) (lf 1826911)) (node (lf 17249018097) (lf 846774591849726002) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 4764803079) (lf 3277117) (lf 111057654382666) (lf 4764803079)) (node (lf 1319069) (lf 9150503878454858579992) (lf 1319069) (lf 1319069)) (node (lf 58829979623499) (lf 9298239989218691383372) (lf 58829979623499) (lf 58829979623499)) (node (lf 16846250187) (lf 9002839845076273135624) (lf 16846250187) (lf 16846250187))) (node (node (lf 9887797105876965343236) (lf 3260777) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 16107552912) (lf 9298140883638609985564) (lf 16107552912) (lf 16107552912)) (node (lf 44535388905489) (lf 945832893937762316) (lf 44535388905489) (lf 44535388905489)) (node (lf 13724936103172250566708) (lf 945832893065330700) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 10182836931263069331474) (lf 1008916278633300040) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 135801968418983) (lf 123156980039726) (lf 135801968418983) (lf 135801968418983)) (node (lf 67626206978123) (lf 1004423675128807474) (lf 67626206978123) (lf 67626206978123)) (node (lf 70926889492573) (lf 801732000385220646) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 12550627475) (lf 8043708236831480463376) (lf 12550627475) (lf 12550627475)) (node (lf 16980091037) (lf 7896125296833490157620) (lf 16980091037) (lf 16980091037)) (node (lf 1153045214564941984) (lf 990907373118521426) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3178761) (lf 97863514849330) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13745036271623) (lf 3408207) (lf 134148204101736) (lf 13745036271623)) (node (lf 1368103) (lf 9150666008041444212760) (lf 1368103) (lf 1368103)) (node (lf 1053955576194228362) (lf 8855446079352376918102) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 7584210991) (lf 990866690986868744) (lf 7584210991) (lf 7584210991))) (node (node (lf 3154255887) (lf 3539315) (lf 3154255887) (lf 3154255887)) (node (lf 8929043885775664726162) (lf 15033172008) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 63228026183699) (lf 1004411578487455764) (lf 63228026183699) (lf 63228026183699)) (node (lf 7986798647) (lf 747678908983590932) (lf 7986798647) (lf 7986798647))) (node (node (lf 12147990677) (lf 7895891089861657165840) (lf 12147990677) (lf 12147990677)) (node (lf 66524279119897) (lf 136351656640566) (lf 66524279119897) (lf 66524279119897)) (node (lf 9224371956382669815962) (lf 1099000916973879352) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445872513900345000124) (lf 846767996390572070) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 85837127663781805736280084) (lf 7379400274593406222360) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 680003) (lf 7527172404258653405242) (lf 680003) (lf 680003)) (node (lf 1990887) (lf 134148204068959) (lf 1990887) (lf 1990887)) (node (lf 3277077) (lf 891813888269008952) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 155659) (lf 3211559) (lf 1098979471933669432) (lf 155659)) (node (lf 8117414155484147122316) (lf 109961363914776) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 118211393167559) (lf 9150548940839411433544) (lf 118211393167559) (lf 118211393167559)) (node (lf 16040911047) (lf 9002677715489687502856) (lf 16040911047) (lf 16040911047))) (node (node (lf 7379382255801213173892) (lf 3342681) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 7046897705) (lf 138548935098396) (lf 7046897705) (lf 7046897705)) (node (lf 120960038027404) (lf 1004396184519131144) (lf 120960038027404) (lf 120960038027404)) (node (lf 13577380161132323209296) (lf 6567788564747913576460) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 10035389081661512712200) (lf 3473791) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 103916265447603) (lf 1117002666804314152) (lf 103916265447603) (lf 103916265447603)) (node (lf 1810581) (lf 1004413778718703654) (lf 1810581) (lf 1810581)) (node (lf 8121032761) (lf 7305757411287486660628) (lf 8121032761) (lf 8121032761))) (node (node (lf 31337759285257) (lf 112159850332176) (lf 31337759285257) (lf 31337759285257)) (node (lf 103916399648923) (lf 117661569302606) (lf 103916399648923) (lf 103916399648923)) (node (lf 14832853149) (lf 122608834904134) (lf 14832853149) (lf 14832853149)) (node (lf 1153058960071049438) (lf 990885382684540970) (lf 1153058960071049438) (lf 1153058960071049438)))) (node (node (node (lf 73733) (lf 3359031) (lf 9003002003250161090620) (lf 73733)) (node (lf 1237135) (lf 7527172385566955733016) (lf 1237135) (lf 1237135)) (node (lf 44535120453641) (lf 8265105227498765598796) (lf 44535120453641) (lf 44535120453641)) (node (lf 108807751488355205487591464) (lf 6789203534629336137736) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 13624270987) (lf 3490145) (lf 13624270987) (lf 13624270987)) (node (lf 11142328850567594819598) (lf 8265060165114212745244) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 44535523156041) (lf 122604674187272) (lf 44535523156041) (lf 44535523156041)) (node (lf 16846315699) (lf 8117396131735627300876) (lf 16846315699) (lf 16846315699))) (node (node (lf 14161191059) (lf 12215148598) (lf 14161191059) (lf 14161191059)) (node (lf 1499191) (lf 1135024762163740712) (lf 1499191) (lf 1499191)) (node (lf 8120885321) (lf 1004423674591936554) (lf 8120885321) (lf 8120885321)) (node (lf 16980599003) (lf 1098959680724140052) (lf 16980599003) (lf 16980599003))) (node (node (lf 828750302635278472) (lf 8043681215233716191248) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 68723570860061) (lf 136355548954736) (lf 68723570860061) (lf 68723570860061)) (node (lf 778319) (lf 115455096930384) (lf 778319) (lf 778319)) (node (lf 2105585) (lf 9002857882564526833714) (lf 2105585) (lf 2105585)))) (node (node (node (lf 79187223900077411688054791) (lf 3211591) (lf 1098989367538286666) (lf 79187223900077411688054791)) (node (lf 15100813465) (lf 9150512885654113337368) (lf 15100813465) (lf 15100813465)) (node (lf 99740291233316286277107722) (lf 8855401038958056620110) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 68727060930667) (lf 7748479262460251439112) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 112710479093899) (lf 3195245) (lf 112710479093899) (lf 112710479093899)) (node (lf 63225878454323) (lf 9150666010240467468316) (lf 63225878454323) (lf 63225878454323)) (node (lf 62128917192777) (lf 76972794044428) (lf 62128917192777) (lf 62128917192777)) (node (lf 16980582645) (lf 1098955282677628940) (lf 16980582645) (lf 16980582645))) (node (node (lf 86321931657363) (lf 1080976071694614604) (lf 86321931657363) (lf 86321931657363)) (node (lf 1107986675685277846) (lf 109963242962996) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 104576584825608357357961242) (lf 1098976173398679602) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68726792364093) (lf 7453313359374526644262) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14698373275) (lf 9298086833846011674640) (lf 14698373275) (lf 14698373275)) (node (lf 516151) (lf 9298077846437966217268) (lf 516151) (lf 516151)) (node (lf 876645) (lf 115455969452114) (lf 876645) (lf 876645)) (node (lf 3178765) (lf 9002956961756329164850) (lf 3178765) (lf 3178765)))) (node (node (node (lf 40134926016521) (lf 3178833) (lf 40134926016521) (lf 40134926016521)) (node (lf 56628540137479) (lf 963856087935942684) (lf 56628540137479) (lf 56628540137479)) (node (lf 51132727140427) (lf 9298276023513268551766) (lf 51132727140427) (lf 51132727140427)) (node (lf 16175194343) (lf 945830695518486536) (lf 16175194343) (lf 16175194343))) (node (node (lf 5301985295) (lf 3309941) (lf 5301985295) (lf 5301985295)) (node (lf 3825639475) (lf 900818886352863272) (lf 3825639475) (lf 3825639475)) (node (lf 12470512453668770955282) (lf 122605479264276) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16712130775) (lf 765693305882492948) (lf 16712130775) (lf 16712130775))) (node (node (lf 5838675991) (lf 85771570872336) (lf 5838675991) (lf 5838675991)) (node (lf 101717107974297) (lf 136351925076026) (lf 101717107974297) (lf 101717107974297)) (node (lf 53332555816989) (lf 122608163618876) (lf 53332555816989) (lf 53332555816989)) (node (lf 1056891) (lf 990883183661285414) (lf 1056891) (lf 1056891))) (node (node (lf 121506572230805) (lf 9150287705672744402968) (lf 121506572230805) (lf 121506572230805)) (node (lf 1646725) (lf 7600977402648716738632) (lf 1646725) (lf 1646725)) (node (lf 1990819) (lf 5460866824533992112136) (lf 1990819) (lf 1990819)) (node (lf 3391773) (lf 8117477220718175928376) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1204357) (lf 3309867) (lf 891816087560699964) (lf 1204357)) (node (lf 221199) (lf 119856968712216) (lf 221199) (lf 221199)) (node (lf 118210990497927) (lf 9150566955237920948296) (lf 118210990497927) (lf 118210990497927)) (node (lf 15503777959) (lf 6936723444023752441864) (lf 15503777959) (lf 15503777959))) (node (node (lf 900803498022609028) (lf 3539291) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 1342130966160039946) (lf 8264952078723155656732) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 61028197556295) (lf 1004411577682149384) (lf 61028197556295) (lf 61028197556295)) (node (lf 7986913395) (lf 747674510937079820) (lf 7986913395) (lf 7986913395))) (node (node (lf 9731940489) (lf 927831143100301328) (lf 9731940489) (lf 9731940489)) (node (lf 134702859460787) (lf 981896874993221672) (lf 134702859460787) (lf 134702859460787)) (node (lf 1761367) (lf 91266445205542) (lf 1761367) (lf 1761367)) (node (lf 140754200477940) (lf 8117414150532183326740) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 84626873552489231146975240) (lf 131951059927056) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 138001394393243) (lf 138552290541646) (lf 138001394393243) (lf 138001394393243)) (node (lf 15101304989) (lf 1099000917913403462) (lf 15101304989) (lf 15101304989)) (node (lf 8658067553) (lf 1098971775352242218) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 9463472261) (lf 3522871) (lf 990900775847329862) (lf 9463472261)) (node (lf 2214830105) (lf 8265042148516679974936) (lf 2214830105) (lf 2214830105)) (node (lf 7047094345) (lf 8265123241897275113548) (lf 7047094345) (lf 7047094345)) (node (lf 8255283307) (lf 801715505831755784) (lf 8255283307) (lf 8255283307))) (node (node (lf 7453250302387237781643) (lf 3195235) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11745419407) (lf 8855364982673246896156) (lf 11745419407) (lf 11745419407)) (node (lf 53331750412361) (lf 666609717040283660) (lf 53331750412361) (lf 53331750412361)) (node (lf 68727597867123) (lf 7305757406889440149516) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 14161240211) (lf 14362632278) (lf 14161240211) (lf 14161240211)) (node (lf 93696104730989123407855638) (lf 1117015860944044072) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510157849) (lf 122606955888682) (lf 6510157849) (lf 6510157849)) (node (lf 16846250203) (lf 1098959680724336660) (lf 16846250203) (lf 16846250203))) (node (node (lf 6107144219) (lf 9298059812248247402512) (lf 6107144219) (lf 6107144219)) (node (lf 11658900734477227950108) (lf 7379517383576880857140) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1827023) (lf 122610311200848) (lf 1827023) (lf 1827023)) (node (lf 3195139) (lf 9002902918560800620594) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13355786375) (lf 3342663) (lf 120953527566416) (lf 13355786375)) (node (lf 1368227) (lf 9150548914451132366872) (lf 1368227) (lf 1368227)) (node (lf 113813212455051) (lf 9150593980134220103758) (lf 113813212455051) (lf 113813212455051)) (node (lf 13429788193594314408036) (lf 9002857859474782650376) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 702640716170477700) (lf 3342701) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 100617462112403) (lf 12080021544) (lf 100617462112403) (lf 100617462112403)) (node (lf 101553901350691461298487368) (lf 1098955282677751820) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 16980549813) (lf 9003001976861882023948) (lf 16980549813) (lf 16980549813))) (node (node (lf 10537312403) (lf 1117010366271782998) (lf 10537312403) (lf 10537312403)) (node (lf 31339772813353) (lf 119858847760436) (lf 31339772813353) (lf 31339772813353)) (node (lf 138003542139083) (lf 1004413779926663224) (lf 138003542139083) (lf 138003542139083)) (node (lf 114852675792889672121417788) (lf 828753597881057318) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 18143888187405) (lf 8265123208911926280208) (lf 18143888187405) (lf 18143888187405)) (node (lf 17248526521) (lf 8855401024664405458996) (lf 17248526521) (lf 17248526521)) (node (lf 843843) (lf 120953259155548) (lf 843843) (lf 843843)) (node (lf 3326221) (lf 1098976173398753330) (lf 3326221) (lf 3326221)))) (node (node (node (lf 79791760605864921497911300) (lf 3293521) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 819750800901554310) (lf 95667980976156) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 51132458688525) (lf 9150666044325327929434) (lf 51132458688525) (lf 51132458688525)) (node (lf 16040943791) (lf 1098953083654569992) (lf 16040943791) (lf 16040943791))) (node (node (lf 13892722831) (lf 3424633) (lf 13892722831) (lf 13892722831)) (node (lf 3557187605) (lf 1080962874132037672) (lf 3557187605) (lf 3557187605)) (node (lf 14430134419) (lf 1004423673115541524) (lf 14430134419) (lf 14430134419)) (node (lf 16577781975) (lf 801722102901522452) (lf 16577781975) (lf 16577781975))) (node (node (lf 10268893331) (lf 9664004112) (lf 10268893331) (lf 10268893331)) (node (lf 136901614297241) (lf 119860189937736) (lf 136901614297241) (lf 136901614297241)) (node (lf 68725987057741) (lf 122608163815484) (lf 68725987057741) (lf 68725987057741)) (node (lf 974959) (lf 990883184466690086) (lf 974959) (lf 974959))) (node (node (lf 103914654638229) (lf 900803493189976088) (lf 103914654638229) (lf 103914654638229)) (node (lf 125358017413252) (lf 8855355999663247949896) (lf 125358017413252) (lf 125358017413252)) (node (lf 7852597349) (lf 630578719991365640) (lf 7852597349) (lf 7852597349)) (node (lf 3359007) (lf 945857082321141816) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1335431) (lf 3440943) (lf 945859281344397372) (lf 1335431)) (node (lf 86441664369572614215221262) (lf 138548666662936) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1035945575865450695) (lf 9298167929425630068808) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 66528037642313) (lf 747672312182259720) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 5033287691) (lf 3277149) (lf 5033287691) (lf 5033287691)) (node (lf 129205167022219) (lf 7896107269240841109532) (lf 129205167022219) (lf 129205167022219)) (node (lf 131405532717255) (lf 122604673957896) (lf 131405532717255) (lf 131405532717255)) (node (lf 8255332435) (lf 6936777489418304241676) (lf 8255332435) (lf 8255332435))) (node (node (lf 1204243) (lf 10469531676) (lf 1204243) (lf 1204243)) (node (lf 134702591025301) (lf 1135019264605519912) (lf 134702591025301) (lf 134702591025301)) (node (lf 1108007568553951430) (lf 1099000915765919782) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 140754200477880) (lf 891794095449096212) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 88520954912905) (lf 7379508356586416799760) (lf 88520954912905) (lf 88520954912905)) (node (lf 846779546229620890) (lf 138552827412566) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 14832738461) (lf 990902975072010314) (lf 14832738461) (lf 14832738461)) (node (lf 17249050873) (lf 8117396152626348228658) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1155205) (lf 3440955) (lf 108858899759174) (lf 1155205)) (node (lf 6509830169) (lf 7600977376260437671960) (lf 6509830169) (lf 6509830169)) (node (lf 13490512009) (lf 8855446073854818779212) (lf 13490512009) (lf 13490512009)) (node (lf 8255266891) (lf 6936804508817045258248) (lf 8255266891) (lf 8255266891))) (node (node (lf 42332338626565) (lf 3342691) (lf 42332338626565) (lf 42332338626565)) (node (lf 1071952929991475342) (lf 9298122869240100470812) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 53331750412305) (lf 1004403881369075724) (lf 53331750412305) (lf 53331750412305)) (node (lf 112434676557187077582389300) (lf 846753702739410956) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 15944596496403) (lf 16107462768) (lf 15944596496403) (lf 15944596496403)) (node (lf 135802102669491) (lf 98967723868206) (lf 135802102669491) (lf 135802102669491)) (node (lf 1549291054145536024) (lf 97862910869554) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 2072701) (lf 765703201487142950) (lf 2072701) (lf 2072701))) (node (node (lf 10537361555) (lf 8855355968876922372112) (lf 10537361555) (lf 10537361555)) (node (lf 16980091067) (lf 8043681235024925491252) (lf 16980091067) (lf 16980091067)) (node (lf 6510321697) (lf 7248535632) (lf 6510321697) (lf 6510321697)) (node (lf 3293443) (lf 909824988243640370) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13355901063) (lf 3260747) (lf 134148204101712) (lf 13355901063)) (node (lf 160535408967720) (lf 9298140881439586730008) (lf 160535408967720) (lf 160535408967720)) (node (lf 120410416439435) (lf 8265123247394833252438) (lf 120410416439435) (lf 120410416439435)) (node (lf 13429788193594314358860) (lf 909801896888844296) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 918820095354028164) (lf 3457393) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 133603213631667) (lf 13690830888) (lf 133603213631667) (lf 133603213631667)) (node (lf 101553901350691461164236816) (lf 1004400583371014164) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 8121147495) (lf 6567788569145960087572) (lf 8121147495) (lf 8121147495))) (node (node (lf 10268876933) (lf 83572547584016) (lf 10268876933) (lf 10268876933)) (node (lf 66524279136297) (lf 138550545711156) (lf 66524279136297) (lf 66524279136297)) (node (lf 9224371956933029675210) (lf 1004423675531460664) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141304224719037) (lf 7453331373773036159014) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 51129237020685) (lf 9298167898639304491024) (lf 51129237020685) (lf 51129237020685)) (node (lf 2105529) (lf 9298167918430513791028) (lf 2105529) (lf 2105529)) (node (lf 1925349) (lf 1098999263142862940) (lf 1925349) (lf 1925349)) (node (lf 3522833) (lf 9002857885863061717048) (lf 3522833) (lf 3522833)))) (node (node (node (lf 84122371432583) (lf 3227987) (lf 84122371432583) (lf 84122371432583)) (node (lf 8486322024707295297670) (lf 109961632350236) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 59928820162573) (lf 9298240000213807661152) (lf 59928820162573) (lf 59928820162573)) (node (lf 8855513644349823500462) (lf 6936642381429482881036) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13892706439) (lf 3375485) (lf 13892706439) (lf 13892706439)) (node (lf 3825639445) (lf 900822184887795752) (lf 3825639445) (lf 3825639445)) (node (lf 133605361377491) (lf 122605479493652) (lf 133605361377491) (lf 133605361377491)) (node (lf 2039929) (lf 6936804515414115024916) (lf 2039929) (lf 2039929))) (node (node (lf 12282159251) (lf 927820693310341136) (lf 12282159251) (lf 12282159251)) (node (lf 16711622809) (lf 138551887888456) (lf 16711622809) (lf 16711622809)) (node (lf 12839492374438441861196) (lf 1004413780866187334) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 2105583) (lf 1098969576329019430) (lf 2105583) (lf 2105583))) (node (node (lf 103914386137229) (lf 981868287690604568) (lf 103914386137229) (lf 103914386137229)) (node (lf 56630687899719) (lf 8043708267617806041160) (lf 56630687899719) (lf 56630687899719)) (node (lf 958565) (lf 6567707497755597504520) (lf 958565) (lf 958565)) (node (lf 3522847) (lf 1098979471933440056) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 548869) (lf 3309861) (lf 9003002001051137835064) (lf 548869)) (node (lf 8117288054694580748428) (lf 98966247473176) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 98531217785703672605851654) (lf 8043744296414825070664) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047274567) (lf 666607517010395144) (lf 7047274567) (lf 7047274567))) (node (node (lf 110511187370117) (lf 3211609) (lf 110511187370117) (lf 110511187370117)) (node (lf 57728185999399) (lf 123155772080156) (lf 57728185999399) (lf 57728185999399)) (node (lf 13758980237) (lf 666607518017028104) (lf 13758980237) (lf 13758980237)) (node (lf 13577380161132323242088) (lf 666609717644263436) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10035389073414974177288) (lf 3359103) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 64325524299797) (lf 981894675969933352) (lf 64325524299797) (lf 64325524299797)) (node (lf 1728661) (lf 1004403883113906214) (lf 1728661) (lf 1728661)) (node (lf 66528306077753) (lf 828743702276407316) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 7896026202252887867526) (lf 95667175669776) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 94905178124558541550665770) (lf 131955086458956) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 123709890977949) (lf 990900776048754758) (lf 123709890977949) (lf 123709890977949)) (node (lf 2023663) (lf 846770195413827626) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1089541) (lf 3227955) (lf 945859282820808764) (lf 1089541)) (node (lf 1269911) (lf 8855247886883911794712) (lf 1269911) (lf 1269911)) (node (lf 1646665) (lf 8855365009061525962828) (lf 1646665) (lf 1646665)) (node (lf 108807751488355205487820840) (lf 765686708812726280) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 11476770955) (lf 3408225) (lf 11476770955) (lf 11476770955)) (node (lf 8633913991695749628042) (lf 9298059818845317169180) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1071978770998050958) (lf 74773770788872) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16443662547) (lf 7453313345080875483148) (lf 16443662547) (lf 16443662547))) (node (node (lf 10134659219) (lf 138549404860456) (lf 10134659219) (lf 10134659219)) (node (lf 1098979476296319124) (lf 1008923970718318632) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 6510272585) (lf 93464864358442) (lf 6510272585) (lf 6510272585)) (node (lf 8255135803) (lf 990873288056635412) (lf 8255135803) (lf 8255135803))) (node (node (lf 720660063086346376) (lf 7527091316375616405520) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1548349) (lf 131956428636256) (lf 1548349) (lf 1548349)) (node (lf 794719) (lf 122609103372362) (lf 794719) (lf 794719)) (node (lf 17249018081) (lf 8117414167024857743410) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 4764852231) (lf 3350935) (lf 1098989367538090058) (lf 4764852231)) (node (lf 15100813469) (lf 7896134288639582126104) (lf 15100813469) (lf 15100813469)) (node (lf 99740291233317385855918146) (lf 9298276018015710412876) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16846250155) (lf 7305757404690416893960) (lf 16846250155) (lf 16846250155))) (node (node (lf 9887797112474035109892) (lf 3309929) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1466419) (lf 8855446047466539712540) (lf 1466419) (lf 1466419)) (node (lf 62128917192781) (lf 1004418175020449804) (lf 62128917192781) (lf 62128917192781)) (node (lf 16712114419) (lf 990868890010124300) (lf 16712114419) (lf 16712114419))) (node (node (lf 10182836929063844724740) (lf 1117002669690388552) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 135801968418967) (lf 136351119769646) (lf 135801968418967) (lf 135801968418967)) (node (lf 51133398212635) (lf 122607492726834) (lf 51133398212635) (lf 51133398212635)) (node (lf 68727329366109) (lf 9002812839971183280166) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14698111123) (lf 8265069165716397735952) (lf 14698111123) (lf 14698111123)) (node (lf 139100905971869) (lf 8043699249423435006004) (lf 139100905971869) (lf 139100905971869)) (node (lf 1153045214564941984) (lf 1004423677276291154) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3211529) (lf 97863783284786) (lf 3211529) (lf 3211529)))) (node (node (node (lf 22541129293831) (lf 3457359) (lf 22541129293831) (lf 22541129293831)) (node (lf 30239724216359) (lf 9298275989428408090648) (lf 30239724216359) (lf 30239724216359)) (node (lf 1053962173263995018) (lf 9150593984532266614870) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 7449927727) (lf 74773770665992) (lf 7449927727) (lf 7449927727))) (node (node (lf 5301739535) (lf 3178869) (lf 5301739535) (lf 5301739535)) (node (lf 8929061900174174208146) (lf 16107044904) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 12470512453668972421186) (lf 909808494965243924) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 7986667575) (lf 9002758786880050085908) (lf 7986667575) (lf 7986667575))) (node (node (lf 6641530511650192507012) (lf 8264825971336519286800) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 66524279021593) (lf 112162668904506) (lf 66524279021593) (lf 66524279021593)) (node (lf 1810525) (lf 1004411581171810364) (lf 1810525) (lf 1810525)) (node (lf 1153060609606779068) (lf 846767996659007526) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 85837127663781805736280076) (lf 7526974227183351070744) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1679561) (lf 8265042167208377647162) (lf 1679561) (lf 1679561)) (node (lf 1892515) (lf 134155384815720) (lf 1892515) (lf 1892515)) (node (lf 3293461) (lf 891813888537444408) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 9518817189505810874372) (lf 3309863) (lf 891816085681651772) (lf 9518817189505810874372)) (node (lf 8117414157133615890572) (lf 112160387203096) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 127007486189767) (lf 9298122893429356281928) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040911015) (lf 6272640657369000624136) (lf 16040911015) (lf 16040911015))) (node (node (lf 900799099506311300) (lf 3359067) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7046766601) (lf 7379508363183486566428) (lf 7046766601) (lf 7046766601)) (node (lf 1695823) (lf 1004400582565707784) (lf 1695823) (lf 1695823)) (node (lf 13577380161132188991568) (lf 6789149493632830849036) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 9731956877) (lf 3506559) (lf 9731956877) (lf 9731956877)) (node (lf 101716973740181) (lf 1135017065582231592) (lf 101716973740181) (lf 101716973740181)) (node (lf 16443482261) (lf 122606687223846) (lf 16443482261) (lf 16443482261)) (node (lf 113643749955258445950943288) (lf 7453331363877431509012) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1677893641) (lf 113259361976336) (lf 1677893641) (lf 1677893641)) (node (lf 138001394393267) (lf 123159127523406) (lf 138001394393267) (lf 138001394393267)) (node (lf 139103053766813) (lf 108858899685446) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105473) (lf 93465468338218) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1409392645) (lf 3424567) (lf 103361341620284) (lf 1409392645)) (node (lf 1826967) (lf 7600959361861928157208) (lf 1826967) (lf 1826967)) (node (lf 7047028807) (lf 8855401037858544992332) (lf 7047028807) (lf 7047028807)) (node (lf 108807751488355205353373736) (lf 6936777487219280986120) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 11476885643) (lf 3514795) (lf 11476885643) (lf 11476885643)) (node (lf 11745452199) (lf 9150503880653881835548) (lf 11745452199) (lf 11745452199)) (node (lf 53331750412365) (lf 1098953083654234120) (lf 53331750412365) (lf 53331750412365)) (node (lf 16309182643) (lf 828739304229896204) (lf 16309182643) (lf 16309182643))) (node (node (lf 12013723795) (lf 12483584058) (lf 12013723795) (lf 12013723795)) (node (lf 30239992635415) (lf 1008926169741606952) (lf 30239992635415) (lf 30239992635415)) (node (lf 5839069209) (lf 93465468461098) (lf 5839069209) (lf 5839069209)) (node (lf 16980598971) (lf 990873288862040084) (lf 16980598971) (lf 16980598971))) (node (node (lf 828750302635262088) (lf 8265042144118633463824) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 68723570810909) (lf 138554572243056) (lf 68723570810909) (lf 68723570810909)) (node (lf 1843423) (lf 122609640030288) (lf 1843423) (lf 1843423)) (node (lf 2105569) (lf 891810588123512882) (lf 2105569) (lf 2105569)))) (node (node (node (lf 9597689991) (lf 3227975) (lf 1098989367538319434) (lf 9597689991)) (node (lf 1319057) (lf 8043744270026546003992) (lf 1319057) (lf 1319057)) (node (lf 99740291233317385788735498) (lf 9150548944137946316878) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 68726792478797) (lf 8117414143935113560072) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 86321394720901) (lf 3244397) (lf 86321394720901) (lf 86321394720901)) (node (lf 11289920813158069854226) (lf 9298239962830412316700) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 53331750363153) (lf 122604942589964) (lf 53331750363153) (lf 53331750363153)) (node (lf 16712114405) (lf 945832894541742092) (lf 16712114405) (lf 16712114405))) (node (node (lf 99516071190675) (lf 1008919577168183374) (lf 99516071190675) (lf 99516071190675)) (node (lf 1107986675685179542) (lf 112162266251316) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 104576584825608357357895706) (lf 1099000916571226162) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852675792889672658419804) (lf 828753596270444582) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 8043618171440365453450) (lf 8265105194513416765456) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 516143) (lf 8265069185507607035956) (lf 516143) (lf 516143)) (node (lf 942181) (lf 122609640243282) (lf 942181) (lf 942181)) (node (lf 3244301) (lf 990889781536456754) (lf 3244301) (lf 3244301)))) (node (node (node (lf 40134926082057) (lf 3211601) (lf 40134926082057) (lf 40134926082057)) (node (lf 10847144907794660253702) (lf 1008892084880736284) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 59928820162635) (lf 8855446081551400173658) (lf 59928820162635) (lf 59928820162635)) (node (lf 16175194319) (lf 990866691792273416) (lf 16175194319) (lf 16175194319))) (node (node (lf 9731956875) (lf 3342709) (lf 9731956875) (lf 9731956875)) (node (lf 31339638579221) (lf 918833285130780712) (lf 31339638579221) (lf 31339638579221)) (node (lf 102158438020456222074355730) (lf 945837291984273428) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16712130743) (lf 9002776801278559600660) (lf 16712130743) (lf 16712130743))) (node (node (lf 3691175955) (lf 8043483056850111528976) (lf 3691175955) (lf 3691175955)) (node (lf 136901614297269) (lf 112163608428616) (lf 136901614297269) (lf 136901614297269)) (node (lf 68725718605901) (lf 990895278490615868) (lf 68725718605901) (lf 68725718605901)) (node (lf 1056879) (lf 91266445082662) (lf 1056879) (lf 1056879))) (node (node (lf 103914386186381) (lf 9297861658262689251352) (lf 103914386186381) (lf 103914386186381)) (node (lf 1876173) (lf 7896125307828606435400) (lf 1876173) (lf 1876173)) (node (lf 1089999768121016482) (lf 6124949611188743929864) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3473693) (lf 909828286778523704) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1335429) (lf 3326251) (lf 9002902924058358759484) (lf 1335429)) (node (lf 778267) (lf 123155503644696) (lf 778267) (lf 778267)) (node (lf 127008023109831) (lf 9298140907827865796680) (lf 127008023109831) (lf 127008023109831)) (node (lf 1108016365720617126) (lf 747672310303211528) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1138699) (lf 3178845) (lf 1138699) (lf 1138699)) (node (lf 1342130966965346314) (lf 7379535384781250838556) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 43435743043599) (lf 909801897895477256) (lf 43435743043599) (lf 43435743043599)) (node (lf 8255348851) (lf 6789167508031340363788) (lf 8255348851) (lf 8255348851))) (node (node (lf 10805715085) (lf 1008895936393117712) (lf 10805715085) (lf 10805715085)) (node (lf 134702322573461) (lf 1008918473160097832) (lf 134702322573461) (lf 134702322573461)) (node (lf 5839151175) (lf 122606687420454) (lf 5839151175) (lf 5839151175)) (node (lf 1153058410315284664) (lf 846758100785922068) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 84122774184073) (lf 136349106503696) (lf 84122774184073) (lf 84122774184073)) (node (lf 102816351084699) (lf 123159664394326) (lf 102816351084699) (lf 102816351084699)) (node (lf 123709890863261) (lf 111057050402890) (lf 123709890863261) (lf 123709890863261)) (node (lf 8658034801) (lf 6936804531906789441586) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 10000343173) (lf 3277113) (lf 108858631127110) (lf 10000343173)) (node (lf 2214830097) (lf 8855337958876459368472) (lf 2214830097) (lf 2214830097)) (node (lf 5436416009) (lf 8855419052257054507084) (lf 5436416009) (lf 5436416009)) (node (lf 7315742795) (lf 801715507442368520) (lf 7315742795) (lf 7315742795))) (node (node (lf 1155085) (lf 3228003) (lf 1155085) (lf 1155085)) (node (lf 16040452263) (lf 8043744272225569259548) (lf 16040452263) (lf 16040452263)) (node (lf 62127843434569) (lf 1004384090159480844) (lf 62127843434569) (lf 62127843434569)) (node (lf 66528306159669) (lf 846753701128798220) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 14161436819) (lf 14631067738) (lf 14161436819) (lf 14161436819)) (node (lf 93696104730989123407757334) (lf 1135030259721961512) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8120967193) (lf 1004403883919212594) (lf 8120967193) (lf 8120967193)) (node (lf 16846250171) (lf 1098959680724369428) (lf 16846250171) (lf 16846250171))) (node (node (lf 3959644179) (lf 7600977371862391160848) (lf 3959644179) (lf 3959644179)) (node (lf 1423205656064065564) (lf 7379535397975390371892) (lf 1423205656064065564) (lf 1423205656064065564)) (node (lf 1843297) (lf 6979977279) (lf 1843297) (lf 1843297)) (node (lf 3219847) (lf 909824986633027634) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11208351879) (lf 3162443) (lf 1098999263142838352) (lf 11208351879)) (node (lf 1400995) (lf 9298122867041077215256) (lf 1400995) (lf 1400995)) (node (lf 129207314784459) (lf 9298167932724164952142) (lf 129207314784459) (lf 129207314784459)) (node (lf 13429734148749317144652) (lf 7453376393276635529224) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 7526974222789667537028) (lf 3285391) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 133602945179827) (lf 12214255656) (lf 133602945179827) (lf 133602945179827)) (node (lf 101553310987325458780586000) (lf 1099000914021089292) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16443547829) (lf 76973062553612) (lf 16443547829) (lf 16443547829))) (node (node (lf 86321931657349) (lf 1008926174237950042) (lf 86321931657349) (lf 86321931657349)) (node (lf 31339772813337) (lf 123157382692916) (lf 31339772813337) (lf 31339772813337)) (node (lf 121510733373595) (lf 101160438980664) (lf 121510733373595) (lf 121510733373595)) (node (lf 114852565098911132447113276) (lf 828753598149492774) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 33537319477269) (lf 9298140877041540218896) (lf 33537319477269) (lf 33537319477269)) (node (lf 1548449) (lf 8265123228703135580212) (lf 1548449) (lf 1548449)) (node (lf 942187) (lf 122610311299164) (lf 942187) (lf 942187)) (node (lf 3375377) (lf 1098976173398786098) (lf 3375377) (lf 3375377)))) (node (node (node (lf 79791760605869319544422404) (lf 3342673) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1035927981531652258) (lf 98966515908636) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 59928551710733) (lf 9298239996915272777818) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040911055) (lf 1098953083654602760) (lf 16040911055) (lf 16040911055))) (node (node (lf 11745222795) (lf 3449251) (lf 11745222795) (lf 11745222795)) (node (lf 7852171315) (lf 1135006070465789992) (lf 7852171315) (lf 7852171315)) (node (lf 16309248211) (lf 81370840555540) (lf 16309248211) (lf 16309248211)) (node (lf 16577781943) (lf 801722104512135188) (lf 16577781943) (lf 16577781943))) (node (node (lf 10268893319) (lf 810727101253877776) (lf 10268893319) (lf 10268893319)) (node (lf 12416622745) (lf 123158724870216) (lf 12416622745) (lf 12416622745)) (node (lf 53332555702301) (lf 103361341546556) (lf 53332555702301) (lf 53332555702301)) (node (lf 115457138689183988937637950) (lf 9003001991155533185062) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 121506840682645) (lf 918817891967893528) (lf 121506840682645) (lf 121506840682645)) (node (lf 1630279) (lf 9150503904843137646664) (lf 1630279) (lf 1630279)) (node (lf 860261) (lf 630578721601978376) (lf 860261) (lf 860261)) (node (lf 3440927) (lf 990893079265935416) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1204363) (lf 3457327) (lf 990895278289190972) (lf 1204363)) (node (lf 1319067) (lf 7379508360984463310872) (lf 1319067) (lf 1319067)) (node (lf 963883583378350214) (lf 9150666034429723279432) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 66528037642281) (lf 9002758780282980319240) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 2885902347) (lf 3293533) (lf 2885902347) (lf 2885902347)) (node (lf 837765199679471754) (lf 8043681221830785957916) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 113813078204559) (lf 945830694914506760) (lf 113813078204559) (lf 113813078204559)) (node (lf 7718199347) (lf 801717704855011340) (lf 7718199347) (lf 7718199347))) (node (node (lf 3422724115) (lf 1335336) (lf 3422724115) (lf 3422724115)) (node (lf 134702859460757) (lf 963883575726948392) (lf 134702859460757) (lf 134702859460757)) (node (lf 999917328870719638) (lf 1004403883382341674) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 140754200461496) (lf 9002902902068126203924) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 101715631349909) (lf 7527082309176361648144) (lf 101715631349909) (lf 101715631349909)) (node (lf 1126003273486450858) (lf 123159932829786) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 16980353181) (lf 1004423676739420234) (lf 16980353181) (lf 16980353181)) (node (lf 17249050865) (lf 828760194950823986) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1220741) (lf 3506491) (lf 1098987168515031110) (lf 1220741)) (node (lf 6509830161) (lf 7896125281440327368728) (lf 6509830161) (lf 6509830161)) (node (lf 13490503816) (lf 9150593979034708475980) (lf 13490503816) (lf 13490503816)) (node (lf 7181262891) (lf 828737103596027912) (lf 7181262891) (lf 7181262891))) (node (node (lf 42333143965709) (lf 3178857) (lf 42333143965709) (lf 42333143965709)) (node (lf 1433745) (lf 8265123215508996046876) (lf 1433745) (lf 1433745)) (node (lf 62127843434513) (lf 1004411577950584844) (lf 62127843434513) (lf 62127843434513)) (node (lf 13724936103172250681396) (lf 846753703007846412) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 29139004497941) (lf 16644333688) (lf 29139004497941) (lf 29139004497941)) (node (lf 101717107859607) (lf 109962840309806) (lf 101717107859607) (lf 101717107859607)) (node (lf 1549304248285069336) (lf 122607492530226) (lf 1549304248285069336) (lf 1549304248285069336)) (node (lf 68727732084845) (lf 6789203551122010554406) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10537361547) (lf 9150503874056812068880) (lf 10537361547) (lf 10537361547)) (node (lf 139100906021021) (lf 8265042163909842763828) (lf 139100906021021) (lf 139100906021021)) (node (lf 106390194929471084095471648) (lf 14966161488) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3326211) (lf 9002920932959310135346) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13356032135) (lf 3342667) (lf 1098993765584797778) (lf 13356032135)) (node (lf 160535408869380) (lf 8855446045267516456984) (lf 160535408869380) (lf 160535408869380)) (node (lf 129207314768011) (lf 8855419057754612645974) (lf 129207314768011) (lf 129207314768011)) (node (lf 1957999) (lf 909801898767892488) (lf 1957999) (lf 1957999))) (node (node (lf 918820095555379332) (lf 3482023) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 133603213598867) (lf 13825065000) (lf 133603213598867) (lf 133603213598867)) (node (lf 1728595) (lf 1004403881905946644) (lf 1728595) (lf 1728595)) (node (lf 8121147479) (lf 6789149498030877360148) (lf 8121147479) (lf 8121147479))) (node (node (lf 12147957909) (lf 6641512492847125954576) (lf 12147957909) (lf 12147957909)) (node (lf 66524279136281) (lf 109963377180726) (lf 66524279136281) (lf 66524279136281)) (node (lf 8191345281055680184474) (lf 122607895380024) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139104664395965) (lf 846767994779959334) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 51131384569877) (lf 9150666003643397701648) (lf 51131384569877) (lf 51131384569877)) (node (lf 140750106329248) (lf 8265060179407863906358) (lf 140750106329248) (lf 140750106329248)) (node (lf 1990885) (lf 1099000919389798492) (lf 1990885) (lf 1990885)) (node (lf 3178773) (lf 7453376419664914595896) (lf 3178773) (lf 3178773)))) (node (node (node (lf 110510650499207) (lf 3277139) (lf 110510650499207) (lf 110510650499207)) (node (lf 3825541159) (lf 112160655638556) (lf 3825541159) (lf 3825541159)) (node (lf 59929625468941) (lf 9298276029010826690656) (lf 59929625468941) (lf 59929625468941)) (node (lf 1974385) (lf 7305577262904345001996) (lf 1974385) (lf 1974385))) (node (node (lf 13892968591) (lf 3391869) (lf 13892968591) (lf 13892968591)) (node (lf 7852204085) (lf 918836583665713192) (lf 7852204085) (lf 7852204085)) (node (lf 1089990970954113170) (lf 1098959680724262932) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 66528440393785) (lf 7305739396888977145876) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 14429642899) (lf 1008885487810969616) (lf 14429642899) (lf 14429642899)) (node (lf 1116994424628740248) (lf 113263388508236) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 12839366271999406604316) (lf 108858027147334) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 2105567) (lf 9002812842170206535722) (lf 2105567) (lf 2105567))) (node (node (lf 121506572181645) (lf 1008889885857480728) (lf 121506572181645) (lf 121506572181645)) (node (lf 56630687948871) (lf 8265069196502723313736) (lf 56630687948871) (lf 56630687948871)) (node (lf 2007269) (lf 6789068426640514777096) (lf 2007269) (lf 2007269)) (node (lf 3178789) (lf 945857083797553208) (lf 3178789) (lf 3178789)))))))
set_option maxRecDepth 524288 in
private def p33019 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1abc8a351d18bf643ca8e7c2472235447e1e5911ea2230f8488851258b62449214fc257053d0a8e12b82a28543095c150455d8b62157283dc25920f512962da84a4894716d425144a98b6a12a213dc25504f509de12a827684fb095413e42a584ae0a92170c25905c10b9612c82e484eb095413a45258b661492291c5b30a4514862d9852085d3096417442e384b20b8a173c25905cd0a9e12b82a68a3b16cc28e451f8b66147a2b2c5b10ac915862d885608abf16c42af45638b62158a2e1c5af0b8517062d785c08b8f16bc2e351c186ea47028c3c257230d43462d990d0841f096410748f7806e46840b347eb91ee1faa8e6c15b034d472e2f286d8905f23dc41751c980ae08ca8e3c2b101560a8a8e2c7e711d90aee3c682bb0465470e02f8615084903ee07d80f70049470637791bf82f20d322e2c5930b8944f6263913ca37b46dc34851bb839603bc11948b1847222c40f287f390921fca8dcc72f073d46de336866b0bdd46d60bc834891eb23dc47a51b380a600dc04551b18ef61e043b051af849a06a28d6c6490bdd46ae01d8094834b087c11381a4a353014c04551a7849a171240bc847102d4696112822f0349468e8cd919ca343006c045519f8efa1d9a8cec05304f5466e309860f0f19466612081a4a32f1cbc1d0511d8f3e44728cac7a307bd1f2645187c8a32709240d651918496463e1e183dea14f03941e686650f36134c894868d1033429c40c518d81ca0ab28c5c72f074546260e0820aa30f192405982a4a30b1e4435c8752a30745e48bf51818cf219d42f7453f8a2e14fa8bfc099052d17263d585c8a2fb14e4604517b8a6214ac2978c1aa2f342843e651778f021de438e517582f614828b9c21f044e069a8b8c0a1052d45be10f8227035945b609080330612434c8b5d0c9028d1f9e45187e6a2d309640bb812f04f6179417247e9908e1fa28b3c5e30bca1cea83fc61520fd45963d7825307bd458e3d18766a2c323fc48088daa2bf169c3cd84d30b7d45762fc802d21d5456e04c90faa2b317e43a4865aa2af17ec31c809921e60a548aad0a10ffd454e34d811f028e0b3c41287dea2a316d42d98424a29f1ebc8a5514d81420a52412c8f91049452e2d782530b91452612481af81ea046a0d5c1ab044206ba8a3c13709fd0cd61e68334a28b016407f8424a2870ce483f51418152118a89fc1c3037e118a89ec4d3097626da89dc9091031078e2d385bf03c644e645387ed92021fb289bc24b226b05ec0d651238dc2448a899c79b0b4e198c24d868d0e53429c43140df8e561ca42f740db81b6004c06f427984aa09e2898c0a908c941fe12a907ea25f1cb42c78766a25b06d42a7512b8cca1a32894c66504ce0ab2253c5b501fe129a893c0a908cd449639884f70ac122b645788aca2470f341338665055a086419b512182f2092c1b881aca23f1c9c0dd8388a23b19ac3c6511b8b5e16542e251198b621ce43c65117807e0fd288ac6cd0ec9083e357813705c90836106821f041d43de2ec90f70cb5444e2fb8260a223182c0258408a21f02bc2f385e3054e44360e28024a2170a04884c25f101701d43e3c80111f61f1a3d9c7b3101609ba38fc10305891c6e38f877b0e35441e10180dca20b1e7c3b0510382060362880c8cf100543fe147825ea1fb1d1c23f865aa1f700a423e8105018943e62ec90f7919623e445950f58e8e1b0a879c03104c543c631b8656a1df04ac01250ed806a045406c50eb860a098a874c6390cad439e3a485cca1cb09040d450e381aa07a40f98232919f23c446750e183f2044c06a50df860a43763a486c2a1b7092c0d450d98df206141a650d7833a065c11950d582420522869c5fd0612098a868c6f9030a1482867c3e50d32048427650cd84c6432e0a490c9900a1f9646b87e4a18f00f41fa50c5905a242447950c38e5a158204ac0a701a9024e04a8011012519762d785c88cb311bc84a45cd8cba173432c50c1a17e067c0b350bf824e08cc0cc8166a17b18dc239865aa17719240598464a1731cdc1cf50b78ba218a285ac005215d42ce05382af054542c60b3801f024e045c06a41278252049c11950a3904a23e4473476ba146202a253c67b094d12ae2da867b09551da63b487790ed541e612c831720f142560038003212942be34d82cea15b16d425350ab901e214e4518852a11f0abc1624811a11e2042854c7770d1a241c853c90911b1215e47c885690971ecc42550a58002182413750a391f222fa850c8f91021427e4268858a13b000c84dc639052921fe0bd82328f771eec43f5099800e0004460c607080d1ede3db88c0a12f18ac2e986ba909b1edc42650958c6e112a849c85b11e221f2848c65b10ae423e47c88ca901b23ec406508d91f2202a413c827102723c4409508b847a169c26480690b7e4226086908791561f6646f87d8a10b05fc0c18024a10706040be8024a10305dc0ba8024a0ff017c13d507d8b621144253507b861e04ac172507982561aa41725077948a30fc2958c30a0eb06fc0e18466a0e7088c114820a85bb09542f282dd04f941c6839907520e13b0674e82f71d8141d617f82ed1f5941ce17d9072a0e341c4839c30505e63e8a838cf9705ee3f72837c4cd096e3092836c4c1098a12b44e3506b8986131c2588bfea0d3015c02d8232a0cf00b401980311bd9) (ReplayFast.packedGroup 6 0x12d44d952ad899e12f460152ab895e132426089aaa50f4a1c4ed89df098e26fa943d2870992134c621528798f6132c61f4905a50e073448283a2a38f08a48e383a2a1c315ec32887930472131c91290e12375421e05f8237099248948438108a55305440ae8024a48f491c08452a7806a0352952c4f10a414a6e94d81c705c14a8e0218270a537083c94d82e2a54304fc11a81e4a53f08e426392248fe31fc40f2529da53a2b242bd8c3ea53b15e42ba8aaea5371ab42b05299806e0232433c86711554a5e164911ea52b04ac1705293830a148a948c17b0a454a3e8d18752a51b20d445e51bb8f2a46ea944d289243713c43c08560a2171674113817702ea47dc90d910aa5171b9c19a528989e2157c290845921094a1e22c81cb0ac54a1600d8166a507114493e5281838e08ca93fd1db021549f63bc877d0ac649ee11490ac8fe31fc441f481b9076206a870c8ab0ee6438293cc03b01a949de0bd90f4a4eb08a42b152738f6e22ca938c4f121a149be3de8814a4db0344927526b841a41cc105811b006e01fc9255269806e44cc0125267a266022a932c6492159498e3d085c0a4c31eac2e0525f8f5e479a92ed07f087d496e12991f38f5e47ca92cc17903512416151829f0c922412914c2510b85126633180e72452126292bc411095149563cf8766a4a7399c1418e16a4a3094c8f9524f841a14443b452219122229a88dc2470f56446a2cbc2470b2e4882926c0e7021123ae39388eaa49706f40df8024a493070c10552478fb21fda432c89110c94916120815b0351490e120815b22e60812920c1bd02aa082291fc77b0f021d9a91ec7d511a948ee378878ca473110c91bc669093148d6355878ca46719a41555189848a4622918c62b245f1edc400522d8ffe098a915c7a10b8948a68ed8108a44f1e1c15e52258af2488e3ca85bea4431eac2e3487f8b6621fa0abc157029a009290fc4f9004916663d08598a43b056c0d5521b81a6058c1035219a2761f5a90bc7270886153a90ad083069d484e076849a85bf1ccc0e282df074924160e685628fe71fcc48247ef83ce1fbc08452118d921d82907c1bb0a9d4836111822d034d482e0bc834ea413014c13c51bba37616fa8a5c7ab2295481e30a8422a40b091c2e152038452046a900c28f1cd147fe2b385c2a3fb091c2ca85c2a3f717ec8e891f9a202196a8fbc24102b6081a8fac25123e716442e351f1839a1ce42b1476f881a1292347c40d09521e1c29146898d1e1dbc34451ef847216fa8f3c2510cb916662cc91e6a3db013c04551eb8fb2042a8f4c0a901b944e60f391390b7d479e12385c6a3cb44cc04751e38cc61a328f0c5bf23bf22b447051dd8fba042a8edc8630fad476633482aca3af042c3ee868c8fdf1f643f751d58e4615328e6c22d035946ee3aa91a391ca229a8c6d15f210e042a8b4c24d0cb9453640b87faa267013c02882328ff31ef43fc508989a642248af48e3843a22e23eec7dd11c544b633784a8a24700d406a911d8032022a88ac2412399442e0668024a1fb19bc34850f5881a148a875c72311d5438e073810aa1c3237434550df826e1abc17350b1807642c2869c03b21c5425e2fa9096a16709548d141e38472078a488c35d2245243e016910a921b17e487a490b8bfa437a484c5f921f9241e25d91328b8b16bc2e249018b6246ea47fc72b223923ee1e7918c91f305e48b448f18c7e4532475c5a9225923061f088c091bf00cc86948af8bfa43aa451c03521c1224e3ce91149093095c85942ab879e0aaa227c3e3089d16fe2d385be88070f84201440987c2102219bc3cd066d0ab61e782ac88970f8c2254333879a0cca198c3cd06610e1e1e5838689d70f94275440587c21012203c3e1080d102e1f0840a89cf0f9427344ef87ca13ba274c3e509d1152e2d4854a8a9f16a42a744998b5a12623fac8490fe921064248840906b212441a48239092208a3eec8490fb90876457821c8fe322bc3f84869915e21a2423c8af11251f6e45787da801f211c0074809908e20223eac8470fa91f2e42387ca8f7b228c3de489f9146227a43ac8a310e91f4e45187d29103228c44047bf91be1efa46ec8df11b9219e46f8866903f237c40f48e5920223fa448c9011121218648088609077240441d48b7921222da3e0c9090f81223e484888e90c724244314839921220e2416c9091059235e46b88ea913b235c44e488b91ae222a422c8d7108920de46b8836913723c444d487191e221c242dc8f110b5210e47888428f9f23c43e7488791f6221a437c8fb10dd1ff647c87fc8f6323e43d8487991f221e23bbc90d0eed22f648887769177242c3bb48b9921e1dda45bc9070eed1a8647286a08bb322e42ec48b5916e1762459c8b50bb11ff645985d88ff722f42ec47f99176176210ec7fb04391fde3fc821c8feb1ff410e47c38fee08723e0c7f5043901363e0804c8f7f1f0c026400f8f7e003a3dec7bd001d1ee63dc800e8f6b1ed400747b18f62003a8e9c5f921d50e261e583888aa316a42a8454d8b52153224dc5ad093541be261906e88930f8c224444d87c61132223c3e3088d13b61f284eca38f095c8e350c38b62430a2e4c5af0b91469e2d791a6a33f1e0c8cf519d84aa46728bac5b322e946b612b91aca3230ddc8c851438c2a450a8afc23f22bd45c631f9170a28f)) (q (ReplayFast.packedGroup 6 0x1dda44ace291cb2026420087b083a7074c3fac2f7061237f20e9c2eb0bd21a641f282e705ca0e043248631061217f417f8e0b1bf637fc9978339102637e445a86091c11062e01c803f004e00540088e0d03161ffc9db418b8072009c01f8e0d024239dc2fd93d51caa4f9473083f1002a004c850887903160bac17a8e3b03a6119c2a084ed0d264f8a0e9c5e90c920b9c7158381265d062e43c90a10072009c01f8e0d024239dc2fd93d51caa4f947308caf19620fc41f6801307ca4f848b581d503a60774738818b032239149f484670c9238ac04c932f22ae1ec4074821d0fea20fc44a93e711d613b29f4c5410b0a4ebc2748e3b0a5e14ac1868bbea7cb00e49f28e76a7cf1a7434f8388a7cb00e401f8e0d004e005400885fb276e11dc9aa8e6aa76f4edc73a5355813618dc9aa53e385ce0e041c5932f1c554f8686591d0a7bf108c70153dd8f4a1c549edc7870d214f6687c93c6a6a317f4182935104c54f5e382853aa76f17dc131825f05ea0bf41418e3b1c8a387c19c93b70bca09ea9eac30303b643329e9c6bb27a3194431253cf8546178c13c53cd8c92119a9e5c5f321324f26917825ea78f11f43428656a78b026c23b80c4a70b18dc3429384a767026c31b93b2a7870c34173838107164cbc6fd53c18c0e10cc0228406a77f0c1c86e81db11da1f9c86a53bd867209ea9ddc60925454ee630384330c55203621c86850c511ed640687b4a76f0bac17e82e5067239129dac40326e213a29d9c47708954ec619c82e4a2d745ac8e852d3816202cc1d150918df24b4a421c09b0c6e11dc848844a876b098c1da884310054ebe092869f09d90b4600682d0a69b235c468448989124d329d6c1d101b94eae00a801f01b14ea600c80d8a6b300d49ac53a7802a007c06b53a58c72196c1d69170a1bb1a6486e53a38e0e1b02484c63912114e862a1844ca73f10e430380450c5201d425f8406a73b202412e539b84ba427e8808656a133181c342842b0c51000e1c180028cb3124432c909f21314e663038628a72f4cc440a87d326654ab69568c1aa6b71d349ad539585fe09828a6c63f229a45c29c9c0bb0f611f0e41787c2a5ff00cc0c6828b25fd4e462f486d88c9f193c3fe538f85c60b842f2801b04f94e3604c80c4a7171edc31453898c9202cc1535387805a0bdc889538588de195a9c1d317121949ce939862aa70348bc314537f8c721ff29bed377185a4b2c51f537b80220fd29bcc63f08954dde28a90770a5214c452053758a6e31729b1c5f505f24d8a9b9c40909d64dc63dd8850a6df17dc9189112a6db296c2b48a60a6d714ac63853698a6214dc4e749db93a625ac29589daa6cf1f1c12f53658b5a03b410e5327823e0bd499353638d364d12460c7ff109623029b0c881100d4aae955906d17fe12cc4d7535f8c2a017c13e535d80660bf40c69326a6b717ec131910121794d6604693578032035a9aac7ff100e200c42b87d3119e112c06284bf0cad4d4e04d9351900e1f4c063534f8c0e100a9a6c553224d4d2e02a8422a693028431f844ca68f45ac13153458e0a1b029a1c80511ae1af29a0c1370d5e0ba299fc03907e94cf64678654904f4cb406240038006001414b882705a14cee41188bca67347140a35337828e471436053358d520b8a999c099018d4cc61c1932f8c7245fa996c7cf10054cae8568424a6531c145ad5327828e432488953258866181c0228408a64700cc990c1472192098298fc69f024a13aa98ec191028d4c6e13193198d824c5e46b8804a62b1a6c360531386f64c460af81a8976f014c13a49b187961c9445b49ab936226ac5ff84bf135d26ae26984bb135526c64d88c01097a3062547ca8f17860eb45db52358d5a48d23aac7250ea94c3e78183091ff94c362ff90c6a6171b243699180a61309340bd85c7260f1dec2915305844e159291bc0ed246d17663dd85d8a60705ec0d3528f8ad61c8c3ca8239244a0ebc947530181a2090c10552ff80ee4bf63e38260a5f7073439c8560a5f31e743668718a5ef03bc0788024a5eb020c03e8024a5e706cc3928388a5e3094c2e152ef8f2a15ac2df50438ad2110c2579042a5db1e9c32e524d847e12f492652eb8dce05cc19b52e9905e20f2973c8090ff54b9625d8a10a347468c3ac52e3a106009416a834ca5734ae426684bb18052ad626684b515694b8625d8aa2a5bf0d7c0b586e1066d4b7696e90090e12419296ec7050e1a403296dd17d14c228d42968a50a2fb45ec8be8c66a5a32ea45bb8539142d4b3696692d0a5b34b5c5d2856d15194b5e2b585791509478e30f91e2a5ab4b5496b8529182a15ac61052d7953a15e460752d58a66149c630856b18d94b3629a92cca5a7061429249ef8ad627ba968d2cf181a14dc51852cf8a5214ac51c52cd8a66149c52a52cb8a6e41da964c135026208ca963c65117612b162ba85770ad22b12962c4f10a394b0e0b28204a58346fc0bc831303514afe95f89db095e272a95fc4c90966315295ec1c10465495e07e866f24ad4aee0e083a294cf299c2b58a5aa573307c25a8c58a4cb0a8c3399264a56f4adc63d89df097a316295bd2b709a612fc62a52b793b612ec4e552b58cf603fc25452b1a5622eb2945c17325154ace175929520e14ac65d484d3132d483e393920ea55f4ab44ed8c550972306a956d2ad1396) (q (ReplayFast.packedGroup 6 0x107c2f1801908d12ad62888a678f0a1dfc3b04a4794b227b62948a5a921727b44854a2b8daa1d92511d1c50d8527b63c2877f0ece0c6c3b043c7844a08ac2d88a5b0ada27b41e38a469217242c3c2877f0ec21dfc3c4890b0e2e379c6eb85af0b622ad45f28a67145615ac35c8a229457357c515836314052f965318a250d72298255acdd7153716bc2d88a9b07f529761e082089217375c2d785b1121628a455a86d507f70fec5f28a590af229725f2c56d0ae6298a55ac90b14522a6e112822b0782291e0b282089453375c41d85af0b622894511856b14561b342948a289217357c41d822f0b661e242da82fd05da33e46a390790a120d3c8e18dcb11d7145c6c648b581da48ca40ac5b30b6216bc62e85b5189630b48a08814910316cc2da88b511d6313448584bd13a120fe11c88810b7d20ee41d883e93df07fc06d49db8b5e16cc2da89db139e26e425789c293b716cc2da89db097a132461149db8b5e16cc2da8c4b096630b241fc83f13b616bc2d985b513de312c61684b11b7527be41f89db0b6616d46dd84bb098e308a4edc5af0b6616d46328c4d185e12bc6dd490b8b6a16cc62685af18ca08c411284b50236022460548958f36134c8af8881a3be1a3241fc83f046216cc11285b51b76220445a88eb189a12d425e8c0b112a2742475c2310b6608942da84bb09a613345fd8895138522d611885af0b6608942da8c4b18ca12dc25f8c09139e2256044811a910336ec2d785b30b6a22046258c65096e0f9c60448819b7616e42458dd6908f16bc2d985b10b6a317462f84bb189120fe2d785b30b6a291c528883b14a612ec6dd483b8f161dfc34848158886368a3fad36700f51ef62d785b30eef14b42998b268e871bf42d785b30a6e45f2393c12d09fd1b8e2988bd28dbb0cb416746ab86120982333ccbf238632e231ec055083d18ee39c81cd0745111602f920687fb2ad49708a9a87f727a44f789ea84d71e9438e42698e1a0a1c31541d9843e480a0ead36913b5062e2fa9344809b009c134818b0bfa0134184869911be201c40288d702461b020b8c25125d9048e3f38881028e14c427540eb809609ba026c18b0bfa1a6401c803f004e01343fa8263100a235c0ea404d831617f434c8039007e009c0268dff05fe098c40288d70e121b02026c013007e00e40268269031617f434c83f107da009c00a80110246097c3ff8805214221e446b84eb0a2a145c70184230bca03aa091c171277a048a0b8cc85190e17f434c83e50bca180413584671c0a026c1fd82eb061a098c70087ff100e201443c87b10ffa1f4c46b84ed09d618ec31e86c30d8211142a481710e861b7c9a880c511720764071821c87f7179417283390247048c6fc426b8d321504276888310f2205c47380eb81d6382a134c18b007200fc013812104d21ffc2fe826305fe37fc18283d11c0109a6009803f0072013409081251bfa00340c585fd0d320fc41f6801500220f9426f90a110ae21e4134830505fe38046ff8e0b27861794355826b08ce381431b8477276611343fe848f09c61084701851d07f62fba135c69907da00e401f80110a82139c28a84230a2e380a134c03f007204842fe8699004e098c40288d70d8609a43a48e0a84d31a642fe8027007e00e409081251bfa098c40288d707e238042fe86c11c161c246ff830d169e074e23e8e0681d7242c9e18e00809b062c34c8039007e009c00a86310bd2013409281211bfa17f407587ff100a428446b81d303ab1b043828e0883a70bac18282e71c020e041c5917f1bf503ae2fe85e901d60bac17f82e51bfe0ce46fc825f02470a0c704404d8316048c2f486310d320fb401c803f004e005400883e5009a38142fe809b03a61ffc07582eb0fea0c1417f82e705ca38046ff838107160ce46fd8df922fe097c8a6881504d21ef20e9c5e30c620f9443c87fd0f6213ac28a840127bd03ae8e88e0a809b062c02682f90d32009c2fe80eb23a245ac3ff880510f2235c27585310d8103ae013818b0bfa013417c81230bc618c434c803900220f9472f809b03a6239c07587fc83a74d8c73940eb91ce20943d882cf065a09b413d8e1c809b03a42fe8039009a18c434c83e511061fec27580eb0c0e39ca075c3ed0022178c28a842300723962074c80911bd02ee04d8475274101362fc86310d320f9407487fd009a009c2fc93bf0246178c34c83f107da00e400883e510f213b42758515084603ac05d87b10802391c7118e571c620c248b5838b08ee14bc5f240bb813638cc7248e251cae0c249f0838b07fa02ec5f240eb8b52215c1e5911f0e4e06ec41f884701d61ec404d854f061207749f040eb82e2100472b830927c24ecc0ea80eb0439013601385f9277e18c434c83e501d201343fe40e98ffe237a026c099214245fc14a83e510f21ec427684eb02e203a41358401223e20ec02641238eee0b1c00a8027007e00e40e986490c621a641f285fd0dc6098c09081230ffe20146438c851c1637ec85087fd11ae242c8ab917f0d861b0433387250f221b7445d883b07111dde01c803f0dc604940908dfc8dc717f40088015004e00fc01c83ed03a61a643248263100a235c36086c30f2218c41f287ff0ffa21e42f184ed09d616a428a87230846225437185171c451b8e371809922ae1ec41e7866702e203a413584010f7e) (ReplayFast.packedGroup 6 0x31c46308c390a4e0f9c60a44e38176138c2a2890b08ea030c3bf87890e2a16ee28385af0b66300c2a18d8d0b760f9c83b8c3f02b615b45574d8d887610bc650841f1b09300e2d785b30b6231c461c8c6107ce149c2dd490b89c602ec2a284750a0e030c38285af0b6616c46e98543180631744858c34980716cc2d885290a66301c1f38c2a91c71c143868d648a8b030c6d585bd0e0a15122dec77f0f121c522a2c545018516ee2d785b30b62305460d8c0d259e15b40ad8aa48a8b16bc6cc847b086a16e460d83e7187d146e2d985b50c12181c68691c31af9125e141862a892b16bc2d985a50b6216d46018c1b182a303424b84950b7a16ec2a385450a3614644714d75806e06846afc0530121351e68d91c31b2133e62d985b51a3a470c6ca47278b6616c43934cbf82560b9a271c0bb0186367c6ef809b197e030c6ef85f50efe1e242838dc70e2a1c14271843b085e329420f8d8889c732a41f185af0b6616c42da8ccf0a2e36248e1841f1a26329402182890c5622fc46387b10f92138c9b58076999f16cc2d885b518c2303462783e7088630c265fcca9000200140148ca50a0e107c6e38d890d32145c2179372995316cc2da86090c0e317e68991c31b1102ee05b82250456144467a8ce9040e02ec67e485f8bee43ca05dc0bb10bb141467840bb8c6e030c2a180bb10be217442b88170f76232c9d78cdd0bfe317c66d85f3217a1cf43a68ce307160c541e44c5f8d52030c2f9877f0f124cbc85e83810e7a1d34671831505c61b641b9871c862f1aa4095831705cd211e00a91a0902b16bc2d98c090976302a1ffc84b10f213ac27485d30886100a061c0c307fe1e2c3bf850b0a0a14446eb8dcb19f2063c654841f1b1a145c40a8c5f090e368c3488dbb0a86211a62fc81507ce030c2828dcb07fe144467c818f1952107c6c685170a16375c2d785b3044a08ac667820703ba2ae429a8a9c902b030c2828dcb07fe144467c818f1952107c6c685170a16375c2d785b31b7616e4616881508f6333a511c04b0c16101a475c69914464352061cdbb018623ac667847d1bc523ae061846b07fe1dfc2d987890b6216d48a08da308da375c2808d5f0e2a317c6e58ca90886107c6c68517102a14dc62740c38186379c1ff87850efe16bc2d987890e2a23ac65f848b1a8d23ae3c4877f0e2a0ffc0c485af11d5030e1ff81890efe16bc3c48715018623ae47583e722f5030e6f38ccf1aea1e243bf871518be030c6d183ff0f0a16bc2d98cbf090a351e6eb8dbb1bc61d842dc874718d132fe0c485af0b6632fa061c41f1b1a0ffc0618dd70a02372c28b8d47092236ea6a3c5b30b6a308c62783e70e85030e04d841f1b1a0f8401c83ff031216cc2d885431b96451c2838d4719f20be408f802f03ba05243ef87e30f621f3c02080c30206022a6bac77f0f121c546548ccf07fe062411885af0b6608946dd811b020a07526afc3ff0a1a063c67c4d3187ce26da023c0470f6132fe9658c2c98bf0ffc3bf85af0b661e242d8871510764dac630483b8b5e16cc2d8853126e91f4602a91508f7b1fa40a143ff87fe372c62f8de71bc61f446d1883b0f0a1dfc2d787890b621c543de850d1bae1d842a1874718f214a463947bd87fe372c3de883b045e08940d38517083e3632657c63708e6150c22343ff9bc6317c6f385f90fa2368c31b83e30f7a20ec11785b3044a16c48a385071a8e33e434d811f05f214046eb81a708e6243420f88e711da363442b87fd0fce0ffc84a8146883f16cc2da841e990f11b42dc849118492a465e48a910ada2f1a62fc7bd107608bc2d982250b6a14142888dcb034e145c6c6841f80aa10f420f490b87ce14b460847d19216372c55a87d10a0e33e255ac5b30b6216d42318461003e29362f484fe8fa311ac5148ccf005e299c69880990b6616c44858dcb228e351c08f84851bae077406387d10fca050a514c5b10b6a28a2485c5b10b6a242c6678a29890e4502485c7bd145233e44858d751bc61e143bf815f02b629342878dd70ece1d340f08a8c949b35d46f187850efe379c3b183050e922d72485ca2919f2378c485847f0a1a375a485ca2919f2378c5338d3112161f343e990a1100e4cbc8e883811499299e2d885b514c702cc3248468921700c49c6890b195204146dd490b921620ea526c2eb07a2357c17f82ed1bce351c0958a478d520b9a514c13b0f7a20ec1178225034e242e28b8d8d087a2f923fcc01901a91ef651487bd107616cc2da850d0a161404245848507ce33e46f3890b1b96333c6f18da3148e0f942718517005e026c31b85f91b1a107420f860100821fe2523c5b30b62138434d8dcb228e351a4f6c5af0b6227b42218a4693db16bc2da89ec945336ec3c5877f0b5e1a445148a4d148212c452f4a4d895e12ec5214a298b5e16d45248a3d098e292a475c77f0b5e1e2447549ed949214a4526490b8b5e16c452c883b0efe1e2438a89ec91d71c549bb47bd91d61ef46eb85af14c616e46dd48eb9bae16bc475856b142d23ae2d88a148f7b2ad467c890b14ce20ec51482f51a8e32146e588eb0b6a16cc8e18d171bae2ad467c890b14520bd46a38c851b9616c43668c5f083e2f9402a8da31952150c1408a5b0f7a28ca642c5b30b62451a62fcde31bae20ec36685af07ce36ec23c937697cb16cc2d885b5083a)))) (q (q (ReplayFast.packedGroup 6 0x388e6b391c31a113416467865293db18243038d051c52341c4f6828d10ba02ec33385cb0ba628a428d851119f2388c47388ef10f22024130800509da150c2868ca89a0b27b452dc50710b927b630486070b6616c42da89ed0242047c714914714ab34e48e18d0493db08bc112813b0352181c3048d0703221e243bf871d0e1a16bc53085b314aa149c51c85b114b6172c2e985b507ce4ddc4f685690a3632a48a0850b0cce33e40179339268938a62d985b51a22470c6c24e25806a0242711c5cb0ba64e8a64ac5b30b6a10748a88427008201da645c5b30b6a32548e18c8a9c171acc3bf87890e2a4ca2702c85d0176199c17f8d071c0a0f446b34e05807616cc2da91c3083a4544684801903fa380e1f380dc9a0f16cc2da8d532386341a6fdc28f270d199e2d985b50ccd363684687c49ae30a0c1478c8a9a6b029c1514cfd8b6616d431e4a25822a022a510c5af0b661b8e51086e3144928862948537144133a628b8c6099b7144442e4cb7834204548d9485d90ba33f2601c33905c5217605d8cb710ba28a4674485d8186300c42e80c30bee33b466d85451a0234d41f188b30f6e1a1438286249adb16c42da80a908d1336e31b863919d2299c66d485d90ba02ec65b80c30f161dfc2d785b10a1633d45148ce90a861a446768d478d0a16e46374d358b6616c434c869b19e2451c66e4d2b917e189268fc5b51b9e36bc6cd8d850d0a32b62488c00991b08fc8444c778be64dfa567cc77159d19363268624974b1d1c35d44e58c1243da230c6990d8102ee05d80c3191a139467e8ba508c2141c6e74ba58b6616d430486071a8d11865d2803108c232b46c6828f1b76201c3e48075020a36fa230c5b10b6a17dc6958d1f0c6211842358ba5006216bc69a825f100e20043e987b7271a18a4081867f1b7e0f9c4d54d35851a0a0c6b18e251a3534ae04c80310bee16c42da87cd0ffe097c42f8dbb051a0a0c1758cad1ac6346c01b81a12366040c9c680c108d607442318d29803e059a68fc3e521421ff48bf869f0d320e046a583171bd52e962138be5085e3642272cc8d018617dc31c84e50a8a347c6788ced01861e2c3bf86911749348619c8274921f010c4874d1f89ca02ec06180b70f161dfc112822b156a12146768cf5040e1a143488dfb15112e961f285b30b621a149ec8b9909c22e82272cc8d017613942d885b508c2178c231801f0032004c0618ba508fe11f42868db4974b18e401885f70b5e16c45d2880710061f4c4679333278e196c0e88d1f0e7a168c6948d6c974b18e401885f704be47446dd828d05060bac5d280991196234c85087d3052a4ccc15481d104f2059c64581a11a0d2e969e38c9d1ab2343c0d08279057e46ca272cc8d0c7200c406185f708d613940e893330faa1f4c46a8807278e097c6dd828d050632746ac8e251a1d13962358c8d0c7202ec01880c30bee348427293330faa1f4c46a8807278e097c1468ba51ad9139605d84e5191931de63b856d18f934a601885f71b6a34ac46a88091a52097a695c9090a22370a694c28d174b0f446ac44e59a42030c5d2848508d618e42fb84e5278e196c6948db489cb18e404c80310bee1e14117877f0f12232c46a90a110124cbc14a825f23a236ec1c082a9051a0a0c17583c907a21d846838c91062e014c2724ba58f0a1dfc2d785b1090a1d9c6b88d29175615b45d24d298b5e16c42b992d7173d34862358a670f0a08ac1d383a3013200c4061878b0efe1a4468f8a8926a24e5c3428dc3062e34fa68fc6390bee078468f93c722b236d42878dc29a3f232c46a90a110124cbc1d491d0991b02ec53380c30f161e143bf822b19b634d47028e0b191a0e8c69086911a521a145448b6b075a0ea42e6910123a132365338d350186382c2fb85b10b6a323455a846308c234ac00c86310bc64544691860707ca34d4061878b0efe16cc2d886911a521a149ec8c2f09c230da646ca67006234d40618e0b0a1a34b470185f70f161dfc3488d290d0a388c2e688d51012097c6dd828d0506323468f8d031c4b0f9c6ba4e238b5e16c42b9857918dd382e23f850d1a59380e01885f714ce16c42da8e0b100e200c3e988cf018e025c23486311c05382e01885f704be0a341e88d1e9c07299c7014e05806217dc53385b10b6a0744705820107a234b468f847f051a381412f4e0b816e0894115850d0415381640388030fa6233c063809708d218c4701d3c71a5137ee2d785b1174e15b45d04de7860a217a6f1c12b02cd11d62488a22817702ec28684749baf124446588572765372e3048043051209ba6ddc5f721fd368e2fb825e9b1b16cc2da80450086351a672c2ff16b51966215865899b3068404544e5869a09d223ac0bb19d211d4061877f0f1210bc2858d010e2a1c142808ccf0a2e33c2271c5290c4911d667480bb0186339423a8cfd0b6a16cc8e18cd9083e3224021828900521404678809b07c615142f9863709c622fc4068cec89c71ec427287fc88eb3394061822f0efe16bc2d982250f1216c420f81a70a16340438a870518e231842958a5a817702dc112822b0176138c67a8ce9040e11d22a2c5b30b6a18243038cd92386339223ac4751a02030c3bf85af0f121c5438285451806242c1f38aaf955e15b461f4c03887610bc644841f19c9242e552856d183515162d785b30b62) (ReplayFast.packedGroup 6 0x344428b8543180d28862d785b51a1e124423685b907ce30924f6c8df22aa23c23e8c7051a391756184830305fa17546bd83d11ac917561e382f505fa0c0c175877f0f1217fc2ea8d511a6e1c7464286a90db2356c3af85171aba358c3c5877f0b5e16cc6ac86910b721a1463245d5878e0bd418182eb0f0a08ac282850b0baa1aa41e88d0900a60ce41718275055e0e8a333c2bf04e9175609d85af0b6608941158d451a82145c2ea8d3b1452081c65d81dd157216e469f45d58b6616c42da85431892124469f45458922343a28dc4b116410f1e28d885d078e141c71443c78a3602ec333885d078e322c01685f700560f943e88cf90d32175468589ed0ffa1ffc2dd83050a8a179470249ed8c6235b44f68d7c8bab16cc2da91c30fa233e434c83e50a3602ec33385f70056346c51087fd117e1752510c6310c6e35b468647d18a36336a2eac3c719160a3c2fb802b1a362034687451b878e322c016828f0bee16cc2da843b031e4c9c52a8c851c52146c0908d0707a24c841818e228a370a3c2fb82fd26ba002c97f43c7883e360420f8d0b00a617540158a39078e359c2fb8a210cce00d408a808f084e146c175831f063621746838033051a4e04130451b883e0f1c6b38a390f161dfc3488ae70fa2146a510c41f078e359c51c878b0efe02ec51086910fa32d6417e87d09443107c2ea8d0b078e359c029822f0f120bac18d8315069a09d415482af1a46455c6c843c794b6199c1e385e50bee288252dca39083e342c02983c70bc600ac01a8d6d022a35f404785f7084e36449c288d5119a20243db86290a3600cc18182629473107c3428d90944302ec510803327a928862d985b1023a048427f8e288fa30f44683472783fa49e22eaccf90e4e107c2ea47278b6616c434c869b1c52451c52a45d59a1633e42fa83c70bca178c01587d10baa02ec42e86670e4e35b47148d7d07ca1ff44f6c63f1092348a2eaccf9061217d49a288ef101217523e8c5f511ce1f4418493448fa3239c45f8d0b0bea0f1c2f2885d0a3615143e893a31a0d1f462fa802b1aea109c382862a8bab342c2fa83c70bca237c42e851b04ba151617b82ff14aa341c19c907a8a3702ec333885d1a160a3465b8d06878f0f1c52a8a211a0e1f4468585450a360bfc530885c8a8b0f1c52a8a211a0e0a342fb8c851c520f943e8802b13da348c2a28667145235f431f85d510ba144467c86990ffa1ffc12e4545878e29545108d07051a17dc6428e29017600c42a249ed878e29543e88d0b00a609542ea80bb10ba199c01b812b014e00922eac3c714aa32147148a211a0e00cc14685f70a8b098440387e702424c721e3c7d11a16014c1178789058e0f1c1a6827a878f1f44685919d24120f1c2fb82f50baa0aa46858053055e348c2a28667105300d408a808e8a8b00cc2a245d5878e00cc17a85f70552342c2ea8667055e348c2a2c09904c61ffc8508825052a175c2a245d5806a00cc17a832d1a16014c2d78d81022a022c0c4836d22a628a467c8d7d0a1636242dc846d07ce2f221e3cd0b0176217465b8666805718043048607078e00ac64587d10baa21744148a5505ee2982414c6010c12181c0158c8b0fa2175442e8a211a0e27b453045d58c12181c0158c8b078e1804685851b85ea0bf452a88291a0d00ae14783c70c0e18240158a5505ea296a015c43b00c6181c304822f0efe16bc11287890b6200ac68381ad0e3a064c4f6870d147233e41f38a450a164db4654402b80c6181c304822f0efe08943c48a5b0276063c0d3802b19f21c543828a008057296c1e386a9060618243038c851c52296c090818f00560f1c17585d50c0216cc2da8e0b2386454464a851b1a12010400d87c50cce1ec417380990716340a705cd0b15370ce4172801b2779146e3048607190a38a4090818f00560f1c17585d50c0216cc2da91c322a23254684804100361f143d882e70716340c0508a290a35296e303860910ba296c530c51119f1296e3048607078e18041828e0494ab16cc2da8a5493db0bfc1e346dd8072357a2ddc28f04c1151619683391a72047c16743c78b76181c304854519f21c1470587890efe1c5436e885d02be14341e346dd8b76181c304854519f21c1470587890efe1c544f6860102761b7452d8501078f16bc5308ca9078e2a6a52dc22f044a069c1b6841f233a342a36ec5bb0c0e18242a28cf90e0a172c2e986c111da1f9c71481211c5516ee4f686070c1218042dd818f0dba322c510c41f1a1620a602993bc8b77182430388291c521e243bf85450e2a33e43828e0b13da1e142d880bb10ba199c18c81650a1a28a465487650a36150c2dd8ac30af631e2414c5b30b62451c52d86dd8c0e18242a28cf90e0a172c2e986c111ce2094300818f1916107c6858d39233a047c36e45458c0e18242a285051c5115164f686070c1218042a2882919b606245108b5b031e322c20f8d0b06e64672414c8290c12181c645843b0b9600b41478261100e1f9c3e48077001638ca414c9ed0c0e18242e98601083e342c8ce8053277a0cb469c8125059e20a43f38e3399b638ae01981468a8b27b430386090b96174c300831d06220c6c2a28033024238ac0a387df0fca20944028261051e322c20f8d0b1a721b748ce4e2b806606240c78c8b083e00e46858d6700a64f5404581150ccd)) (q (ReplayFast.packedGroup 6 0x18246e5876b0c5127264e489d9095e26f2979c1cd03860f22970c38d05cd4b5e29b8ba6a59f004c00c80908ff300443fc52cb8d72210a960ca170a52284a1b2c36515a94a7e29b8531172d4a4e50d8ba90a562e6a8efc1ef01a9214e01d91de901f203c4299110a5031d1c5c5526d867e09ea8bfc01322fd49ae4258408a4730d7c1b38ad6a46714cc5064b5d96ba19445a7522582560b9290bcad715d20d7c4f852078406036a901c12702cd47a62cd859f01b5477e0fe8167003e03528e4c537150d471657289f10a562b828d1c4bd1721468629a89f0a323029c06c517f803202328bec3a32576072406e4d8d9b1a01d28bdc243040945ae02a8420a2ab0034063515380320a8a8a8c0af0545340e0168d02a29b17ec9cd512980624f82885c03122d544062379354a1ff168493650f78bea4e8a86ec03127952e962fc8ba4901b17cc4064307860e4372865c5f3278d426e0199326a1330bf497f509586da4b02482c73912094226110910a8b7717dc2dd5077822a4a9a836c03104bd1f4601987d09ce317cc84c4e618be64e1272fc3cf26c9395e07692389c6706ec90b4e29879e44a26ddc02d1b75388e14493ba9c170eb49794e05847248926c8c0f5225935f63d191909a2f125468b4d6d807a121c8f44d67962212f458b4d638132426a2a9c55308cd3546121926a9a8f1be49494bfd8b1a2ff2691c6e10669219e2df886709352ff62788c50938b1e6c32891a3253d26b64e28c11135a12f45fe49ab9a4626aa628c1c30ac127164e284cf097231424e2c9d5096a271269fc2270442081a691cd231a7e12e42688c529a7f348c4e384b713b134de32084689a47133c26684b51391347e30684209a3b016411949b7a0da26dc4dd84b9184926de26784b5136d346e68d84cf099a13044de4d1b9a36276426189ba9a3713442628c3c9a23090c07882329a1f389c6fa91571cd1343608f8a5a9a17342c17a83091f91342e79682f71de9342668482f705ea3c7a684cef306123ed2683cd071faa0c2477b4d0785ee0bd479a4d0385024d9c0384cf9a33609ec0bb91c8999f48d41734cbb8b6a03d41194cb9913621f2633c5a70b56319a185c2c906153266793830920ad321e33985ee981b039c25f866309352fee058855708cd2e363be87830ec12ade3ce87149553092448092f514ab16c49404a51848603440d74a4f848a0f7a51fc6d10e350dee1bd81a8946308fc25e92ee91d711bc2488c26907700cc18488ea902b16bc2d88c11153e15e460b45d58a0a20ec2ea850b1b8d175628883c70a2e2174090850b10ba0f1c40a842f107628fc24a8ccb1462014c01c85d5149e06241f38090949f00bc8b58dda946308bc2d98225034e32940c783e7146128fe2858ccb147e293c2d985b518461e2c3bf8db509761a446174a4f8b6616d46da84af171928fe2d785b3185a276e6ed847d1b6920ee1e3842f102a16bc2d98225045616c42b3883b0a2e276c288820713ca279c616857118b9279e2d985b10aee15b461549e58b5e16cc2d88aa9156e15a455c49db8a2e159c2d98225045627944ed8511040d279628b85af0b6616c41f38c070ada30224edc3e7153920ee2b383c7085e205428285ff092a16bc112822b198e02ec0ee813b040e276c4f280530072279c0c4883b0121279e40a8505198e02ec0ee802f092a30343f288050baa47446e749e5827608bc11281a71942063c1f389e493b704ec0ee822f0b5e08942d889db034e279c65049db8b5e4cfc41dca551b5d205628283c70b5e16d4514850b085e20549868bfb1076366c6438dae907714142858511261a2fec42e8a290b6616c428b883b13b636642a18c2b08e636fa41dc511045e16bc2d982250b62069c41d8c99031e28fc527856914a120ee2d785b30b62150c62e8c2b149e15d441d8c630d9a333a5fdcdc70a2e0fdc21f8db513b704544ed481594521e2c3bf85b30b6a1a4440a8db51b8e367c6ed86850922145c626481599720f9c3c5877f0d2210bc1fb85b30b6a347c28b854317f620546cc4cb9885e16cc2d88cb90a2e0f9c6034cb98f161dfc34885af0b62373c6a38dae9953145c98f4c9586220b92647c4bb16e13206090811f1a8130360a5814305d6047408f8c0d1a821aa417282fd0672356a624c371035130362d985b10d4e13fa530c6a90db1296e01990cb04c128e617a8c8e8fa30bf41304545806a014c5124495878e10bc3e884950a89288628287148a8b16cc2da80bb10ba32e42838a291a22343428b854517f527ae00f801501a927a62b98ab88fa327a468683c7085e1dfc3c489eb0fa2344a4f5c9e91a1a28841e347d18a161c543e885011472333a4f4c3c707c200ac5338d03145232e405d89e91a3617cc31c850b0a02347468881210a2e1a642ecc5d909d527a65148cb9017604ec68985af044a08ac5148cb9040e077452a8d0e93cf063c4f489e70ad227aa52ac5b908f60f9c5564495878e10bc09d877f0b5e16cc112822b0f1216c452a8d13092a34345148cb9040e077454e8aa1153e14a42b5890b154e1b3438a4a55878e10bc3bf85b30f12142c38a87d1181a140451cc5171a2112561e3842f190204ec2d982250456344c24a8d1d1472141465c82071a22077428b8a9c892b10bc3bf87890d661c1438a8494947328a468685b30b62142c6898a210a0a) (q (ReplayFast.packedGroup 6 0x6c04853f38bde4fdc9f9852b126952de26384b1129d52d65bf8b8509762e1aa56c2831d91529e7b38283205d41bea56906f294e12d46134d1f80aa347aa59c19b046552c659a8b270a6227faa57c40d1a8d52b683794a7187952a6a548f5ea957097498b86c4a9530a0c81054a7a0de13042568c52a94b014ca4a54a38f061e1c29282270ac14d969b28ae6a90b1a647895355a0620a0c7b44f77a0c60a0c7bb451ba6aa528c263851aa907520ca4253bb95ca27c48f0c53715d1386612481a69bef09440d74def9c320a3c1408f748c1f183c13b468b8f3647843454a019bde280429489fa9bdf14dc9dd4c8f96f2323c5bb480b8bee10cc022880a850f37dc1438deea6ab2c8c9aa8b32a6cb4d9456f54a3962e12ec58854a1896231528bcd15b22f2358a70ece1d1ef20a047394e1d851e0a0c70e546b945e28da9bcd46b17e939be05093789c3338641418e6ea93f0a0474a549d849e0f0c8ca4d8d80863632a4dcdef050637da937c12124dd01ce01680730f8e098aa4cc7630a161d9aa4bc5f720c9524ea4b9493051a09fc70d5493a926390aa4bc28b051e0a047aa54958c1e09e2a49c2831c255246141936ea8ff0a04a3f548f8d361b0aa46c6990d85522ea458e5105063852a45c281051e3d92a3ec28128f952260af81a6a0d741ac5f95487a90e1304266894ca90f252c2618958a83b2c34584852916091dde3bb941ca90352041459486a9033d3c1408e3ea4a75204929548784fe385a5fbc4af180128b65168bf6a90b2c34584853713e9520ea4185330a6a2802a41c9ff0a722cd2a40c28f05023dbaa3fc043101551f602185fb101700b44058260a8f742040d654798bf60982a3bc68517e951d675884711fe151ce5c48537141d51c600b802101b951be30e868ca8db1e1c30693f9083941ae8358c18a8d712ec5f654698a464b32a33ca1b0a6a2deaa32c221045a046a615c577185528b629b8a2ca4674b4429b92328a9b1c8c0da85730a994ae695c8c7b18aa12dc60d5433a8664bf232ec24d0efa19729c3c60d270d518e9f385eea8c315d42df484187961b841ac82c9117a20d4420945f9a46084c1c4545d8b161d8289cc23f2271516e4d084b5133944e605f85772271516686f909084e3012c13854578b0a4bc2a2ac6510ea9514e3f488c8a8a300d406b41e5875e0792a27c4b318a551361818f2ca8973fe43828ffc9f2f3bf417a8f96a89323943a749a9a55626dc4d4519982b24662a0cc2d328320e82a23c0350119106620c8060a6cf4d9c03b5445896a27329ffc78727fe321a0eac18903a94d5e0089356952f0eac54b54438a0e1ac2908c7830efa4842a20d22f04b950fe16487f0945f50fc5178a34a87f133425b8a489f9f3cbc17a8fcea87b0bcc7e44a659f4a0bdc812433182d60cc2529ca65287a294c52f543d8a6e14c46324a538a52294aa1dc60d084950e635482e4a86f03d4252543585ee3be2a19c4c7097630a2884c02d22112f0e27a8520977b2f0c5df856b177950c68a38512a85f351c9664c758ada31d220ec60d08394b6e7ee8efd05f23e5a72bce5714814b3696692daa85b17ec3fa4abb8a4e2aeaa15c57b0ae630d25c6c6d31719509e05280a30465359e6b3942712f950a601e80d4a84f12bc4bd542592fe12d44be542382660e3417054218c860a8aa0fc2c92515507659a85271655506e0578232a833089c1a654178022006406e54158b1215720f2c7230ae606d40f24bc78aea15ac5e354138c860a82517c4bb145d4ff62bb81e2a5d716349fe518584ce4baa5a1c4cf27bd0b5e1b682d68fe703945a1467d8bca17a433e41e583ca1fcc8c2541196a212bc5a75151873e45441d0540f89e61482a06c2272185502e27b84510ab9502601d8166a80f1674106540584aa09641a554038f061df43b148bb93621c941d688fd0ea5224644888ba8fe3382c1d681b30fe15006016880b1b754ffe20693e4990f19dc64353fd89ee31429fdc59124514fe6290851d030610829fbc9190bdd4fd649f85eea7e724e42f753f183e203729f7c17906ea464a16bc2d7237d4fb69f68ba90a4e2e6a9f6c5330a5a2e5a9f5c61d0c462b9a9f4d0850a454f9e2799174a7cb13cc28e45c9849a17229f1c17b25494f865a6862315a94f7e4c784b513154f6605582a29caf2fcc29c8c3e9c6738cc432c8651cad4f569ea93d9171e12b45c253d9898212d45bf4a5b8242296a9eacb7716e212bc5b753c7830a0d426b3c5b70992359a9e1c77d0f0e1c52458c8b10b7d4ef626993bca77f0dcc38b53bd8976263a9ddc52b16554ede02a84a4879b0f34373928d25d538de17b8e36a7471ae481853a1896e130c5bf539b82d6348a97ecc5918f612bc6214071a5fa01c29cbc60726dd1fd601687f4a70f103433e53858a5e2e6a9bfc4b7099a2e3a39fc73f116d4dde0168dbb086601144055375830a0d3a9b9c4cd13251ece3d987fea6db006c046536b9cd241642199038a67b4cf440140eb8c1603aa9b4c2210cb94a7e94f9292a5c304cc970536589762b929aec031271a4cb412f5355895e2c629a8c38b064d4d16019825e94cb31ec532852b18d54ce65e889a5097a2f6a993c98112fa4c8625d897ea63f016c13d51df814a477a98ed0df06a14c360288524a5ff14ac605526d839a0e926e5c05f04f1276602d926c8ed7) (ReplayFast.packedGroup 6 0x34625f6c03d061216ec41dccab022a20ea54cc5ad0b4e2fb2244c48919a216a42d583eb07de226443c84e7198a1404664847917de13c45f848998b56169c44293d690ef181c9a787050b07212c69544898be212242c1847b1bb221dc87983090a1a33ea43bc5f10912160c23d8dd90ffe21e428084e71b99160e2f884890b5a169c2c187ff100e212c43a934f09ae363c08181051956210e01c883b887a534a2c1c5f1091200c46f393951aed12262d685a70d0a11f426a887710de21d440488cd118e474432b85cd0ba21ae431243bf8bba17c42028de10912333423e83ef077e160c6ea8cb91b92141c1f58cf703ba2a622c7c50d19ed160e6f0847d0b52169c1f58bf30b0a2fc21dfc0311bc211f40e883bf1baa160c40391010fa6368406380970b1a119a2c1c03111be474c67b82011ae50efe0e880310b5a16a42d387471086160c6d088a10faa202499991d31a5e35cc8c383bf171512266f085f1080a1224235848b090e37546d08747088e215c46590bc891300f46f085dd080a16a42d38de903a212242c78dd50e8e20ec2c180970152225c6d088570899163e2d485a70406163c6b987491876161c620483b8b5a16a42d387470b062264437910309ad12260e8847908de37546d0848903fe080c6e48cf71ae61d2441d4de9807a37842d685a90b4e037404b80a91b4218dc237844f10b221bc6f484d6a72b0a349ca53718b56169c9eb4de98206036a6f2c0a901b1377626a8873113a13ba6e8c3090b75163e2d485a70b1e166461a44498b5a16a42244d779aee0f446b04cff85520b12089c1131975139e34c85a90b56139a65cc5a90b561a642778cb909cd13be2d485a709dd03a6074888299631a642d485ab196133560548024996321e4273457d814a509c86b8113288d13be3a3857c880b547c66a8cb109de33fc2028dd11b5316ac2d3818f0a7a4c946c9c879110910166d4840499ab3794202846b09de33fc66a933f1b2637446d4c5012a2d335601c840508d617746f4847d08f211bc66a8ddd1b5202a4893858d022a035a6c9c43d1b264d3c9b893249603222c428469f814602a48564405aa3e13bc67f84051962379434f886d10e6212c42b8b012a323352580d34f1b2637a42238da9090e0a3c2d685ab16022c442068b12888f16b42d48637088d10166f2951f0d3e21b4425840510e6222c01c85ab0b4e4d3c6c9843d2a2a02429a7c5ad0b564d3a34fc69f1bc91f4614687d08893026c2245093a1264c92a8cc5a90b4e1eec44e93251ba214046ee81dd0afd4c962d485ab024213a261bc857112d13be6f29519186e36a4277886d0d3f16b42d384350d3d13be2d685a90b56215c43c84470892175c00684ef0a0e374261bc50d186d35e609680249a9b212c9924c379bd235e42838d4d25f654642d485a72a3630d49308c36aa37141c6a692fb0b52169c1f38de5086a30449308c12a75f1bb48ba4d4d8a0e37446f48d4d090e3354a8d93af2a3f10d46f253afaa3216b42d393aeaa3721b443b88791012546c17591d09a9b37a4a8c85ad0b4e35346f28685086a2fb65fa8bed17e654763d590fc9a9b141c6e88de92a3216a42d5951d10f6139c3498d4caa3b109ca8c85ad0b4e21bc9d7c4d51af31a146f24d4d9ba237a46ee85a90b5613a49d7951b023a353418982e91af21da4868874d1865546e2d485ab09d2139c9d7811d0d260b9c6a655198a1a545e6ee84791bd154560c4853c880b16b42d5804100aa10146c9469f89aa1a146f4409fa142027c14b81b70f610b3e34f82ceaa271c3421d862eaa2301f48c9444d8c6e1132a87c7a7234d54363cd85beaa171d242fc8654855b03b4156550989a612fc5e752ab93524aac5f984bd17d9504ea0993892159541e377878ca79b02cc9e6550180be5402a82c24d0b8541a63be84a884fb41a413e4ea185ee3a824bbc97700d627caa81ca1f00d22672a80c6150841257e037806d12bd53fe4628624a9fb1bd429154fba46a0b8a98dc5fd26351a8e35286a30f19502e398940aa9f305540b180faa3b303b48ec54f78cd2099c47d54f58dd61ba42f754f38f520de4a7354f186ea482aa77c6ed0e2953b637694eb881a43d411684a8a9d3103421f54e78782293aa72c79d0ec144ae20692b49033187c3cb80e52256206471454e38eea1a32a70c02108cd01ee376852280f301ec0008078a9bf1e9c2e054dd8c221e3257ac61d15e9531e12a82bca8df1e5ca3742ad8cd248dca6382aca67716b41e7866926760ab2a6dc03304c205068648140a9b3056c10454d78d520ba2a6ac08f009e015425454d380aa023aa68c3c106ee293aa67c59f0ed153363c187790d214c760c28d4721a2372c98e45938b264bc2a65c6cd156d532645a9237298f21a4410414b8baa030a0a2c24d25d900160a58005028920fe3cd883ea98b31bc63e8573158d50763108688a62305ec988483b8bfa20ea183c5f9060d503e378940ea7370d7c9cd53e58de24f922e2c24d0b89484e33492128b7700b42dd53e78bf641b216bc6f305ad4bae39892eaa6eb1bc49f3530d8df24dd26e5c6151b95048e0908122a583015498647778eee5072551cc19182615b4551529f88fa11bc7535293a5264a7c96054c38c1a17baa60cff905063d3aa5fc27f1edd52f61418f58955f2abc61c54bb9ea60a0c80154b9802a))))) (q (q (q (ReplayFast.packedGroup 6 0x4ad46c58dc909ce21ec4268403222218049048d148acb1df4251441580b2314c22482470b5a16ac2d38c4b129e159420a842709e20fb427e84130e62329c6e4855d1b52163a20ac5650b5a169c4a785ab189601642138c530892091c27883ed09fa10542098731194e37246d48cf70a1a15840588885838e00922b2c05918a6091c2d685a7129e16ac625843d007213f627893e5258a147c3c086f5044e42142f7845f0ac9016662982470b5a16ac2d380591896253c5ff888517fa319c99f858909e21bd439884fd0bde115c2ae4c67885210dc6494bfd8b4e16b402c88850b56312c9628c5289fb13f464148858b4e16b402c8bff129e16ac6258c67110a2ff4641c6f127f1319e6298449048e1bd421b8ca7267e00e42c492a5044e4a225fec5a70b5a01644a785ab1896314c12384210e6217bc008888507ea222622b9414910b13c4629405998a62214278805890db321c25184a908b608b4a7e85ee80b3314c43684510b56169c6048885086e01642808a9880b3314c43684510b56169c6048953110a11241238bfd084601644444bfd8cee106c8568ca701f200e490f486d8b56169c604824710da30b463384c3098a19dc641488598a6091c2d585a717fa3024442845110da30b424e84c3098a320e63289cf17e24b34863933f2291319e123937b084522162d585a717fa30246298247110a15941148889911242b2442cc53118e16ac2d38bfd18121e0c85680f5139e13144424bfd98a6325c5fe87870f061274982852097fb325c20b8c53048e328c11690ad08a22ff464f873097fb314c651822d215a1144224824707ea4cfc00b8ca7086e11442d38bf302f628d463390c7267e2ff4a328aa1135e02fc65a818f1905328e64b841718a6091c29087810de2127c856845b08a217bc64fc01707e9127e114849f0ac9325e28f851d045a1e1c2544c6b848606ba633d117007e11548424c55a9c217ba629d14f186f16a42d38b9e9827128c2528787181708b42924a99894612943c19274918f15742af878324f5223688091d0911316ac2d389530b5a312c2d48c5d0f0619bc6438c6509ee130c2ae88858b1230b2398c7310e6a17ba43bc66f215921ce07a84a890db16b42d585a7185a312c60484c3098a31946c889ce907720249f3480d8f0e127429246bda90e2512227c2af1b95112620284490d0a113c21a86bd10761404406483b886a1a142d685a708f23772406c5f510ee361a35ec44f080a10d4446444f880a112434285ad0b56169c227880d0d7a11e421a870509aa21cc29d480d889e10d4202870508921a142fa9371110a222c4438879118a23a427386250ba61434360830919dd1af621a886c889f101422486850b5a169c21a86bd089211f423c844f0a023322227c44908f211ac2028435048e431c21e8507101a20ec9b84449889e10d423584050b5a16a42d39371110a222442b887910e2226c27384d71b9a040c2248cd1007a121c2458da51bb20efc2bf8d3303a20252224c46b0b52169c2248da5090a3764283857f03ba33ea44cc0fd0049223644c884b10f24d3c2738d8290e721c4444486d9b8a4dc46c984e69077221444688791012139c41d85011ba233ca41dcdd119dd203665193710a0222146588c9e891321c4427444f886a091c20285ab0b4e1c1429d888510964d3c6c7844f195610f499f444f880a10d42d585a70e0a14ec442887909ce373444688090a0e374467d43bf8b5a16a4050863f089d091e2028247077e10d46f043bf884e17c42ed8435086e10a46538d8b26960fbc2d485a7077e372428084f11baa11e43a38c3524c630ea1dfc699077e139c6ea888310f214343f488e719ee00cc18481210d8214e40a34447888e30dc27743bf88f232e2123c405077e122412344db840635b2244c5f1091220ec26d868510e60a3c40685bb22ba0c244368d6d03fe080c670486d8a1a339a406c83b0d0a17c440087b70e0a18ba26dc68510e62034436803d0b5a169c6ce80a9118e201c43a910309b5231e2dd915d061235bc67981fd1ad921ce2d685a708de111c26a885990de2162406c6850b5a169c23c874709aa21bc43a88cd118e194c2e8828f101921b634285ad0b4e11ac245848709aa21b44398857113a111c2778d9c848f0efc202883b0d0a16b42d3824708d61af626a887311164dc2123d14f080a0efc12387050b4e302c54c86bd1835302e2d685ab0b4e312c6338c018cde2fc63d286908d7b10141df82470e0a20ec24485dd0b5a169c35e843d15323154337912d0d2208b49834a998f4a53ba35ec5ad0b4e10fc2069131184a11bc64b4247877e1014382883b0d0a12242ed85ad0b56169c54c86bd048e306463294e918a5091e01e85ab17e210fc60093c302e24bb43d38223048e1c5406b93570dda02a49954c018b5a16ac62c94e918d52fc66058c1f0f4e53ba54cc5ad0b52169c1f4848b090e300460c8c1324fa170235ec3bf080a1c1441d86850b5a16ac35e8a99185e309c62193c329d91af620285f1077e122441d87050d0a11e42378bef1b3a04549038d690e920c1487680a71a4a18e432a88d1119a235c3db86bd0ba618925f7c0a921d92fb602a843d012120ee24485df0be200f43829371110a2234445884b101223149a78d8f17da33ec41d802d051e37ec9ca862b1a923584304907b0672) (ReplayFast.packedGroup 6 0x50a5fec84d08052fae9e886c497c70bdc18283091de12ae655c82f506063eb255ccf1b05e63bea54cc6ef29e11f0e0b587c32735079e0d983ad03cd163e3d4858e94cf516486c4a59853e03e4a0949db851e4dda4d7c50b040d26a6285820892af182493947b1a6620bcc85087ff23a109b6412869b023e1ff43d8826d215d24ee2d9923a91e748d417448c78d32048499b41c7838e13e42af488d856a09e232dc2430411084601b8d78821b18dc237865a820f041c108810c910b039c93f8c0c8a9f16fc910854e9083039c483483d8e5e458a41ac4c9227120c63c99454905709dc13a85e322a5003e1d5800e902f1ea454c480d853e02aca0d47fb84ce039433288fb2432042a3efc3730dde1c72167c5fb0fbd049609282ce8fc717dc12e47e18f0e52941a740c18062098c99680c08fbf00c444647bfa58e2eb23ddc257298d1ee6868907e8f6b351c6e5930c85ab0b541a447b3a4960812137c7b504dd1af6141909a8d4317ec84f93e68c07182431445a58c72196a1c3c0990f6108c66da80c3070e362420f8ca51b76200c46782311452367c7308dda8a7b131c5c74387870e030c1188a291b3e376c6da865927950e2608a89aa870f030c1c3828f05060a340198ca51a260e246ae4495897e2e3a118cccb00620e1c1188ca51996107c6c48ddb27ce20043db80c31ce236d2199c4d3164108c666584951bbe17f41188d9f066600c412f88070fa6299c6968ddb22b636d2199c031070d08c624a8ddf0bfa332c2d985b506660a0468991c31b1211040318ccb046208942da853d0b4a36d408d8471092234c22d2c2310b5e08942da8db5023612344d4433381360f8c2d2803104be1ffc3d883330175125624a85a58b6616d4021804518bd125666589db199616946cf8a671a5a02642828dc707ca12522d2cccb07c6026c24ac5a5066612522d2c0310f721f3c062853d820a36d224ac51119e90cce090811f06650e1e061828d051e0a0c6ae8ca5029612546ef8387071213b6184870526350e2667a80bb196e332a1c3c69b0d320cce6a28c851b8d0c2e263950c84371a642764217890e00f406b4213838e04e20dcd0a1052906de2fb828f1b7648bc9dc416f8f66097a007c35905921b8439287910d72169441588f311fa0c2c38787530ea200cc2f9856702de20f4705911f07120e1c10a8213042e06dc0dc86391a46210441888350d02180c10d8623051e0a0c00781430fbe1f8c3f088cf110e195c2ba853d0d7a1ff43d886a10a2e1efa007c5370a621af40078851109a1eec19988b28d7b4bc449d400f801e220c3fd833389d21a82007c817001e0a543df86690805086e019825f100e20043f387b7028614e4314416f8d721c943c882c906b2169447e87510ea6159c37088f30e1e17cc415830b006620bc199939b1a460a0c304821b02de210432f8681101a4bc435e480d8af214cc0a194530c511af659986a58f5a1a422d2c82d1072517a2c3c3bd232d1496376851c89430de48c7449f8d9e1b1c2f74059a29e016224ec5872409116e12581a6882b072c44243d5806a3352123c241034d016602c85ad0b4e2e3a02cc415093a128420283d5093e01643be85a7048e1a942d286bd0bde116c85680f51a361492352c49d0d4a127a250c41500b212741ea85ab0b4e12844a9849f24fa116c2f78bfd0b4a3192352c589250516963d6849c89ef1644a82449f986e0f563d7849c80b312743d783d500b21a9c24e877d0ef616a42d585a718ba13dc2068c1122ea2964363853918e10f5602c86a7093a1df43bc849f08a2128497d856118a2087c11385c300b21b2436586a90ef616ac2d3940f18d230b455c8bd317d615ec1d78d431ade0b245f183d50699127e251849f215913de60584a8893b1274250c50b00b112764d7914f00b216a42d285a70942255c352880d081a105c24e8c110d4610542f78453186a130c27b480d935e01642828c968d4b453c2d385a90942255c4d78059082a1a9460984a30d4e321a352d14f094216a42d389af00b2103460886a50d8e4dd4638853914b11a968a784a1082a169c2d48957190e169c250914f0b5226bc2068c11215a03d44ea84d109ef43f463744a1935e128427888c6894326bc8a784510d4a08a4250921b09ed1a96228845b135e0164224880d0f061a94254840d18a6320c02c480d935e203420684a909e2528a406c5a500b226bc406844908b6319c641c5ff0bdd319e2288c53802e17841fa480d8d4e1584113880d0d452ff62d485a70b56317433b8bfd08a230b426184cb1812273c207887297fb16a42d385ab18ba016428288c695330dcc52747318e6217bc22d8562935f453c2d385ab172d21b60e687390741163e1be824b07bd156637690f48a4b2fcc4d784cb183113de07a822d0b4a1e342928417081a169c27b84150e6114962928559094513de4a58945098a245a22ec97f09962cca224c677082e12a220ac5ff00b110163be877b29d5091e2f285e7082e21b202cd14f082a016462982470b56169c2028449081a10444a984f909ee0fb40128c8708ba03e485644498b56169c278895309f213dc1f68501190e2a64254845d1131101620a8059048e112462984050b1e109c2d585a7087e329c6e48da9081a10442078cf712a61cc4286803f118e158422e88848b1f109c2d685ab087a)) (q (ReplayFast.packedGroup 6 0x328c48c89351b923756298893e9b93096412a8dc892b325646e6c2c31279371e11083de9b4b091492449598f760aa41628da512721eec12c801d04aa005c3d68dc7123e37140c4808b12b2373449682671c220bcc495894f1ba314dc49f4dcd831217b412c85e10bd609542f3855527e537261b9834a9947096412a8ca29b8f244c48f87ad00d237163dd85ed04b217842f582550bce25049fb824b0b1e25441ef893f0db224ac1b886b9125a099c7a382f31ed136963dd82a922960b126b0c24b2329256612a8d612925254612c8d2a929f09641bc8dc4929b24ac49783a91235252e4958941075624ba4a4c17b00f524a6366871a8f77247c49482c10f75245ea568e92922b1e7c34847bb922a245c8a789290f76253c4a58949097625324a7d14f12521eec4a78951095e25624a7d14f12521eeca5b491792520afc48b894f04aa3694a604dc58da20c8a6d2c255297d253e12a828d2981245e6e2893c922b369449e8915122e253c6e2c259003a095400b9253011606841bb837d1b8a187c7e28f2905ea24aa6e2c5ed0bc217ac2f393f4929f17b412c801d0bc217ac12a85e7002e5204045858f236a53049fa835d1259245e6d2893d122a0f446e24915a29e24a43dd894f122a245a4a7d14f12521eec26984bf129d371600e8255002e52046dac3e7011d245625d89149b4b0afc4944da19eae0a0c8044cfb99f6526a3ddc0ff0cf61eea6cfd02d05ee3e9a6cec25902b20f041904d7984b21fc60af8326839b07346bc425184a247fa3b6c67505791d6697b80c902351d5e3ac876d0ead08d611a857903221fc267bc7810ef60ee467b83a09b270f148b14d91987e30a425d92fc956f1b343c08ab69a6b0e841ce86471a69363e3d291bc9b1730745508573182132962228ca52415125e30485f7092d362626984c71319361e01c808e9b073adc80f81dd1e2135e612c82570e720e92202c40521f9258e26584b112c535de377834e9ae70eec52747658f021d926b7c3bb013935a61b0836716b535861e8948a9abb1eb4a734d498ef20f7a6a2d449114d350e1aa91849a6709041028d31844e06a2697c61f215134b61e092c29a57057c1bb83208ff701a43fd4d2586ee4592221c44321d5348e115878c86971bbc1a5409d83820e72023c09d008d346e2fd863725ce098a305c02d0bf6427c12f42718c1609c268cc7810ec52f8e11f810895732f8c55c4d138f2e039c25f86630c3e475a345c23f0d1533ee147949e99ef087c1ef4cf585ea3f4a679ce1d1bde1d34a454cef848a0f148ca4ce79d423b520f3c0bf03cd1e860bd851e8b8b1e842e24ce1817e323266ac22704420822668c66f094522d69269219116912ae07f84aa999b291c86f8133218529761228a5c99970dd492c4cc9898e19443454cc5a6a20caa65ac241257932c6006814699573ff417d902486f705ec1bd49f395e627cc29a8aec994f281c29a8b4c994b184437c934a99470dc48da4afd95fa003c5874c9f847215b44584c93896a2f6a4bec4cb096225f2642c6ef25f1320e25384ec98df07fc9024c67932a468c5d34c5fa8e62e12629c5dd27212c8e59184bd16651ee60bf87b897871bb45e14c378f0e1df438e49a597b613244d24c13900217449c547df8f521f7a605d2d71431280650094b097fb1bb437c837e853f0a8c14f864707412fae3db860285a312cc590429787060b4414b414582e2051404548b38cde50ea428c6ed0e391ee637685208c9f08e42b685be8c9b127ca7746498e9e458434345f182f24c7a2ecc5d90be225d4037895c8be301b403589f08bb32b6c4c580691419155637c93c68aa71034439454187560b2494b92e9251509a6304826889db1ee48e143f38c8a1554233421b8166192415142138a2e181c1f087050d320fcc005840910a2212c42688d7117e22cc32686ba809b11f423f804d1f86143477a404d88fa3f14026842708fa086c7d7843d181638d2026c46b08fe11f40268013042600bc09d83f50bfe3f2468587050d324c6a200c5011f81084e1098fc087e71a6430385f90a2e1c14275887b10f21edc47393d284370fcc10d850107c211f418488df0ffe201443c88d71f82048434c84ed0a82100427545418bf21a64327948c87e7086c285847d1f91086e23e847f1f85013623e847f009a084e2808fc2809b013423e847f1f863f0428581211f92063c609404d809a1774318847d08fe11ac7e1850b0a0238d47e08fc9267e10f41f281210bf21a647e28faf0a2e181c2ec404d88fa11dc23f846b0aa611f423f8fc3024211f423b846b0a16013410984271c6a3edc7e4843d08ce11947e28faf0a82123c303851717fa086a109c50b024204ec23e83f2809b142c0908213027611f423583f5009a0fce685818f2215084e23e85ff1f9211f423b847f08d6154c1f985e10426009402084ed82420f94017830911be44a49c987fe84270fac2ff85f10bb600bc23b847f08d630dc1098fb91f7a3efc34c84ec8427006c08e813b08d6119c23285410426123c0bf842317d63f347ea8fb5085e181c28b93b497fb2ff443d4beb8612237c3ff8805100221e446b87b704363f2c7d88705085e181c5f54c378a0213e42338fba98270c248854c0b88fa3f140c78c0a8aa73f0c7db85531f81302e2f9802f1b760a3c40387f50fce1f2405f80770016) (q (ReplayFast.packedGroup 6 0x46c2185c56906152f1e1b58cf728320d343bc8dc6952b0c24a1a495b80260064057808b034652ca4aac03524cd254e2db943292a30f9c60e49498c0e145c24893b4928303e407e92a88c5b18b40bf851e927f2f1c5e4856f17ad24f654a857317ad24e633285ca926f3acc17b8e9a926b09048fb815b1a6124963cd868c92473e6c17a8f0283cf08dc2bd81e68707005c491416d82d605b41c1491f802e247a432c0171249110e4328442926742040d3493180ba3472497c79b23dd24b693482069257090c068859d1233492c10346fb86821bea489c36d24b122f62cd87689177033c8bd481f8482089c10280c9019e4202407c58d038625423fbc4f1254a162ca06473b836a08e42a746f189a608fc8c6462f897e4c82316c51d1a8e1bc417245eb8bfa0bfc14690f7262e09722f3c4872262450439a80a9007a35b406c913f0b1a196c2838c508b9715d466444a1847601ac8ee946e8707203c138437b8c5e172c316436f8c1a53721a5d0ab01d507361d5929682e71b8c5ad402180664d1a00ec0331ad5005e6bf8169003a095400b834b06de244c1e88021127e05cc48c808b06b63672010c36f122607340b483c11236008400b80d507a20d2c6bf801d04aa0d7474780bf12623d3c0828db51c2505ce1b78913039a05a43dd82a90782246c11b83b9125e06cc07283d707a20f64162834b1afe0f3c1bd89350b5605cc3fb881f11f6197c5f8436f839a0d2c6bf8169074e1eec1e785ed0bc217ac2f38955125e0dbc1a9835b06ba4fdc49f824918aa12841ec82c31236250449e87250cca1e4c1c1837b126a16ac37388bd1046476449991e70e3a24e43c390e11262114469e437b8dda0dec18f87188707250449e87930f76199448d8249125e0aa42f68023004217ac49b873b039e0e0c49a85b30dda05ec4a4878d232632ec9c38d1e870715cc2d486e711761acc6bc436f9afe07344aa892f06961eec0b483d907860f441618941127a256c39286650f260e0c49a86ed0da21c620e6c34b12560d546bf816904b2095412b83d11e7e0bd416482f71dbe24bc7ac81cd1ade0ef449b891b1282143c2b98f52869735fc12c801d04aa005c496836f125633fc8da834b12320d844ad82c31226022c6ce436f84aa24b46bf8169003a005c4a98d2706de24fc1b3895b0586244c04583d11b3b01a4709495b927e35fc0b48255127a187c1e88f5492ab0ee40b449538bda17842f585e7125a349c9fb436f84b209541b7834a928f0a0c82c494392a6251c4a285291285254e4a985330a4e25524a9c95b0a5a254a6cbc2831e0d35fe3dd82671bb1349e12c825506da46d2681c3e70b4533fe1e8816899d7022499f4cc19d1e0a0c7574ca38dfa48ca221c56f0885326e396945c936f26dc95547a78f4e494262ac3771b3922be01888ae8fa317dc3e84b4382ee5442250c7a90941085e054821685ab05f416a49c58b12502a02cc05919d5256602c8c9a929f01646dc490f80b236ca458c0591a4d202e02c8cc08f8701646de472180b2365a370c0591b5919a602c8dc08b4301646bf40fb85521eec07d4597847222c21e6d06f20d50e7e2138b42870b0a3ca0043838b560f32197c575138906ee147880a82d3247c1cf83850e420b0c4898599127205a449884c9070625620b4c38518aa0e0c390839f0f760f3c12c82550b4233fc2cb923f0b5206ec3e1891301ca08fc37080b7121e24cc33484bd249a491c3eb8169227620e41a888fb223e0cbc496490f870a0e7c3cf90fc8dc30e7c4878720870b328c49e8c5507061eec12c825504ae247c1338f3b1e820e14164892b129e1b843cb893e99471c8412c8255125a155440b8ca31ba91f0e39090ff073d0e0e1c18d0312610e0e390839f0706166449c87c3098e3732681c721073e43fc3e143838f861c841cf90ff0705243e2d0924e870724c412c8257073e46e449787c302061c8401082550b3224e46e283831e863f1c2fd804d1d3e43b471a80431a0614d44874dc58e420e7c6e2825704aa3cf401090ed1c4e0a0448f4dc58b3e493a69ec0f5215933fe1cf879f0e4244bc49b45978e42165c49c47c39226247c390839f19fe1e7c8978c551a7a37143dd826704b2095449f89370b5206ec3e194d112560b24181815b1db91f0e3dd80e5079e007400b808b0f8624626e2c25904aa24fc4968555194624d429889189a7b1c8462a801d002e163c4a78817011624b43dd825904aa099c4958919059201a47084c5584b2095c1cf91b9125d1f0e11d87c307063152390d14f0e4131563dd825504ae099c0348e0e929b016469e472192721c8412c8257073e46e44a68d7d129e374448c47219272246c1cf85ed0bc217ac12a85e70e4237147b18dc90b3651c44988c551d223d9c23b8f5c9b93162c1cf4dc5873e159c2b68dc5126d1c863dd8dc90e4224b267fccff0f75375649a8dd51231371639691629ad70bdc34d931a9a2b01646b5495984aa52a24a8c24129b1252e3d592508e43099c48f439f8f760964011825504ae005c4ac8dd9123e25041338793129635bc1cf891b0e421de43708dc5125606241d7813f02ce3b824a5c95912821e4c3dd8dd9123e099c12c8255125e1c94370894b12560b247a046e18f76247c1338665079e09544a78951127e246430f86e125be34549464dd9925a372612c82550aaa) (ReplayFast.packedGroup 6 0xf1c3bf85b30f12030c38a85bd1b8636046df83891b5e1b0621787050bea145c1098c308b7b1dfc1e387890e2a1e2c34880c30b5e16d42de86851bd61c146c88953294116f6015877f078e1e2438a878b0d22030c20f85af0b6616d452992fd0e0a36546f588eb1b5628a455a88810a2e374a2d8c82710bd15460ed80c0845f47440188826844b0de438c414b90021edc9cc402b829616f435982250bfa08ac05d82310a1a14046448ca100661a64090814709d6145c64580c300561c142a8936e828f048434c822b017608c42d785b1110621e43f488e7028e4354360948d03a21d0c39e8d02844b02ec118822f0efe16bc2d982250f12109c28681a7112116f605d82310a1632ca0a5c14b0b7a32ec1178225291116f611580bb046208bc2d785b3044a16f2371c1b5193d16f65ad86e30a1a069a0a5c5bd0efe1e2438a8cdb031e052a38bc52916b51af624590c68b7b10ec061438981761404118414b8456030c0a585bb0f8e1af2115c22b07a20e22115c3c70b7a35ec181822b1a0116f618285bc8d7b00b4021828100ed16f6184822b19c50e261c483c71aca0c2405d82310a1a337a270c96712ca14a44b5446d80224a121e3c0bb0a1608c21c4c0bb046208ac28582fd05fe3402115c0bb0a1a08c205dc46d07ce02ec0c484e081770f1c236822f0efe16bc2d982250f1202ec09d83e70e3a06a496640bb99b60f1c2368567044a08ac1f385bd083e02ec38b8d530d7a0f1c23683e70f161dfc2d785b51ab21a441c447178176217423683e70b7a107c06185f7051a0bf43e8909b2646201c40281210fce235c00281d10f0a1c1c3628747195902ee23683e70b7a107c3c483c70efe1c5c06185af0b66238c05d8b5b02be4b3205dc789078e1dfc38b8507027602ec06188e3102a0bfc17d878519ae07f46bd4815878e11b46a98cbd1ab6121c62a8d548b7b1e241e3877f0e2e16f40618c9119660bfc3838b5b09c2057c8d244e1878e1dfc2d785b30f1213823c2c46d07ce030c2b387850efe36546e187610856205235ec2071ab2030c21586bc8b7b11b41f385bd00c60f1c11785af0b6608940d692cc8b7b0f1c3bf87890e39138638e92cc878f16f42708265078e030a2dec46d07ce16f22eac03702cd16f627085670f0a08bc3bf85af0b661e242de8d751256030c38a842f259a44542ea4973977614a45df492b84ca052a448c715259916f62de84e104ca159c3c2877f0b5e16c40a585131122137c63187611779224621780c28b7b138412a846d11221cf42de8cd307e2030c4f28a2b00a6361c4958972945708bc2d785b3044a069c96649e59122334c39e80c302ca25ce21788148b7b1b442de48918ace1e143bf897306361d8423683e718da11b41f883e709c208bc2d785b3044a4c4c6af89e5183a224451d49e5886210a464e49738ace27944b9813b14ad25ce27082650296159c2d985b128620ca242aca4d08d11ef62f192088d7b159c3c2877f0bab1d8440a44e18186334c2708435085e10ec64e8cfd1b0113864b98cf119a616bc2d985b109c21754608852b180d17560c48505027611b42b3878b0efe16bc2d98225045616d496686cd102a081c24380d10d2226ac6d785431b3113864b98cd319e204ec2ea8283045e089435e84e1083e069c4fa46bd8b622c1a270c97319a633c435e82c70a0a00cc2ea828309c2361465693cb1b5d13861f2897319a633c435e86a908da0fbc12c878b0f12185c2f78631006617dc2ea828300561ef427087fd0ffe097a3dec5b316091af62828033027617542d785b30b62320451c86bd1a8228cc5158d39180e3024888856d0f7a2152519c22f044a16c420f8be5034e34ec2a18a32947314142ea802b1a2e107c3a1818f1472146268bc5d500561d0c24b8519117e0bd44258d41199234e2678ccdb12e5334e1f3846c9993145c888483b9076215265dc5af0b664a4a40ac5af0b62362c40a856d0ad62a9a631c5b10b6632ec8a38cc919e12af62fe82f7291d295e23683e70b5e16cc2d88cd318c631a42b685b911222af468b8a5699a711b41f385af0b62334c4a88c170b7214ac2b68a3b154e345e0ad8cec99a716bc2da852707f2315a636ccd30b5e16cc6108c6d0a4e31fa669c5b319a633a62998529181d334e2d785b318d214b460e49738186345c141846d07ce25ca656c5b30b62352c8a38dce98730c1412e88051006235c4678ab18d86175c8ac49738efe16bc2d987890e2a1dda4b8c42b195925be4b9896f0ad625c2448c52b0a6a303a2a8c2651ae1146601994908927145c2488519092622442a84a2b9a82145c69c481ba23e206c8ec46df8dbe1e5c69749e58f0a1dfc515446d88da33a423685670f0a1dfc2d88cd31562279468f87610d9a14a461c4d1f88da334c2b68a7e99bb059452e4cd38b6211b466e8cd29a3b00d49d4808e99ff2c742b58b1499ef00640474c3586fa4be2558c46d0b5e16c45558c41186a15cc5564aab98762ac42b58aaa99d316bc5c24cdd8f0a159c6c94c3b8ada15e461d4bcd927e2f32669cb830ad62e2a664c3091ba532ee65d8d0105ee337265dc30905ea353a62ac5b30b62150c674493d927a2f724f3c011275111b64f3846d08f211cc6cc446d9b4e11b46df49e78b6216d48a089e719a611ec6df49e788f211fc66149e593ce27925ebc59b0d9a)))) (q (q (ReplayFast.packedGroup 6 0x2a7c553856d182d29ae5878b090af229aa79ecf4905063f6a79dc1690416083401b924a9d4310542af4e9b9c9e0a3c8144e73844e02d484143518192033c1a84e0b8aea382a72cc39902660ba21a8d083004a08cc099835097cb10545f24e1982ca1eca709c0ed2675384614790029c1f2cbc2b98b369a771dfc69d4e0b8af629ba5f6c03917d9371e0bf8dc688271bd42094e0384fe3dea6fdc6cd29c937ae3cf86910f065262038c02d00e1109602e817b084937a63bd93da9bcf121c8984de1862a29826efd36b1bbe40f421c8e589bbf10ac2168e729b37366ca3d4ddd8852391a6edc3e726f9376601e8e02891311d424884889bab420401281270351374e88b8dd18a1a123242cd4651c31136624893b310b213626e1d29f28e90e5e1cb8dc2960b17fc1fa49f5961227d42958b049b9f1a8c3c583289b9b0bf417f8f2c89c313841a64dc989c246fa64ec22d044606a24fdc9ff193a27ea6e3c4f50a3d366e01d81aa959f0e943998d9a95832b3c2bc856b1581371639983a48c971e043254d7b9af62032150c6470541192e32584e09b8708cc6e0c12f17a11ce639c926c9b7f00d48ef892a9b7b36b43f44db98f52214206ec85d01b90e4e3358d9485430e4c1504db588aa42b26d9c7a912c936be02d827484fb088c9ec85e304f936b63c0838f069936ae3d791689b0b36147844da78b7a09ea6cec1270f0918b6107862c927724ec37a85ee8827104c30b42df85be0e946cdc7370bdd1bce3828eae89c31bdc37985ee85330aa43dd82990722420411941d583aa13826c9d13d1b25366615487bb0cf219d46cac49f27851916322844a9b2713244e44d918a161c6a6c2c2f51f4136063888713089535fe3c5907a9af70e441194d6f9ade1c3438490309ae335c47288d7b1c9535c66b89013085a40826b8cd711af710ac21c8e469ae310cc8074d6f9fba1c147ed4d6b814a03526b2c0a527e1356e3ce87629ab309ec925908304653556925865a9aa708a411182089a9f07ec0f88232828f212c42b81470ff9352e33f93988913122426c4d4185fa4c8a69dc187046534e67ee83091df934be0958bd09a4f1b2c1954c6398c64092448d0811121347e0d1819b10b9345e0d1819b0465344619c935e9a07217406c4d01a49608ca67ec117021e08ca67cc04f276d32d61f38cb499e317dc2fd8ed699db460c9c64ce381be1d8266bd08121c90e7e1cf8cd699bf10542b04cdba522315266cc12f030d334e3a6874b20b90e7e1cf8cd316e10e7e1cf84b9171d335e9ef899299a712f45bb46ab8bfa00cc3554ccf95ca2b6c2938ae0998f44049f34cc39e0632f62888ffc9977233c427444d8a2e150c42b8879089a00342744cb58f4e26aa659d0850a3d32b634c931896032c0429d4ca98c6e1a825e9cbd316b53286028851e993f02c405687d088d344942344c9d8a4e14ac4fa4387a71a0e1c3e64c93a8b6268a648d1d126c232a2631c3091e2130162488b7097a31e2c1724ab3896e2aca581cc63160612dc6494b0398c62f442668bce936b25e425e8b0292a325444da8c57097227724dac4cf288925464da8c05097a2542153c39b054d322e39681ce9913026c1174bd392e614cc2968bd299034bdc01284ff0196105422c80b49247248c17e82ed1de931b622c855e98c72f045dc84bb177d31569f68b7b16e614a45bb4a9f8af215ac54f41c983924432374c7190dd20b92590d4250972133c59046b58ba61ad43134c118f6e0dea526c03b032e067442e8a4d01ae07a43bf4be58162119a5e3c5c30b8208849834bbd96ae14cc5a64bbba5ee046a562c17904652ad612480f304652aae43994d486db0db48cc42d385a60ee45e3488989e2222252bc4f10b124bea1c5c38b21bd293648f885d0076055c06b4a3b82f606a251cc0fb057928ce157821a80b7016c02b8232945708a489f90750ce612a2514c05100fe2896027874293cb0464119453d896214f24b5c79706ba187c94590c50e1d259e057823292cb1bbc9df495b848a07041dd820492ab2de45b7865116f9119623284630c8a15824a9c2332496238a498c7870c2234f4210402b805624c2496c02b24cd24ae015895486df00ac1b748ff8056256a479c02b125923ae01594fa91c700ac9014891805632d2406c02b1019220e01588f28afb00ac2be48818056333a42ec02b284d1a8e01586a284fb00ac13e4815805647923f4c02b2a0d1f4601590d68f8f00ac67c478d805634423c5c02b24691e2601592c88f0b00ac934477f805644ca15dc02b05751d0e01590d28e7b00ac47f45bd8056466a2dac02b216516ce01590c08b5f00ac85f41278056049a275c02b2161112e015878c846700ac119441f848234fc0d443c7806e33621c4c03514490ab601581e9240508c65628aaa8457174422541478bae174c2258009080d030e34290e88177099c156402fa57e30a44df84bd187d00ae015802f0b7a0f1c3c5877f0b5e1e242da80c30d221c5438283e7257100ae0a3802f017608c42de84850056107c1e3878b0efe16cc2da8d951bd636ac28b849101861a443428c4c828f02ec1188501005e02ec11885bd090a122c1158dcf1b360b3c663402f8b7a0f1c6e18dbf0bf200bc1c48dae805f0f1c6e18699017608c42458cc30056107c6c085170a1a33b4090802f028e13aa2dec02b083e) (ReplayFast.packedGroup 6 0x1afa2a9c9970a6e25720b0ce4527764a4c1b28553058647bc20283e71ea6317c0b0899309662e3a881c4bd17251bce3798eb29ea73fe41478e3e9c870f9c58b4e41860a3f622a9c553143227c47228a1b0c3e285c1b291ef2526524c8ff84f1142a0f9c62f85690a02400a2a9ce45181639141b291ef2526440ca4991ff09e2390c11e85370aa639045ad4553a3fe13c45d1826507ce2e2418588a522760afc3da860f0aa63d4a720cba3047a137c4cb92b100d247545d88cef151604fc2b68dff0a0639028eac56b25de1bc44528215111e4752721cba90c3e390c0c785071e0d13ae08784eaa4670ef499a4fa1a01a0c2417b8f09244a3e82722ce451b7247126c7c91f1b1d48c605382b385665082910c2f71ff9487e1f38adca437281c03489889c8b47bca4987df24b938b6475826705923cfa697ce4505ee0c247168d2f1bfd20ce41988ad22be159ca7249d58ae6275290ccae513e2485629a8adaa4070b0c4ce51efa3de328a8ffd0d120fe147428f8613263d47be6dc8fbaa3cb1ed413a8dcb04ee060ca7e436586ca35a450d8363140d478e8f1836106aa28228f1c9f106ae2b5a527c7ad149d477658c82e6a3af1ea452751d3849e1ea41ef49a38996131c4d151cb990e128a8dec5b5057946e617a8fc49d230a0c7484c5ba036322475e4c579f4a0bd47884947928e3dc2524c30528992736265944e83ab29240ea45198a323d7a0fbcc5b03ee277425f8c5683ef12ec26989cc83db00dc0fb81ed1259469682982831ed9468e1418f7ca3371e7455b844aa3333dcc141905aa32f17f4832476d8bc646743b64c239852308c2988a3ca3273b8c1418f28a31f0a0c814518d86760e341195185898e2bca8c1c5fd0aa1152e9e684a6896b06d42a542df974e12d45c841f9838a0b7a0f7c1f903de08ca641cc831b95192e3c3864aa2f7176c8e5516385ce19f44404c5b93c231f425e8c5aa2c348e41ad8b64a2b312bc5c8515396320092209c41301bd44f6336861695fb095419f895295f32be457e8b0c97972f2c24f4f459e8a44f49c28a1aa27b14b429c8a1297b72b6c5bd861f16f12f5678382f51f3d289e5ed8a270a562f52617c5f72462097a613d439163304cc097823295eb2d6c57a8aed0c3e2f0257ac62315e9297e32084668c8b290c617853118850d96574836513e119063208644937b190433b8d94937726f44dd4a2fa8d628bc52584b514bd2c4631c8cec937b44f44de84bd184d117622e84c9098e26024bdcb11163212fc4bd4ab3a0de2aca4d0d3392a12268425d89a2a293125c89fc5f7279144e68c087e0a2671fa46d35131982e3eea5e5c6470c863602520c9611486134c520499f9796267c2698bc89e8b2dcc506853116f53096612821a94a707542658a529d1b3a340268f44a177407c76381db1e4d1bde37b9208987b43dc9f44c25a56a42ea4ddc9bb184a12fc61e4c1787ce305a897c7810ef21c526c4cb871b122e12531ca6327112e069e6886d27111ac63c387830d62321a591cb89141e14c45c04a6390da298a563c3e718bd2ace9bc8bf287fb0ff45508ab3158d0cce9938b23264e18bc1995129990e12a2859cb1912f6134c58b4e59a2ce16f24fbcb1b13ee14c458949b992c226fc29889b89817302c5d64b53970e2b7430f8b8895832b0418182f31ded2b067d482f51e2d28a65ab8b530a56281a4b5c5b715811ad62fa86b48f67006451446e78dce25aa061c5f30185154618185508e7715b439d404787c2011a109c42f042515f6051857c857305a43d9427d857209f264ac5fb0b4930ee2bb8c3a903f05a440f4c6d8d5a42ca444c73511112f0e3548c948397072c636436d82f20db23c9c6ad1cb105fe0bf8bc28c931e4c32442138bea084a2bec0190af9447e3cb91e2a23b0a44a8951178df24c723b5c2890ed535460b48d50a21b5014971510b9ace2c5a881cf5915d114663048518949312cc26492bf149214c462550ff86060c1478550f7802644727d7cfaf15d143d65c490f3970a43ae2948b80a1cb4f9494948ff815623fa870c0ab015e1f426e6cdcd261d33de0098cf689c3138412a8348a1af501490a50d5a78a48f4878414f829e06a216cc2d90739434e5798b37075e29ba862c6d3236d43068428520991311dc6444d458f2a35142df502da05a2ea249dc93b08952ad62f8824900b62ad413c50bf8ce2183a859c38f05c5118e0588462a163016c13c446988d217ba857c7491cd542ae06480cf004941aea088b569fbb351c7dd4fcd84ce2d22653cca716ad2d165b0826716893eee7dd8fcd1fba285a0b0d02d0a6e058281ec1e903b11cc62078730a05b2e4c2578b889fbb3f342978b9682c3283c2578a1082a7054c0b080249fb710ac72d4fcd9f76149c29a8a129f9753343b148b391661a427b2cf65051a0a2c7284f659fb60a3c71e4f3d9e7a0a3413f8f649acb00f42458d649f7b10d421490129bbb10dc6ee4fbb941a2ddc2958b729f7344d462a4fb785063d5a7d8c7a5186e1a427d7c52915c13e9e6e5843e8b6300c42d84f5d93e23d6629b8ae49ea72d1c8ec8b929947328ca3392d09e834cf41314b8d971a3d027a4c5bd04ed1c5e5ab871716a53d0690891b69b1703bc07892a88aab15546e590909a370f8c68d4425887e10940d34c17941e2e042958b84872719b41c94a9f9b16)) (q (ReplayFast.packedGroup 6 0x2040124c719c820bfc6554571959215c46384f1b99ea512a670c57719c139067208caa99eb1c24386905a994315dc2b48ac298af0bf417d82ff1e350bbe5ad82ef25b511c679284711d1530a658c82e0979350ac62b4a9399420f1a4b1c4bf185123e64b188f8886f10d421b8e5095232a4c5484bc5979214a45e24a938ad215dc5494423a15a129433b842298b333d47994c4d80a6361a538d0210e0a4092233c01f027213e42334a6fa0ae1c148294a6d94de29c42948a6c938f129c6e589c693bf226464390ac93a34b8410349c3938614c44e5c9cb099612cc62c49cb93be12c44e549c39386132c2598c4c9387274425889c2a16742cc2808bc6a167147428f877b26d13d8601980311d01360e5f48d829eb709340d34ef5928212a272bcf5b0a2e3d8270fc1f503d61dfa57fc1a108da00dc0d0808c95f700549b64541963a2c545898afb15fe150457749ff826a00924f0c9ff098e13244f04db5913212a21f9c69f07e5291672b85330a6a29126c9c025113236d2306c60d26950f5644c83d50949362e48f93a707a931ce0f9910a98af31042b88c7297ef0b8435683a297d3077c0f08e809567315c18182f31de924ee91c8c7e8827104c49d43cd879a2acc2638bf696170ce49c749c7894a128c07e9494937726ec6c989c6954f08a4111820487330cec19e83991a4608ca54bcb0b1b152a3e5478be9152e2a9a5f4c3af07522fa26fccb3b075e29c26c5c30518fb39d41408f7a978330841d78aa496170c14584c28f0506387a37dd1ff0df527361418df89393408472581b7201d25e64bc8b0b09a62c224c0c4cf099a26024e3c9cd138e12c44e4445d88ba42ca4ffc9dd099631f24feca0313fa15ac4ff489981f222625dad3170b9d2ecea3282490236362c0d34a1f8e0a173a4cecb1911051d963bd87648ff72ecc50f8bc1133a2ed4576823b0ff54a16942948a98c7318c2904a65a4d22992946c5fd2686098a0b7c60902dd4a2e35692ba873308cc1cc91dca513076c76844138f06104a72cce5904f14a1617983051c760a3c7ea5283851e392a93fc77b18c549f630f868897bb24fc5ee4fcba0f60b940ba81a69b3f3f2c6cf527b84ee36bc3c985bca4eb02fc0835273a0260a0c7ad526d908a0eda934c30528793f2e18282f31fa5318e3c087871275268e143907f0955267e4d1899e9493292463149a5a7862f4455c49a393462692645c1f31a051cbe13b85bd0e5e09dc13a8daf0b7a006400d8c8a834b07ac0d24ef18772163a180c79f1f950bc6384870d1db10bbe177830105e23bc2177cf1b05de3eb24b3c0df0ec502ae05589669a0b1304262899287873414401435986b20f0c5ad835d1691034e06980cd2101499e42e9278a42f04ac4404df19be2485a931c01b02022c623f9d0e30fe6042a92eca8712da12f454044198306106292cc639213d106607e841886970d2c511524f95b62b942678974964319bc34f49b5964226d2739c22d1ce54926082897496ff2e145bf84bd131948ee3c08616a21705540f4802b00490b46168910aa47315cc6385161a2c22b7291ad3a72811488636486d30bdd47be42e80d6815b02b4080509f8bf6427c1314d6788a642b2168cd6705a225fa8f2c47f1d51473699e825ea2df3fbc3828ff2a16318845d64e3f95ce2bac3288adc9a5f11dc7f54a439c7e063c7814a3d8a164bc24b0ca4311f3258425f8a3c8f8f16f48584161a29e05822a9cb1905c90c7e9108f9a82c3058490e855302c206ac47c871b27de41e45a1917722de163c3d4831f0e3a1bac3e383a523991f1e2c786cd063e0f2412b849f053a4aa22a9c553058a23e438d86cd02c223e461b8d2f22de44848bb87a904961f1c15e81ab0b1e057c0ae82990791473636683c8a207092c3d683de9f731eb487e455382c2092c0d681770f5a44dc2a988b3087e333a4dac9b516113ebe0bd8d4729fa09ea7d0c6390d410d665748ad706b22b52708c3d90542112a697c223239923e62a98161226e3ebc57245538aa605848b7824b22421ea48bb87c7292522163cd86e290834ad44d545538aa605841258fb88aa7058412581ad02ee154c3d48c3722ee44cca49467985360af22a9c161049606b489b9121035645bc0af815b0e2e0f0ca49931f1b5e23e41f385110a1a179433c82bf20e2036c1ec8fa11a5e384487a847f051e3aba1e1c36306aa2d92142c3f7087d05860b08a3f050a302c9dd929319460584a4991e523fe0afc27a84f10aa647bc88188411a8e141428383c3065521061fb840d110a187c1b38a17108228428f7d2932776524c8f282bf0aa60a146058ca307ce317c2658f52910b286c5c9806904762212142c161147e328c1f38c5f0586154c9dd929302c21eb416094e723ca036c14280bf151647244f151d595b62b942668ae6a2cf285c9728a18a2c32e241b38a0ea2074ac41b38a171432134c4ae4e459752440c4cb45538aa6264a6f8d16114360d745044b278d0a0dea516d2b506650a46127811a85130f9c28d42878cf603fc15e428585120a1c14882851d290f0e1e18df093f70cac19383b9268127d65168bf283ab07549be452f93ea27ec29a852f164d37c61dc83c11be120ae157882a9be30f641eb8df10032073c02d4df184f6459c6d346c5a56a0b12144ceaf1be20a2474746bf96320ba22e7c6c50b9e) (q (ReplayFast.packedGroup 6 0x157238bce371ce91b6681f82f71f651b56217843b1c620bdc72d46bb920a4a6a29ed05b20a245b479441cb87a205dc12481cb22e6483456281a702ea14f40b4803d1266029c1bb864f15724c0c92f837d0e2d193e5fb8fca8b232ba49f58ada8a7b072c42c445384c251e48cb441f8e0a1aea197d4b50a7a45645d341cb86ee0f4404481cb0a02066c0bb824906e20df420f933f0bbe114c91587a3065e1d8c55c878122ea2f4a229c16902222aa48a785a2883f0df41e881690112072c280819b0b220fbc1ee845318a9072e1bb81770a260224041819b04920b0c081837d07a205a41b892f10396083c55c8af516b62f4c27a92f725ea21fc04b80a5083e1da42c3ca9f0a6624f220fd0291e5e418c8c18ed08397092427c890125e905de2ff85110a1605dc0d58ceb0396034420f41cb8bfe14440bb81ab19d6142c28286d90396161c36583210bfe06ac6758083049206a40b49081019605e40ba82e907be1de4969848c8b0f3584485431b8636193a0e5c6d90bfe14440bb81ab011233ac9fd8249035205e40bd80831686142c28281890b0e0c5436a82bf04ea072c3bb8865051a196e13f8f748b0f1b642ff851102ee06ac0448ceb27f609240d4817902f605d41138b430a1614140c494391216430c3ae875b1b4e196c5e983590b0d242e12481a902ea05e4a1c81ab27f605ec1138089010606248bd8ab50396196e3bb886517a60a347e741cb82f6250c37381cb2101161e1618bd51b0a248c34285870cb521967ce90031e0a52ec84d46d98bfe14440bb81ab19d609240d4817902ea142c36886cd0d8e50e48e99177044e1ea408a871d07921bac1d291ad091905de1be81768bdb4b64564417786ee05da229d1750f42114c63141778bda17fc36c937502ee28f462a46e7953e24ec96a852d18d227a462e464f8eee196c30f864e8bdb142c28285ed02ee1b34124922b18a9196e60c8c650a5a31ea327c6211835114e37a916b00aa114c49845eda2ea0f4491f432f849204442a9431b865e14cc294831a8b0f2a8c2998c7515990cbe197890b0ada2aea197cc150a4e318218dca9d0ada301a0bbc50b0a2209240449173034e05d40bb831b2a0a0cbc8fb886521550cbe28585870a2202248b9832f224a0ddc2ff864e865f0ddc2c383e70a1654140fc831b0a220224906824922e62b140d3817517860b0c1be917b156a37bc5799239065d161e18d851104921b3436a922b011248341249173158a069c0ba8bc326061acc161858716ae2e9c5d48ae516c22e5c5b482c90dcd0cbe79882f51fa10c6e28882490112069c0bb817522e6142c2ff892f065e196c8fb831b215617b4327c37d0db10cbe497864f0a220f9c285837d0b6e0224124917326062afc1bb85b701121acc161917b16b62ad46f78a6d1bf22cec59c832f163524be288808922e6142c959864f0daa1b345ad850b0a2202248b98505218609249068ac526060f9c1618af1175a2e2454584c7125e22a44178ae916ca2e6c6a182bf168d2bc62db8ca1155d193e1bb85ff0a22142c04483e707da193c29486fd0b6e45cc12493030d660b0c36c917b0bda449449990f303f22ad46f78b29165a2bc45368b13075e0cba327c51107ce142c282864ea1e703248fb464f8112092498186b30586193c2948b988c9f02248b990c3011209249818529253a14a4044917325661e64124930306a643cc61592ab0c9d4ace1e2865a985714a4541464f925e193c61552ab915222ac47a88dd29c61c3a94ec61f15c143ce2db84c721e51cfe340873ea4732ccc58b8651166d04e6116813911312b2e9428aca83db07b447b506ba47229a25a5d06b16950a661588298978b2f145ad4b45968a2b9291dcae315ca15ac5754e338ec648ec4b34e0b950e2eac1d68b688c5b351c3164d5981b607ec6814149823a0522645cecd06123a025aac91f004a356406a4a9196962a445ab4b4b96a22d3c59e8b551c662d2a623c0db0076322a5eec4650abd2f660f58166979b0394076898e95a3028c0804acb95b22bac56b800f15d124fe49f8bdc957f4a745688c46955b12cc2648bce94e70204499493f979a24fc2b48bd88463382c9558a7283f307e41188aad159615bc55f4c7f833e00ec0cc815923dd2b4694e8ad10aee31fa958cf1b18e22d6a955c577166d438687092a8a31f38041478f169ea7463c7b1428b9ea60a2c1468e66a31353d438e50ef881e44a2837d1130bee4e0281ac5f7288218aa6c5d0351cca06dc8294d59a49604e261cc749187130ee93f946297934acc69c43cda0de0f324dbd3571b1507e661d8bc88047008c0fc40c388fa030a33cc3bb231103de07b867884fb08a413e495184b243ba249c2551ab10be62d6849284db0be4136435184860d423f7c951136d1b7e2d586de846f08dc3f749498856252266dccdb19450ab610f82ac987317e461c44a189a212826edcddb25992b265d58b9f0ae62a1a561d2ab1b2524ee49d8ac915a215ac56152ab882236d2633cc67092b4ef424a8992a53f37d41478ec8a4730ebc575518b87522b62694c0131a5142ee0b18155004931e64f59408927724ec2bc856d18f1360e6c190ba9c8302fc56e454b8a960a1a6c4cd891c8213242638994a21706440c98e06a1ff494c56a413385ca0b8c099918a9c83264c2658ba69a73315c87f8d389957) (ReplayFast.packedGroup 6 0x4dd427892fb14f60b8c1648e8c86b701f44b68a690c3e02e4546826d0ace15a454285290e5a2a0c27892710fee4bec2b0855d23fe29e43c38229230e429c15e8a7484db29a46be8a7706c61e64232807d12da08fc2df88a5227622a441787a304da35841b88a790a6629f41ad8a89058229d46a194f715061014540435b915623743cc861f223e4aac2948a810d662a0c68c927684db35f453b83630f32119403e896d047e16fc45588dd114a20e43d183a7077a09b453d8a890c3e447c955852915021acc5418533193629f454294af252e29e2136c79904d90cde3cc857512da09b611f84650b7e22ac3ec83d1058229d4072810b032b018c0b040bd874e1d5c3aa80bc817303cc05c40bd94f61ae41dc8a76817325b42ba879508ca08fc2df88ab11ba1944454882f0fd624742e586890eea1dcc3308d450d6617d4534927d1516163c6d989e314f2422c034835b02d602f405c8195066e0cd413688e726c503ce328857508ca03cc4b6823f074e46ec3b9868a81e701f44f1823d05862a2415f80f288cb131c2648291951204b6161896c81e724e453a40dd81ba0f9c914815500fa00fc6f18167049e238c079812d0aaa48a47dd40dd807e093c03e80dd11c64bc40aa40dd822200fc07880ef12a205a497b812d20e603cc1488ea101ea08a4321824f25e2037414f839d15221444532429182d200fc148822901de03d42324291807e05a43218291049e01f408894b9259e0244471878500aa28aa321c03f0c861d62232d2f7025a11923acc07d007e35440b382bf1bc634a4094829f073a093c47180f5038e4bc41618511065e29945484643849e01f46a8816711c634a4094812d01ea11920aac3d102aa143403e8d511f7505560b28155022a0f4412787590c863cea3acc155057e093c3bf805100aa070403d8aa682ab00fc1e8816902aa093c3ac803f07a205a40aa92f7049e421481e8232954f01f488b837e910b0f442ab455582fe15541bf4557954e2b6c0b48aa90a1a00fc127807d0aae238c6a880c9022a31cc21f4557807e05a497b812d01de03c44a880f501e608a455a85b71552143409d82c307ce2f740879073053e0e742ab8884956b14349788ae4955314349788379101b01f49dd464380fa140c868837f0a1f1ea4376850f0e290e6e406839b015e190c8a84aa7884e143428892f100fa520c29787a929dd2a8e03e91e725252a5629a8a1c94db01f47dd4a3d80fa329a51bcb3d1f9a2b52442cae715c629a49b2888515c928d65c98ba909762eb24f4d1ff244e14724a1c3d119dd24f603e82eb1a7241c46f1859d260124ee5da86aa8e531ca491b493381260582475c44b067a23aa498c02d26cd24be5bc898b09a62dda485c0150036023a482c3770125040602781009203105c2914139845204e2432c417187521661a0827690ab41fc6d7822700f5207e3a385cf269a42f2275c07d09d51ef63cc87bc8d7705a485d46478c8e0a8a260c4c10d762dba3dec79b17591c5e38b8a7c8e6b01f41618a37098e28d238bc4cd15111bde7b8947f1cd11b6624587688dab029c93246bb96f2131c5bb463d84861aea260c4c10c791aee0ec82048b233b242c890588cfb19f421c8fda8cfb40fc2168e748cb739ac82d84332075130626084c3174d18f65c284cd170d017602e81868be30ce42a9457195e215c21a4c07d0586459a0bad4031c65055e0ab81a8829f05d40a742a786921bdc8df40af815e348c32382a68b233224822455b952a3f5c17a8f368aaf2b548c58a6889ff40e473481bb20b104ce354813286372c6418d44e182360f445534463a506408220fc2f3060a38ea20ec3d102c1106679480990aa10c6e2a9867d17a102ee5af8b3f01762dc206ec2c301b90b6e2c88bdb27d642c2143ca7d150e14cc54542498aae118a0bbc445057a0a1c20e40dd835e0f32044c1350162156c42a407d80fa056c06e8089022a06aa044c0dd00fa48740ad8177126a165412480890635020e84092a9035101f620f8115083e04448a780dd0492107c03e808301120b6c99f85e10bba05dc18d85070fa22f9420c917512621e8222cd1b50f7a138216dc41f011203740bb824909ee0b6c286831b835205ec20c42db883e0b6c0cb808907de01f41248111063608ca20cc71b18a90c6e6e980b1123e4aa216dc4f70586107c044808300fa03740bb82490352144c0ba817b02f20c6c6bc832726820b6c6628c80863705ec38d8777002e420418d845909190c6e0bc820f02f605d438d818909fe17942f88bd30e36106418d8d068b0f196ca5d44318c7a45ac37a9174883f03740b0441998b20bfc43240dd8832045420c808301ba01f4124815b07a20ae220cc0dd02b609240d383d1103d0ff62fa841e83971b5438b84310db103760e581a107a205a40ae83fd07ce2ecc0cc824901b90ff60bb81cb0a1a0f440d0816917661da40ae922902be0664124841907fa03741b8837d057e0f747e586bb24f64dd43738def0eed10660e581a107a205a45d981770a1a1da40ae922902be141c0cc82490586217406e92a907de0df41ee8b5b17a647fc20c8c63160622242c38a6e87fb072c0d083d102d22ecc0bb850d0ed205749148507033209241618a651b3e16e442e80dd25520fbc1be83dd18aa47fc20c8c63250a0ff44448e0e854b4bec8c382a50e6a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f240c980d52356036c0548f7f08d63efc9a48e6f11e2206c8b84193851e07f408184eb1f920c6421c8fa3032601e22fac7d321f5169615482af0b49171604d80990b8a3efa047c08f00fa02422e2ca331efd16966b18f7e8b0f347c87b457181863f222acd0c90009155603e82eb1572238c8f381548a9f04444f24539890e431a063c09910261f3c467932f018e0eb42d245038c7218dc7c544c5806a477c67b88a31029130e0cf819924cd12de9868dcb14cd12ae121808500fe0ae2250c043050224c2232c5fb2399116e48f801500364eac48c4405880a4eac173440593a208320bbc177095506fe10581bf0d750e66018935320d90e5629b8a06872338e471787491c750d6e4c48b4d00da2b521aac3710496154a19bc03703510b26a5d828d0b0d0a4603e803f11c50a1e2b88aae84cf15ec2bb8baa825b0e642a940f38bbe176c54d40bd841e4bec94d40b9822a24aa035c55500d602e44f180bd1516099c53b858f06fa01f44b68a6901e630d43668c85077a1e043768a79050e29ec5418355151220cca0f40f3825a02e44f1807d12da08fc03580bd1516099c2c787a905222a343ca83c901e62a241608a7501ca042c3ec88ab0b7e159c96c92fb223247c427c86ef04362f4439c40f38172278c05e8a8b0b1e01ac13383c906fa05843d4807d0cfe0b140798663150203fc16487d1071a0e441ca91c123790b2605c89e3017a2a2c1be806b04ce04b453b87a9049606a46658dc11245099e3d4837d04963bc4368815f029e244c44187f081e7099c54680b913c602f4545858f01e629fc03e867f058a1e541be8161025a25b411f8291112a1a3496c88e10fb6438c5408451108612aa133c0b913c602f4545807d0cfe0b141be816114d21ea4125806b1236188438d87df22ee29f436785b5010e02048c480f7010502f605c89e314d2099c53e8533150e1714978945724b60b245468567150a29fc3c88723066e2a24328941d11b623943a780bd0d72349453b4337817217244f1426780d61a9453480b913c6092c148807d12da2a241338a7f23e62a1c11f812d1a2614a45408a83295e44ac53c881914e9099e05c89e304ce0cda148c0b913c60a4419bcdab150d0a4605c89e300c60cdc0d5829106b62a0a19bc291150602e44f18195066e2a1c1adc52906b50cde286833686b70df45454337817254144f1412d8b6e04b2148c0b913c60a4453e835b1512172454383370cc22a2a1adc33715160a4453e80b913c6018c03e896d06b61dec202930308b62a0425f846507ee303443188d9223e29a2232c4050172278c03193030a0e1e8222dc0b913c605740a8806b123645a45618643150d101605c824b13c50d6e05c89e302f6018c22d80b913c6141c8ba4337852229f405c89e302f6018c03e896d00f60cdc37693af0ab20fdc54692a515022a142028a89181a218c4528a31150e543c2818f5a852302e44f1807d052225b219bc6ed00d6466a143c0b913c6092c5348a7914ee0d543cf806b06fa163c16083bd14ea1cbc7168a7a817329a42328a89229e2a1c19b8a8d0f2a08f4035835b15160a1c250896d0172134c0348a7f096e2a0407f90ad20fa110454292d90e46153c10a86f0896f453c54384651512134c19b823d01ce198c87186f10a561f5c96c8a8310c613c4376849b07ee1472250c2bf050f29d42328a89066e2a348a78a87047a19942e58a7f050e453c29a8a8688cb0d6c545840580d62fc21add14f23910cde8a78a8700d614dc2958a8b15061e7455b86ed089504b6543833702590b261648a890586252c4b684c514fd0b2626884c312da4fec53f406b86b629f41648a8b096e0b24545835b14fa14cc543806b0b922a22148c06d14d101ae14882c915160d6c53e865f0f0e51bc47088690a7225b403589e30bea14b42328c0c80d714e44b6829105922a2c32f835b14fa51bc47087db00d608ec25090e301ca101229cc2c915160d6c53e807d096f14e44f1429186b629f43be812d05222a1c540866f15121344261896d23ea29fa148c4b9096e0a42164c2c90aab453c54342c9986e16dc164837d13c5119654183f725210d6e48d855515120d6c1c98a8a86b71974232807d0aaa2a242e4925d150e2a041ad896c8aab19743be855522d22a1a2aac67f0aaa19742328a8100fa25b425f835a8aab2a2c32e877d22d21552232c78724ee119232ec9e3229e0b222aac2c913c601f46cc82c485932a1c8e4865d15122a2c11e82c90aa919768e48a8b12360e4a232ca830cde19ec8a78a870a522a2c38f896d00fa11944f145f593c6197454389e315021e1c2998a7d24ee30aa1adc23f0bea438c330835b13c519861f3864384ce29fa2fac0e70cbe1e1c3eb8863093614dc1fb852913c64a4454145558a6a29f2232c23d05862a24164c2c90cbe1e1c2e594cb1519101653a867b15010d6e0348a68825b29f438b84cf02590cde543846505930f9c53f428787ce29f2136c7ad1165099e53487990dfa11942db807d049625b411f835b15121eb41338a8d0aea0cdc2df83df1152229445582c106e20ddc417913b0fb229d41438a7914ee350ca7b80e515062a04085840d00c610fa133c35b15121eb41258d7d04da159c2b48a8505920b0413342c984da15a454292711855099e53a8a6914f21cbc1338c2b14f229dc235807d01b6) (ReplayFast.packedGroup 6 0x1fc333817d00fa0afc92f8dcb1a8e4a4a11ac27b0bca1afa0bec07f0f5210ca0a2c35302fa1ea403f807d147e02140a288510fbe478c514417d80fa0d4c0be949d06c905f611a807d143601f411a8a1d00fa0d9c00b8235022a0afc1a98119022201fc04282c30ae245941b28df1140a286450b82d302fa0f3c3328a0b0af61c9450986df0692131c16a91608ae301f42b883b906c915c61d3807d06ce005c11a8115057e0d4c08c811100fe021416185a5078237c40358a0b140a28640be83cb0e4a199430f894f0ae2458416a857b14261b7c92f83488af70afc1a987b48ae31c94328857b0ae21bfc3244367846a01f44f84235846a497c1b38f588b4b01f41b2423580fa0d941a9949d176201f46f885bb0b4a08d492f8ba8846b0d4c11a82c70a5643645cd45bb80fa0d9403e85ba85ab29642e2417d803e0b540be8a55221a1dec72c45c5804a364c22a8e730fc116ee6f882d316d916965748115023201fc04280171ad201ac9258d2c8ae31c943cb89b111b223f434387070ea115668f98a008aaf00240208295055209e2275c7810ef616f442c44998ef60cf45e84459a2060b12219d177186e44ca1b4c22d188e340c01a920c80cb49fc28e400b80160194a6d4289858a453c51642699ce6192c1a7410183b601aa060c35302c101d67e48fd501823d1c1418609020238ec21c85f700ea19fc31488c9101236ea03acfd5020238ec7e480c11e8e10e42fb82690ed60aa403a82c482033f547e484351fae0a240188ea300663bec000802700ea247c0608f471faa182414185f71f921a1431488bf1096423485282a906d20e547da8475080e3efc24780a9090e085c0808a2b03e636721cac055087a02321b4c2891faa3f241b48fa300623a8c0198efb00ea293438d848709161c347df8fd32a0a19642dc8c1b087a3ed21b4c0311d4600cc77d8075064706841e387b301250a260608f471faa182414185f71f923f5c342913f0c5109a67e48fd50d0a3f5a03ac0751faa3f241348fb501823d1c14181151d4643747eb40759faa3f241348fb5085601d2134c07d1f923f54134843917da38ea134c07d17da01d603e810301823d1c7ea8609050617dc71d802d008601d4a3f87c50f960bac84688c9254618ac134832d0dfa0dfc7d14265891e32ba0ddc0a30fa1064e0298828818303047ea415987b608ca060c2891f46056471d828f0bee03041578f7f055209941918fd70c7236ec3ff90a10b4a0a5475180090376064c84c8efa86470c8c8388ad485130a240ac8e3b051e00b42fb80c1055e3dfc1548dbb0ffe201c40090a110961f243db88f106d23ed40a589db018e4f049cf823b09310da60ac8e3b051e03041578f7f055236ec3ff90a111e23efc0dd82891d4602a42fb82b50c2a27647eb8639052a0024498838502061d0c0c78efa8513056471d828f0bee030483687ff214216947eb41bb88723f220acc0c1055e3dfc15a82a91fae06ec14481591d450a260298255006a151408a8cb70336068c2c38b5513fe08ca0ddcfd701820abc7bf82b505523e8c0dd81591d460e54144832306d20c9a1cacfa301820ad483882fd1df60da62a2811523be1f42144cfa30e3619820ddc035006e3a8c77d82fd22ad05666b190a1119615c20a5c5f7051e36ec219814a829b17dc0a59344818f17dc1478433008a24c2060c0c104aa056471d9209176e176c2f183711b91030614481bb029a3a8c0188fd50bee056471d8bb71b660d947d180c107a23dfc7d68ab91fae217c02680c7100503060ac8e3b00a6482430994a505123bec0a68ea30b8a3f542fb8e11279e3eb455c90f703b6040c0604289851238ec0accfd51b963ed46dd89db1002040c0ac428983763f540299209006e023ca528bb71b96184c1b491b3058604640888fc910e62bf47d1925f051a0a221b4c1a1237d06ee22c8369072a06ec71d8197054e2eda1b4c45906d238ec1b58bb688b30ca41e88326872b0bac0a68ea30b8a3f540dd8e3b2366040c7eb804d0b6106ee1758fd5072a040c0dd439585d63f542dd880102b31edc0ac41bb8376190a0accfd5051e17dc6e5815886d30bac7ea85bb10021edc14785f71b960c642ab81599f6a0b142198d4a829b05342a28e3b1faa11640ac83690b7620043db88070f921ffc425828f005a17dc7e4939f0c850da61758ab906bf13ac63c415988b209540ac9071157207cc0f48daf00b60cfc42e90ba82b33f540a685451c760a3c22c85bb100a20dc0ac81f303d215647d1832306d24d7c5a48fb5036e0d7c5034369865a45941b4839516ad156656a836b1b5d05660a685451c763f54147845906522b520a6c4591faa062403e814d1df62ae40ac81d10ab238ec5db82c506e2440a2acc5590b75056622c814d157201f47d68fd501b611ac0ac8e3b0b76200c467803d091602547eb8fd31efe1d3464a415980fa48249538bb70c26161c8df414d80fa11647d68fd5007605346b5927901b646ac05480a308d63dfc7df806b02b21f4471d41598bee36ec3ff88032142233c9d28fd6829b053401d8fd504aa09040f4815900b634d401280a310ba2b140cc871b17923e8c330c70d16b5053603e814d13d519760fe84eb10a511661e8845902c1190e6e58fb488b348242a28bb707a2176c0bc8458832700ec0fe83a71b761ffc40390a110ae)) (q (ReplayFast.packedGroup 6 0x3b9c14181468c9316c42e24147828e3cb226ac0a9123e00d44db84dd2102353a201c607109a1edc43784030c4a14a426a41b7851e0114016893104be06dc3ff85311a99179e029808e8b8b00e404745bb8bee1a1423e90b70d41051e79a85f70b7611ac4218f1f07c2181c21585c51d16121c79b8f250c6e39c42488147117d171679a8f1f21ba3cda2ddcf370b76210c78f45bb8b623cd486e8d1d1d1516c621e8f2d00fe3cd42d88f0b0e360a34386828913063cb43d6914f166a12f487e8b248b633cb421e803900fe3cd42dd828905060f6c77385b1235116ee01c807f07a216ec77380530c86022a2ddc5bb1192202445f884b087a3c7c79684271e6a17dc141847514463c9424785e720da3a2a2ddcf35087a3cb401c807f0b760a341418f0b1dce014c04581a30c8616c616285b1256a1712321c2c106e22eda2e2d14f06ee26822ddcf35087a3c7c796842700fe17dc9cc85b58cfe0a222d8c2eb058a0ad415b83d107ba15be0968ab88ab300d46f245558d0a3cda27ec2ed00e9074e0e98dec89c7182483744dda88e4d6402780511a9d018603081c889b32e144c684cf16dd135e64984b9099e2f3a257cea903ba3c0a255c20d00d508ae42b884b008a12441158406891325aca6243678af227521a4c51128850bbe12081a903560bbc699432586fa0c920dec241123e08241069173014a06f401a8caa864b0904665807d123e06a40d58c370e3645dc0439081058a1ea438e85b50dd603dc24f42ef80fa247c01a80d3232109a65bf8269132612bc4c74269896613245c7421384262cdc2b78b16842715a467f417da0f21ba20bac2271af504a60948bd881671e8c04d40b1864a0bba04dc24f07bd021608a811902220554148407f81360afc03f80b306d609d403e809b01660de4058846b229e04545f683d102d20f7408c811100fe021416190e525260fac894880d065e245c70c94a902ea01ac0f091a482eb142c0b483eb09fa05d42d140b380fa026c5f683dd01660dcc6a38aa2816701f404d914f022a2fb41ee83d102320444042837f016605f49e1812d0aaa28a20bec07d0222026c1e8811517da02c4235837f229e05a416185ff0a22142c25586c722520cbc0a2cd8300d502ce3768a210a4902c603e809b229e02cc08a809b07a20f740888119016202140a2812d0aaa05f2096c78b025902c603e8bed0222051425480b10136453c08a83dd057e0f4408c82c30a221a8c255812d15822cf45ac8b5716a201ac33284bb107e2fa4810414580fa026c8a78bed028a0dcc6a38dda828b051403e81190162026c1e8811106fe4f0c6138511158205f61f38b4e828b01f404d914f01670de456340b1816201f404d914f07ba02cc1bc871517fa305a059c2c307ce2d4a058c07d17da453c28291310a4a2b1a04dc17d028a01f408a811917da026c7f38f571d6240242138da106ce17dc2d2906d0dfa1ffc42591110a2a15644fb409b80fa2fb4058817d028a045408c811100fe0214213826901363e6c7cf8f3f02de3e6204dc2690426040c04d810306920f84059809909123d5434285f30c0e16c40188497059a2c42244c09907c2012c018822f070e0b2c58843499fca3d2c34285f30c120a0c9c093e68167040c1a48f551e721a1412b84d91e9a02cc01281270f123b7c7a882f519210d26081816f1f0a095c1a482f717aa14448054349845e474404b87ff004a212c3c48cc91ffd05be14190dc81373d3c7fc8fe10be6012ca60864b00624d740b793e701365324460421388fa11fc7fc8fe11fee142c7fe82130a023fd2134c1031d523a941a484791d5a142c13443499d5e17cc3428e8f09123a9c26b90e91d2e095c0598025024e0d2226bc6091196234c466884b10ea1edc88884e309b9125e31c90f921d102c603e8bed028a045408c811100fe0214058864905aa02c40be8145022a0464088807f010a040c21384970b8a3aa224bc1110232192408a8103092e3fe47aa8fe520123fbc23a85bb1075125e03e811102321924a1b81150206190c7f38ffb1eae3fc423a84910b76213c42589f910e222fc26b8537092d190e08881190c92040c3218feb0136192ea608031104e4f9a321c1110232192408a81030b76190a324c2590166454a321c5f300624f9c86e91011fbd171612c8eaf1d4a3ac474786851632122401280b31d4d16ee12c8cc11632009404b80b31b4200c406287cd0faa212c46a85bb1eaa3f9423a8fee8b770a0c7308f4c8b4b00c42bdc283229115c669c8b5a87570b0c57340b182fa051408a82c3084e02c41b383ab1e9e53047548ff90bee41b423f88011fee1edc2858f1b092d0eae23e847919823abc75686850a161c6c3798b3886cf40247588ffb1eae3edc23d85f720da4014400850b0f6e4b7424b43658a023fda134c47d08f23abc7528eb31d5a084c2808eaa816301f4042807f0222046408a817d06ca0d9c17582591632009405882690aa64f9469d426982fa4c341f3807d226205c459140b184b2508c05892e10bbe09a21b3c2eb04b201f458c8d4906ce089c0e48953148e34e21b3c2eb00fa0e8c523893d1a722b745b381671e7a0eaca678b8a86cb051408a825902fa0464088807f010a040c58c8025012e0d941f3810315ba08bc6604365a01216c475843499982053473d42d59b863fec6978ea882fb) (q (ReplayFast.packedGroup 6 0x3c642158e0100de1a1478b406f80fa0b0c50c8b7900de2b9a215c07d05863c6478b868516f210ac5f68f0c8f9f124478647cd925e4dcc4ca47cb88563012150cee11e1a113c7754175855e0a841eb83d902ea1f1a1c3c02d050210ec8a442cb99da0b2c1c347c5985a273c2598c4a8f6b365c76f43c780a635d403f83c68c97226425241e18c963c6474481e11e611ec61ed892c8f1345540a14773855245e2394c47721e1192e32581df03b63b4a325cebf03ba40aa2c8c59103be077475e4591a51240a22a8c1db1da61d2476a45478bf2207a258c7490bf22ac2256c5f30c9510668098705202d0c6e8768297822a161a11ec07f011505561ed81af0135044685088250d360a5a076c8110529037602a843d011d02ee2428b80813702ec14283d1057e0b0c08180ed01360bac1bc836b05b60374810905900de17ec7338115176e1644764821b1f1e02643d885511f8a0c3c8c9409b81da0a141e883dd057e093c03e82c301360dcc8a78a3d02aa0444042831b1565055692988551f75026e07680bb050a0f440b483dd057e093c03e82c305b60dfc81090590bf605547c7809b24a6399c19c806f1f8a0bcc503409b87a240841ee81030222045404d84191d91055603e87890566191c22586f91e8903b605d82c305be0f740768b91095a47d45c340ed81760b0c16f83dd23ea4e8205dc4b1050a0afc03e82c3141a2de45b88b3f01da1dcc5bb8c8f047a1e6c3ba837906e62d3405d8b5f02aa38a40b58711103a208441788ad10d2397c6a185bf2426151c5b983f7258a2dd2258cb7105862de45b784b1050a0afc394905905060b6c1478f7106e62edc734472996e20b0c5bc8b6f09620afc3da82db0e511ed6161895516e22de45b784b106f2453c51e86cd02a91e5e19f8dae879b453c1e6478980fa004c00f92cf014e2eea3b9c3dd23e90a461bc93ba850b1e241ee8adf0522453c4428115057e040c57282850ee62b6a142c1030d162b942c282c315ce2b4c0768797050a241a3cbc427050a484c435882323b214dc8a44789910a0f441ee82bf0586040c5698adf15ce1a2c07686630522453c572879b047a1dcc56d807f0c7a01ac6c18567050a219a3b9c5350d150a461618ae715be4d9425891f515b9037603e80dd143505561e88a6514920f440b483dd057e093c03e82c3025600fc97b816701361dcc18d40dd80fa0b0c081868b143228445028a09223e236489d882d1221026e127829102aa037404d472988c211045bd8b7115b62cfc394911e8eeb01f4651459599461bb47dd41558b2a05523b9c0c903d21dae8418cfc85af179416b827a8eb3181c3aa8c2f117e000493547578072179a1fec70507fa174c31347558c0e10bc315475181be1d9a3a7c48b240d1d0e19c8bc28e4b1bec23e872508fe142c82947258df611fc23e905b0e4a3ca439ac50d20a51c9623e847f0dfe414c28090508e2f3b4423c8ec88df73b2423c8ed10df63b2423c8ed10e2e1c9437f8e868e4b3b2423c850d1da11c7e19782c304d114b6203852d08151c5e2858ed88df7140476746f5862a291a230c46108de1bd4285905b0bf614342808f290df64142383c0a7220d1bfe2fd86fb8246237a37ac46108de11cc82946f18f7243441724461a08a11e482584610a1a3c8a074c0e9219d1186019846f08f2412c285904d061217e413181230a024122091c80511ae201c01983090d32048c2304175845205d20bbc0ff02ed0d561bb8354855b08a415644998f0e12621cac03907291ba602b888c8ceb0ef441e42d98dea24020e2c1c505b103de33a80f68d9f0bac4d243d5806a0f5235dc03b18e51a8e30986fa8d1b05a44b3468b93e201f44ba468994a22fb44394687842a20d233ec15b147512f65df8bb9160612f490142a381560a8a333caf915d9196e0358e4112e9148633e865a816335bc05842dfa6fe0b7a048c07f0cce00e403e80910cce148403e8bed0a451486333807f0dda0b0c03e85208c23141c6594521a57228bc29b92d08307141465940918306024228fc5210a3e184421046778586323a333c07f14d9198612089188bc3042c3ee89248b631b3c38d4585805a00cc703441b8d0a182a20bc43b1cb909b625386770946105c20d8d3d04da0b12046d33f007213dc04645558b3a354a238c98112f1051e3d085012611044e2d885551c1a00e479a8f371e5a1a14089808f1e4a3cb40a3805519f225c478f41139e6a11c474585b11e6e15547068039090e14e42ee85e11bce449c0548685028e10d45fa84791e6616345fd8585136e30640898735210a4bfa2d8c5550b62383224ec9bb093a4502325c685092211bc7308403119911c62aa8e0d0b623cdc79680b70cc211c479280311e6a17dc342910121aa368c081864a8cc33cd479681471e6e1a1423e86611e6612145c346619e6a155470680390cc20a0c77380530b62023a330cf351e5a1a1423d85f727ce1a8440085d10f6e10d4314464b8aaa383479a8283189a3b9a324c4390b75155679a86490aaa3cb2324cf35028e0a3c57341478c92051c70682c30c963a2c9248f2c8c970b0c3258eef007a464479b846b0c92121c7928637028e383433f860a8c973cb43248f370c72051c70682c30cfe182c4ba846f08fa13247928e8b15ca446c10b46499e6a051c1478e0c828f0b0c79a864900a6) (ReplayFast.packedGroup 6 0x4c2a171ca531bb500563ae86a9062a0ef43ad82e311d60b9c097831721b61aa418a83bd05ce0b8c3ae875b11d6005497083d7125a0582171c75f0e0e17fc3548315077a0b9c00a872104b2321c666801f1a6e1cfc8c0875d0fb60b8c86f90d1003650ec097843f07a644e239fc48d07e91c8635485ff04b246dc6f4857e895f12bc7fb4707877a1aa418a870713d60b9a2dec5bd04f11c1e1e2859f0d5209143d183df0cea0c4492082e68dc3056c96641bd80fa056c1068cd5037a279c41491148dbb247c8db467785521eec8c046698332065c0b045ad8242050202cc0590e7d16ae02c90a88b530164923421d80b208722d3c0590f81168602c88b88b03016445b457f8eba1d6c225453b8f9a24bc26784d1174d13c6028929885770aec3e344efa00e0bdc7ce44e7817e01aa1dfc88924fd0e2e33b839e80b30e2c02c85a081d3092c981405980b203a41df8427087a139a1dfc0e909de142c48785ff0b5a14e41df87c30e42424c65743bf877e03a21c5c0e9077e03a42ff838b10f6213443e885b09de13c429c8427269e253a278c0e90a16243c2d68721195e1f0a1c5d32500b30e2c02c44ef901603a428580e90a22016448787c303ba11fc2d485a70afe03a4277889689cf139c4ac44ef90f24c941df44e79b520efe28286e087171444074430781ae06640cf885c81d303a41c5880b0f8619a401e848b09de1b84273887d10f2216c473850d00b20c1c68a8707040622c41df8d6d0e4113be28080e8888f04544db40e9921e1f0c334838b1016160402c84470e8e16a42d585db0bba0fac4a7830909de11cc07487210dc2449c27886dd0a7616849a5895889df1d1c277889f11da287a223c46b090e111a2d5d0c7129e16ac21e86dd0b4116ae4ac894f0e8e14ea2c0c38b101600f448787c30cd21d1c2d485a70a0e1b8465c84e708d611cc43e8721113602a49d68580888f111c390453b8e0a16ac2d3843b051e14ec4458887118a23a484b438b8cd21f0c42a890f10a61b8440888a1113a227c40488d111da47444578909107a0bac68a88b10716253242ac6690f86214c28086e090a7214c487850d0dfe0162429c47f19711b762d585a7085e1b72408c47f09dd1b763828b01269d048e2fe81228d13056c69940f9a29e1b7440880390d12210c1a980f9011643dc42992570589214e48f89bb1bd24fa413581d481f32044344884306a603e44dd8de904d6482c948802f06c60d7452783c1178a2ab44cd40f981f244b416246dd8d12210c049933f1b0e09048fe85dd009e1dfc83a8811094a4f52344c2c3018201fc8fe86890dba130440846dd80fa01fc36e4689818201fc03e86dd06a603048fe807d00fe4b3ca5c8115002e090c40880910b3a1a2447987870efa089c1a7871d1be1213e1f3871e907f2d745ac483d8e8e2af241dc46120b120dea669104906707041dd8208905b004400c8a7285733ca482c85fb028300cc0a08262848f090403e82470102021c68182b882af00d40f8881481f3090448f822d009e03e40ab48278ace4bc2324c0351b350cde0bd82410c920cdc89a482380aa36d20a9c24302a622ec8a983289043016c6d3481f8d72402a40ec41d23a5206e2fd91f904bd185e91f86170ea1114e8898452903304fc0374813902253023fbc7f71981204613f828d1edd203613f828d1ef11fde13f828d1d291fc615b94a48fd700dc6af807f23651fa617682fd1ded1f7617f81128fb7458c00f926288e325e4238897f09a22cca1bac07d058906962c787db06ea1bbc3f587dd034a4be41e447dd84961ea40bc91c106ea1e0c3ee8cca834b092c3d48a9906ea1fa42de82b7241206943e347eb84961ea40bc8a9923820dd41c68dad046616f437447dd9b7a485a3edc17904964c4a3eac58728a11f3e0558dd48c93090468045b3948a27d206ec03901b910ae92589a88573090415c43b5860600cc1da42a1825600ec18785b280df01bc78b4265890e3792037cf1104ca38046dd8265231e3c64700806f1e2a11e421c86850bf6200c40088cf0f6e43a47388603054101be132918f1c023c64788806f1cfa0ff6324922f27cd01be7888265231e3c6434283fd08563c3c037803d1bc910ae78c868504ca463c700863708de182a1fecf1908d612142458f0f195239f2132c06f1e3210ac7888265090a122c7878e7d1cc2232c42b88430f9e4eca132c26507ce10aa132c06f0faa10ac2358f190bf63c543ed8e7d090e3c3c31b8f110d0a099408987470ca623343db88d111ae0ff2132cf151e2210d42828f1308561f6c73e84871e1e3c64342846b0bf601bc25690f11e1a232c1ca843110ae09923edcf1100de3c644218c4d1e1a05bc77047d585063134770442b80de210c78884351e321a1401c85fb00de3c34303842b1ce2189414187051dc2044c029850b01163ebc78a95050a0a11e42dc8f130a2e30b2215c60707c23c6434285fb117e230c467842b1dd643a463b84791e2a142c2809485022510ae46188cf007210ac77e806f1e3205a43ea828311fe3b84157805324122edc0128e610bc6443c19c833f08ce3c3a3eac06f1e3243748c88e7c885710d40378f19051a1c3486e8e7d08564644775442b9e320a3473888c3119e181c34285fb21d240d423c8c570a163c52037cf1100de01fc78c82c31e2e463c3428ae680df)))) (q (q (ReplayFast.packedGroup 6 0x33e44144317a2ea430406583168dc3088c834457f8dc217fc1f7887d0afe1434280806f229e130481190250dfe40722bfc6e10bfe0fbc43e803902d21da44408887110654142e0922915f61df42bf4887a0563aec814847d086a51da441c88308f211ec75f48839112220c443902e911340c4443c4350b722fca441c7470b723102440c7692046408480f8eb7204a11fc3a38bf9188a188458e487d807221d616187b48dc300e41fa887508a212140b480dd011e2aac02880530efa467c64389bd281e170443e86e70dc2501a43ecf530eed21d601c8cf9011d02369fd808c90d733e469e90ad12824a6242ec09113551e16285885c8d3f30444664139a396129435386a90271192643586488ae30cac2b84649a042403c7ec864905fa00cc9cb4689890e28aa13ac48b23dd08d604081a304ea0ad468b81c90469199e6b792b725611926810828d1fb115c66b7871b0ae1146628c90208bcf32b4355414f80de0bf47cb40b184960f7c3be877b220645942c781690162179c0a78649105202c2324c07d22ca440c12583df0efa02c40b485e728f61a7c4d581ab226e163c0af8bd30a2231c22f3c0130c9102c62f380b1049645942c78c9d043e21fc9f645e784960f7c3bd91650b1e141c8ba8c54874301f40d5821f10290ba601f8039035502c634480b0829f01f400c947b00a6165c3bb94d51356204a058c66704960f7c3bd91650b1e165c3bb814f17a60584333824b07be1dec05882e9006e0e842f3887485d30a8c69c414f8496053c0af81ab0ebe3cf46958d27176e0abc3c282e88ccf092c2c7866722ca21ea3c2c24b07be1de41d1815f043d199e2c78d610f0a199a43dd31118a91e1612583df0ef645946b08b4d0b2e1e121d0c58f220604ec12583df0ef61e3c8b28d6100fa00dca698815252206c41d0866712e61e163c283af154214a454e478599d23072333cbc116b50e866b783a08b2f05ec1088522816302c40ad824b07be440c2c7807d016205a467b890b0f0a06c409d878f22ca35841d085111add0e8661089b318362a9460f857909a6165a058c24b07be1dec8df858f1ac201f40d5821f19ee0e8443d8a8f0cce3cf48ce917b016121ee0d581691a6600d466b487580fa41e4a1c890b035521c64a08c9c90df47947fd486b9fb21c34810486983223502433c07d149908f611e808e90bf442c521485d8a22360a420c07d10820dd242dc51100dd216664f92a88bcf44842f3920a8547092c3af8c9d184d072604080870391067e0cc819f0545215699f8160864f342c1938b5a90a709a45908d88909b14440b74849817205820f5c1eb03ea08ca126c24d260520de4af897690674e0c35546fb88fa1bea408ce1d08f237ba405c55d18a2085a3eec0c9210607ba39fd18d23b9084e1098b150e7e2cc23dac66f29a91e26170928b05c90e3e225838f110115be175856f1a71198662284d31881194e195832916320cec174464586060c1408945bb80660c0c9ad454f9a7e00e402a86612496153c1ca44fda7ce48bc2dd42ff85fe13f22f0c377035512ce25989c30c8a308c25f89b88967258447c8a4b096625a2132c03d04c9136e3a3901e88370c340b044038fa61f9c0ee847f0f110e6611f85e08717039408591db246d06562fd839882df3c0c0b78e7b1e12065423c8f050a160e2c08941959e0e3c242f9868502de39ec0ca85dd0bfe044c201848709160f9c7808f050c6e1d1c32988cd0f6e136c4248ee90836064c6ff44db9e0e3c242f986851dbe1ed43ee44039e0e06542ff816f1cf6044c784868509b62e1c7828837250106560b78e7b080606523eec7dd0c05100e1f3816102de39ec2438115032620a404987b519f213dc4da41958806431a0b7cf07032a37fc784803901ba3bfc0b78edf00a6023c1f384028fbb3c1c21a8f0287fb0a3c1fe440382c23c242138f031e0e10f403f8eff0fba39ec23e84028fbb15642568f0088073bfc7838f031e121a142f984ad170e3c046f48c2504d63ba45c480c30e0a233408984030a16123c93082688daf091441944db8d661c6c3828b890717136c3598d3906560e2a26dcf0308de136c780441b8c7e0a3c237841a87171acc783871b26510b7e16f838a8927185402f84928beb04142fd906d2212201c00485f4853b17a4113822d210a1afc14e83a28d97247c36586d7236d1f6e82a874920ad1dae0f880cf01921daa0dfc243248205a485581bf04191cc6892843f07d61cc23e6c57917151dbe07a876f00fe093c6b681ae8f8f0df46dc47c3833e058210fc21f1a611c9e6eb8e608cbb52f480541bb806e197408a872723be06ea3e0cf3f05063e7a1d0c77907b20e823afc24b02f231223aec70500660c24355936f100a174c46b818a842301f448f817b226a45d40d4805519ee084206fc7670da6037a3adc80f14bd1cfe2ba8b2e8e43024c262910280af015c5684707952a2eaa2ded17f09e2289494c457f872a36d21e1c5fb0d561d1c1e144d79e063ff47fd86ff1fe9110e4cc89871322110c4c7430780760c1c91a44bd8e8e11921ebcead020a3fda1b3c96f06ce275c2b689dc868f0bf43ee433d89ae12f218bd2c1288d0b9e05392a6802b0c5491982e70afe0d1c19e86a9062a4b8400a854f02c10b9e3ae86a9062a1d6c18b83bd0f0e0b9c00d812f0b7a0f441a7431784b2) (ReplayFast.packedGroup 6 0x58438e87df0dd646744098adc87ab14147fa43cb8e3617fc42a439b908605820a2c20d02890d3601c823c8683029ca144323803e029c51c431f8bfa17ec82e4317822a036a17cc7811b5a0d341899216853f0bfc18f41318162024a013c19709e10006019803102621c6c00090670a163a1436386cd0a0a3a0c01385ff07ea05bc7438a3f22ee3d843d384350b722efc4a282fb05da007473c92e10de215846048a9f0a2e153c73f4001826200cc0b7803120ce000437e8427087a39fc38d8e870c0e0a342fb862b117e212c20485170a0a3a0a098d06700021bf4098829f084e10f47b0803300623a0c7438e7f1d1233c428b86850c0e160c204429f826209a483380271ec20a7c8a7885c853f0a7c28593c3010a535214fc5130bfe1b1c1fa848d08aa021448f890b190e208c0124131a0ce0374280829f20ce3d84a6f8131026b21cc04841318a02537c7b082f920ce0de414f850506e6083c1348001004e247c633848f094636d4254813509f204c44858223040e109c1f38467133e07e43188d091a0e156c67390cb0c0e32ec20342f98a0a44bc2808dfa853f14149e1426d8bfe1aa436e426997e219ac134891f1b2909a62ed85e51b1d08d603f81ae83630bfc27741558dde435a008c0190022228c08a91df0efd0346286901e813714ec8958c66810b453c3ba807d010a06c404d80f5057e0f441b9837903ba05c451e921900fa0b0c92984c101a201aca458595075e532c3838b7c810b09a40b8815504d20de41b9823500fa52e404d80f507a205a41ee8a3d010a1b3c3888fbb0c821124326426980fa453c651423582aa026c06e943683bb372c30784a88363045404940ab90560abc0d88f65067e0d0419c83dd07b602ac1cd829e83630f1c3f5807d08b100be09d856703ba12aa00ec03904da00bc00e85ff0a22142c03781b1041a022c06e823507ea31341ea8269136a3ef47a985b9154216440ee8e9084d30074282802f01ba09b40d8808b046a024c3d08c4d0bfe00e41fa83d5062e52a437e8776846b007428585110362083411a878500d508d68a783e704da1c7a0d8c115003a142c2828511005e09b401c816904ca0c6c06e858707ce32cca148c4d0126453c2aa880f1122345c0d882351bd609a44da89ad0fde529c9398f530ad61c8c3a2842917fe30245f383cb05f109a680e901f2042403c80c94a9085e150c5834235a29e0374420858f29521dda00ec02f003a08d41918268853b0f9c18d4269805e00740d08235072a0f1c286850704d20a7418b8fbd0ed20fe426a902f2062409c80983fb205113562fb85a505063ad475c85170eb10fee3a3851717390fe63b48f671ec63da472b874717390c5e7af9021201e3adc21785a4853b06841ca8507152509a614e83e704da29c411a914f04d10a7600e802f0342024c11ac02f04da022a00ec02f04da0074045c07f0135007606e806f04da0074626808b229e4f5463389b5117a4f74a53927326aa1fbc21487471ea64ab42808705062d022e0379021149229c4807842f0a31019619c8234803b0f9c213802f00de09b401c8169229e09a48128a4914e2007428c8fa500a60ce411a823c805f09b4017871b0a16537c03280911f62319a032c02f04da1c6c28594df0a2201bc366850522ee00e40b48fd9203e0644032843d00aa10c41ca8cdf037e0fea032c02f0e36144414e806e805f09b403285110a0e14346b783f900fe0f9c21e808b1bd2498428e802f201e4094811901d0d824082045c26d00ca144428683f900fe13d41f3843d0a0e00e40b4808b21ee135465984b3203d13d60af95050ccd135613680650a2214346b783f907ce10f403f87690a0e00e40b4801900a602046598f3d09662cec812874720450fe6032850d0a221da41368d6f0a0e00e40b485c5003201540298cb31e7a2c9459d8b2b161a0fe480b90150e8e4042032c0dd00ca00e426a83f50bfe15c226ac06f04da109c03f86490ae2141428584d521664984a8284b289ab01fc13689bb220626ec0ea8de90a39019601c826d0ae217fc282850b07ce0194047805100a63cf43bb93fb235e024a032c16919660064032429da01e4084217864880cb05a4848851f0a3a01941108781247e314c14e832087ab13dc9fd809284db09b421e92b507ce01fc213803902d20f5403784d5010213d489684a509521df433994a522d22f9468b86491e7a117227ac26d09aa10f495a816910e201fc16283dd21f91356136843d00fe00e40b484d523da13ce25289bd095113568a7826d0072135492b823c89ab09b40b48039087a0fac26a807f05c6022c50080532951135664b93ff09ea36d21eac50d04da10f40b4803909aa36d43be85c10a224f0c1f5889922520f5487244d582d200e4136843d07aa01fc42343d58102054442c864a862f40bc81386ff206109b601c81690afe21f413687870efa1e0c18b83ef07aa023c00c804f19f2297c08a84d510150f560b4857f10fa09b418b83ef0efa1e1c01c85070ae2023c08a85870faa33e43ad8092862f00e429c86bd190e33e418b851309f613cc44c8422862f14e467c90c70f0e00e428386b1062e04ac30683d484db15fc43e803902d209b499f85dd01ba05a425188731b6a449c4db880f15f509b601c848b090e33e443584a31b26144c27a826d269521f62bf85ff0a72)) (q (ReplayFast.packedGroup 6 0x4fc50c800f0f8e2eb2007c13f1432092c2db800f0df2351c86883710ebe084428481ff1e35003e09f8a1926ea092c5d7807d132a08fc5b1853316f2026c51d91350276057c912808116b20e3c00781e516d61ce45d0409b827e286403e899516c62ebc2db837716b21ae4071800f170e2dac52b8ba1251e026c1ba417f827e28640bd815b02fe0df41bb8371175a2d645b1800f0a662dac5bc86d707761674123417f827e2864120867c827f05fc5d6813f25ad05fe09f8ba702fe14d45bc417f8dda04fc0ff87a910a21c543688b5907a21b1c36885050a221bc4559413fa3fa453c0c4813f18161bb436887a9044904fe5d3806b042a2ebc0c48b59075e04fc29b8bad02fe084c10c83d100de00fc0b3421982de17540b042158b2608540c494cb181508560c486ed1815084e1b08ae683ff07fc1f38d8883ff01fc1f3843f081a1c7a0fec5290a562eb40d28a1881c70ebc07141e3a40e2ae20c6c7bf1711058e2b3818d02c60f1467781e70b322b8c2b48ae482c7159c97881e302c506d60b2856082c706348fe81b5130a0634235856704262cdc97581c3099233741228af702c6056c40786d707ea0f4449141f787a2079e12281c31b4a015c1044163836a159c0c6846b0426070c1228163017209140b08057083a08220b1c24503863694103816307f506d60c6846b0ace094410981e7166e07dc03e8a03124e06d48f041f7966e01f45018535161d079e12881e38aea2b920dac1c300fe1124142881c831b06344138230831b06342c98ae4831b15dc0354109908e43dc01c8053004903863d4837d09e102ce57280b301c2042409ec4c9098e0eac4ba40e18166162c0da8975016601ac5728aeb01c22b541d7810901c71e54343908681c301ac5728aeb1c0a22ac3ec88a70fda22a44178795036a25d405989210b122b7432d908703ce49d410a821901c60394070802d15b2018c9fe83b905a621b409d8ad7058e17844f8818d027a0cd419886e504dd06d6059806b15ca08e41618ae70b162bac15f8ad30cca172c084c58915b902ce0358ae50472159c57181b503ee04244ba868b058601f4573879b0b362b74263830b114e1fb40f180b305222b52059d2a1027e0e9c9fe80b70165078e12787a307be52741d392a115a902ce059824f010a08d4142416b894e2b7a084c10303ee01ac5718ae50472159c2cd8add0cb6036c26481090ee21e643cd8ae915ce1b340da8db315ae078c11b85a9074e05ac2c789f083c703940fe410995ca166c56e84c915c606d411c89210ace078c2df88a5114e22ac44788610fb20424083924d01c60394070802d15be2b4c2a584a71466110474c84b50902483c31c926f052507de57185a300d62bac1f381f7199d07f61608ad283ef2b942b381f70d160f9c90a41f78e462b943ca81f701ca039c5698adf2256129c56d8441099e1cea0fbcae507ce040c3ca823915b6133c2df88ab23d6018c452888f0a9a137c11c81f70bb22ba412593030276057c0f28ad483ef2b6c9d791a0836f01f42614181898a0caa0b9c68d0406338a066c4190e0a06dc72a405d8a42377c61c8d7080af07f40f981ff24820594637816903d2056c01d80b90a22017405194f911324bdc35d8057087e033492989f314ca18b429740cd936a0cf44d592850f5a033424c8714819b0dfca178d4707ce075202ec51103e607a40ad816518de07f40b4803b046601741bf818521060cfc1a1818106760d44066885314ca05ca02ec1f303d208cc288815b017207f40ff924118de05a440b87a9225e1c54a7788931042017421f84f3010a37a40fb92530a5d07de0fb8cf30665158648f82410a9e15849258a5c8ac3021c2f0454f923e20b223bcf1b15d10836285820c88b705a422d402f816e00ba0cac4770329147e2fd90e88a3b04543ea4519844e1e5a1b4c07d06d1144e08a912289df176c277432380260c8a00ac0151bc113ee0428904855b00ec15644f9a5760704356839c895b259436740678e364ac2005c067001501663418058872f0e5c4ce442d886a12b2115c42d045513d64068da086d3088c1b442a782f20a9a278c5b1231113be2f290ee89ab04546df44c5822a1312255c07d18fd095e12b8bca871f095c870434597a20d141c74489851a3ca21f8c65d051a380a13fc16f051a09fc77243a5810a024a1b3c367153e1344244427b84aa179413d85e90d52372217fc6bf0651071e22881c7138a0fc44ef429987a20bfc49b41c9923e072404382990749119e38b8ed688b7500c36490c488b31e54a304455906e540c576444980fe1cc2202c77f04790fee496841c87eb32fc20240fd8d4a03f41fa828b07ea03f4338866d2412204a1fac0fd06ae2c6c78d85110d9609b44918aee87372c5c58e82130af2314403540fd87ea0fec1cd80fc87eb452c161835707ea0e6c0d585b287f71434930439b87360b0c1fcc3f5087d03f69ea866f073612a407e82c31b0e05821cdc2c307350fd64218039123e0d5c1fa8de907f20fec38f44299fca1c147f44407971a24521fdc87122590fe648f90f727d24df21fac9bb10861b121abca3f06ad0f2e33b949486af0fd41e5871b186e14445f8816100fe10f401c850b123e537c4dd899f09e636d41118c9d14820fe41ab87df134e2f7c2698be087f3142c288816f027e116c03543f58f52) (q (ReplayFast.packedGroup 6 0xcf67c7828f1c4d0cd67338e691cba186c68d430ba462191c1ee844a8307060c14581830615000e31c80028617494c192830a866310fc863432586720f6c1ee927a86170cc49298dcb087e0c2ca6683dd229e3f747a4430ba4a62acc6e5843f09d602141ed914f0a32148ca34837906e6289c22a87fb0c42399a0c1c01701ba00e418581a50306014419883dd074a01fc162914f1bd21a4429183932525060e01c830b034a08f41ba8039030608f20d2c813034a014c11e430b80720c2c192837306f20df411e83dd00361264a1c871486672fc413693dc864b0c94198c07d03060b12192c03901ba08f41d2914f00a201fc94985231bd20b12185c2ff10250ae67e282831e8505060a085f705710ace3d682b30d210bfe01c82e7976e014c3af823c80071a6c001811124590b7618c819e85a70b0c00742c7a6ea21946438d66854f170437085c2854b14340b7429f853e11f423d9004853f3ac423c8eac8537361417e82ed1df1073e01b808f00a6067403e8cf71216056c48f829b077a1e8c0e7858b0e5a0b143b0850926160a9451c41e38f3a078a14dc19d034246520e7c90b102a33dc0e74299a1464c541c885ce8527486c56a429180ae5022009c019002608f2137c03d01b109462fd8f40848f142c246423782d200f421542318062331a107c36b05fd07f6030809283c746c438c40cd886e03320e5cf2708723cba0dec4a7037a472c30a8d11159d06f616e8dc4833f015c0db835e83330a3c822415d875e2062066ce4b08764082030c1830a22060c0ad837704960f4403581a1037a0b043d6837106fa07f42fb806120fe49ec11880cd27c22d6a066c1cb16f62df41d780cc80c30ddc0ae8183049601f40cc83d1033e07f41be83710f5a0b040de81a103c6247c11b824720f64a540958d7f041e1ccc8e3864f0cde51b40304247a50a2ba456d87050876107c72a41fd86ee060c0ad807d07a206840de82c106e20df412381fd049b14343b4424786e21eb485f869083fb08dc0fe8239952e522a0fecae903fa4e8c57541e38bc617742f482770d1a41ec11b90b91595067e0c182c10f5a08e40cf41838b92092c0f1837d037a0574123807d123e069c67b94d303063152123c17b18a9078e2e48377037a0f441b8837d0496078c55c820f18aa1e8406e930282bb00e40ae42398cd61a4211bcb5b15aa2d3451b835b0c46386a0f1cbbd16b505760ae824b260606f41be914f18a906f61f381bd06ee17241e881e30342066c321801d048e1eb47dc869108b607f438f89170202464a0f1c1bd06ee0b041e887ad06e20df41258fb924860fac1f385c900fa247c21f94cd0d2237a41b7845b0cd6530c2128c3b0692143405e90f50e3e17b4035844309ce3b1a0dec3770b920b041e88371049601f448f83e707da099406d89e727560da48c8924b00ae21dc40781bd0f1210ac69a856703c62d2a11ac3a900d508c616087ad06e2092c3218519222a1cba112c7a92311088e27d8afe8433045401a92911879085608a82e6842721c489442118452088c64e892c840f0f4452440e781ce198c1cc41ff85323b020fed06b15a907ae48f800f0f4a0e4c34841e580ae46aa078c243045203bc07890bb040d021e14b92a68107058404381610f520204219891f186e28e415e801f0446020a0d9c15b064906c615487bb0f9e0af20d2c2a7176d05fe01b823d1c3e11b20bed293261a37c2056c4350d0a307a044c0ad011200e4047906500a6468a056d065015a022456d40d788e21ed44da40ad886a4172044c0d7201a02b40d081130312247c832905d011205f47be4151823e0082075c3d10039035e1a9906525ba1c6c1468ae8815b01fc48f80ad02123df2056c0ad022600e403f90f702a2015c1f380d6815b4194141807f072a4104025905d084e00cc1e8914f20660c0c27191130c5e2302044c19b0346020403f8427087a410483280e30506022445f85b50c050226425908d1446444423a8cc901d6123c28a904f20c20aa404480ad0465054682e906502a23df414180e300fe109c76d80311b461ffc400884b0f6e180c1ca914f208218bc5114151878e044c832891f02a206240bec06500ea156c08f83c70042044a0a8c07f028f247c084413fa5ba03a638d8ae881c717eca4b409b83d611b2010c5f70041003e0078b99013628648a7852b174d038636b80570cf1026e8a78ba7001e2e6409f824b01c601f448f81a506fa32740d581a90136038404382c50eda0a6c84040e3974e003c5cc80e3074e163c09f40e38496057c5ac815b00d6054409d807d132a2e9c11f800f1732247c04d80e301d22ebc2bc814703fa14a45b18bad287e1ea42c7817d01c22dac39b816103920b120a3c00f028e2e62074c15b00d6003c5cc80e9028f0df409f40e9849601f44ca800f173246541de8b6b036620d45c380e9027f14a45d640e997ae30d2071c15f16b205445d3807d0f1e1ef43ca81a506fa05f45d792f917ae1b346c4829e81372e9c0078b990a4e2de2007c13f1432026c0ad806b26ea141c286815102be14448ba90d105ca2d643bd91a7174e003c071876507a206c204dc13f143205ec04d824b01d235f40d480dd16b21e8431683d10a0a2ae2071c13f1432247c2bb856d170e2e841f783bf27c5026e09f8a19001e2e9c0a380dd0499003e5d7817f00d6) (ReplayFast.packedGroup 6 0x89664e8336829f053c17d830302dd07e61d786e28357022c0ce87c281ef0064074800514ca2bda045c37d00fa247c0fc808b0a9e06ac64e80391baa1c6c2ff891f0f520894162843301ed07e6174871b0a220e820fac5fd0bcd038e2fe80e2834b46e4794419b86fa36420ccc21b1f1d060e01c840482a340e46e58f7082830cec61341378c3a1884574412980320932068c427003a392c81180d1204200b46dd88010f6e04240948c2f0a2229c2094c61915d104262f990b708c9034681086fd084e0074725802d204630bc2e8881b02c60342074c50d003203a4288805d80ba136c81240e9a046144402e40b58c723e22010c019000a008201fc305295500868a7802115d214442868769007e520c0ad815f21a629bc2998a6a807f29c457440218dfa453c0108511225e356c2868507007e00747259021070e3d7a01fc03f00bb334c3ed403f966e2c3c29a852714064ebc5964021a29e008428391ff088a14442868769078e1ddc37e89c91b16334c0b1805d161d00862888f1b0169006600280210a220f4478d81090032141c074850d007e2ba4a6f843f0a4a14ba01fc10902822ba401f831902ce017c0948507026e0f4c2d741418c2a017c01f8109063209540fa827929f22bf483f41378c2a1ee48a28278822307e41f38a9e82130584074c3c7016b2ba4045c5110e350086002851100423dbc7b9870501d200847b785111ee61c147b885071ed61a6416e8e9327ce201446b8ba50a1a3db2010c51100420c640454021804202d4382851107a203a205ac51107a23c6c2888021016a0e1c73540b58a2200840dd8ecd0b4a10bc06e903a81171c6c23b40218a22416c0458fc506260f44010408ba0b217f417b825d100a235c41e87348043416c7fc871b1e36339200cc37d15d1001600280038042005c00180dd0342453c01f823d0032022c1bc803f0c224a4a045c003004200fc0d0823d0a22006c00c83a500fe0f4400e914f07ba0f1c06e80170a0e07b447b83e7196646943b481e7127e49a424c87152525000e010800307a2118a001c02124a6000c032c12b061e0ce49d885e504ee0adc1ee8bd0800700842888065074e29940458e671cd238d42fb80b50006389a05ac0651c6a1a6c1d3800d1cd2399c5329253055e13ac0338df5115e00c4401928d119e0cd430f8b8108d61732045c065074e2994929828f1b6e41647e2802d22ba1d2434d87ff10064a3442588cf01160cf4157844f09d640dc0338045253e02d48fd90e70ba218cc31a86370dbe4114205848f14c502d62358b811075022e31c811080cf029c1854065a0b60a3c73540218516204c3f580210a22057c0334021851600fc4098053011e1fac0ad819d00ca08a437482b51b5e179430981a5212a32fc28385110a1a1c6c1f392fb1e3654140104065851600fc4098053011e1fac0ad80170fa210548a785110a1a1c6c1f38f1b00430a1c09b400d9cd242bc72540058306066406e92b505521eec006808b016a00140108065028100868c991a506120422002c00d016a00844a385fb232600cc8d280dd256a022c01c8263100a2114002818907a21ec400e8d65122e076c1db87490213142c8cc40058066251c2fd8263100e1f9c00281d10212245c245851c8213076c075402181ba4ad4045803905521eec15782b500a604240328d170312068c0cd924b02a200847958eed22ae09d4740402185521eec06e92b5011604240c480650042047c0908400804300cc71580210fca416440281b98bf6098a0a8d0531e4e05447e140b581ba4ad4006808b00720aa43dd80b523263cac15782b500a604240328eed1a2e492c0a091571d02052614b907682830f4455940b581ba4ad4006808b05521eec05a81410612342c03291988283003405a831f0066037495a808b00720aa43dd814100a60424032818904c6201c3f38e2b0292047c7e341498fce00cc7158403023a047c74f82970049050605a831f01ba251c8cc87470066098c3ff88051096235c48685cf0bae174c36d86970e0a1c0c1288db7206e3dbc2d5804b0cc614b205ac03301ba4ad4006808b05521eec05a83d1003a077c0a0831100ca251c2fd874d04c60ed440383810fce0524523406582120194626414181ba4ad404582a90f7609cc084818903720502139c033128e0ae42fd811f219906e608f81210a0a3f0205ac30301d5003601c82a910260abc029823d031202d4139800d05d60a8c491400d8066003414690591f1e17ec31c82630ffe201c85087e719620a52006c0331f063fec7fc86390bf6098c01087ff001a06e2139c48902dd04de829828d1fed02d601c881300a608f46e6808f0e363c6c5ad82d7064e03747d7821f03120ad415782a90f760b9c1a48137228e00941f580b508be17bc13989fa869314f414684d685cf373401c8053011e1c6c78d8b5b065608f403e874f0ac20f9c18b41998516060c15f858506a2494c157833d067e17ec15b82a903320b9c73585ff0692098c68787ff04ca42844788e5c833316141a8833f24a60abc19e82a9051e066418183d1204106662fd826322ae1ffc94f90a104ca23c40cc43519c0e0a3c794434985d60c0c17a8e4b1c6a0ce400a8c6d1b010cfe900905885cf0c247138d0f13da099472e418383060cfc01c82e707a2204a1a1cf8f0e0a3e4a19fc41d0305))))) (q (q (q (ReplayFast.packedGroup 6 0xc149837906d642fc92993ba8007002c18180031e5103460059053013e16dc7fc80050166293c6ae820115aa0bf479440a78f3e027c2db800b123e37a482986910e7a19b491083011286001405940878c6e18e40cc904480970b0c025808703e202e204fd14f000a2b92005c2c1001501de0028aea8007000c006c0e915d5002e04f867f001a0014005802101d2109c0de400b801a017c00285f720da20043db804b013e19fc053800b03a610ec88e807702a1002e006805f013e029c23f85f7000a41b4025800b1cca1404731850b024639aa005c0a708760034002800b013d029e006805f000a17dc053906d10021edc40188cf0096027c33f86a121d21744713843b0c5102d643381f303d202e2013c0270b790036002800d0bfe142c1618265016e027c2fb94cd124225d456987ad25e2039434890fd15ca197c36e8adf047e2f8c34986a7116a1f5c3ec880b0c7244ec4558ae311f64bbc82184e4812f247c203400d814e027c2fb82c30cfe052c0068265012e18e405a82eb01a206ec06940d185d60074322819f18e102d6002825d229a200423587b70636095a04bc005013e17dc33f8f931f1218dc04b801d2a160c149ce88d4812f001404f82c30cfe00643a780b4801b029c00680970b0a027c161867f04ca001405a863908ca107402e40b59dda3e4c7c68f890c6e11cc1e14097813e17dc161867f000a0084074801904ca034404b86370169025e2328655005a23547358809060a1f8a006c2c3001a122c4f7400d85861d3c0a580a7013e161452481b910021edc3ff90a10bee0b0c33f82650916001413780db13ce138c9cc862906f6042404b80a303f617443008605068629c400687490f221d0414a8877022640ec0c78e1308421094508414b814e53341618427007a0994010814b02da159c245874f0d7a356406d917d1492177c110822d223616343298877169505b621380210b0a001404f867f02da072c82390571cd6140c239860a839700140e5843b1cc9072e18484bd0bae20ca0b6c585013e19fc0898e071e42072c31b84bc8297109c0a582c30e41052e16181fc81a7081c6e6402782b6009c2be92a6814f034c05382b281a7027c2fb867f00be012c002906d1006200446787b70e52034c0de862901d2174432b821b1e423974005c0770015034e10d867f0bee027c02f800520da200c46787290096105a04fc0050bee19fc069805f0582012c0188e690876368c0a5809f1001034e0b6800501a609a457440d39cd210eca66891f0e0a417428584070a1641549308e69000a0b0c48f85110a0a3cac114880b031e04444fe80d3222905b60028de9299a247c06e821904d22ba4382905d0a16498482a87770a0a0f9c203822882a319fc7fd816f01d206f2005c04b0276217c2fb813b00be24c43fa80bf00160bf46e6886f0a160f5a03bc05f0cfe4f9c40087b70bf618a42e886a1100e1f240de80e9006205b40a8818f285a01dc05f800a837b017c9f388010f6e200c467803102121c942e6416d80be4f9c40087b70bf6012c160867f1c0e3ca40a586031e3a372c771415186120c0c17a800500be4f9c40087b70bf60b0433f81511b9605b4301837b1ebe3dcc7a186fd036317fc00a416d834a416c0b6902082a3012c33f83d102a105b613685ff17e200520a8d00f2042052c725409f97d60542025c1b1058619fc02f83d100c21eb41ed90f721fa0acc02590591f1e40840188639013e051479483030202427c102846b0492118204fc0310cfe000c0748464809706c416087ad0d22197c16180610126109c87e80630cfe017c2fb809f000600c4025409f8bee06c416087ad0d22197c16180610126109c87e80630cfe3d84002804b95a624844ba89f115be0f3c5e6823b0fe60e2c3eb913b10c623ec155849b0c0605b431f804b117e027c2d341b18362109c01080dd058606f401c891f19ee024c84091ae837b109c6f4826b19b506c60d8867f00be00140de8ff910de00c46d18ff71002142c3db82579e360dea0dec1b1037a11ac6f4826b000a0b0c02f80dd0cb62ba4527824514563c6c00c89ae837b001433f805f107600c46d188010f6e1c341bd41b18582017c0d8867f000a06f482c86a10c6e086c82241bd8bee00c46d188031002233c3db86030c521744300865724123dc20d8c2c10cfe017c018800503623e447c785f71b46304c35041b183623e8482c41b18bee41b44018801119e1edc87493990c0605420c8c037011e2ba411e8c370f5210cc0ce819701060ac40d8405f80be3b340c887051d91064676582751d02017c76680050d56322c40288d702463b142e787470a023b1a02fc2751d02064476482751d020bd41818e9f1d6e017c21d842f1bea0374761405f8d5209642fb85ff04ea3a040198005002a0c5428286fd0de24b841398c2f229221a430086071d263aa424f82571d86017c60191c30e261c4432081bc832309cc0c842758a223b34074800500323b2c2fc8eb7060a097440288d7291a141c76241918066001413c8189050e37d40c88ea904ea3b2c7648cf11d8651e421793970ffe14c44258276850f00140c78279a64617dc76442779d92001401c88691d5209d47618607085e1024020823c84eb0e5421e808484e704842828ec4815f1464057823284ab19ec3f04251a11206a2114c1630735) (ReplayFast.packedGroup 6 0x18e407680c28013109c01880b70bee0074729828f020a02443fa8385100e00243e980c508f600a481540918bee36ec8368df280ff144472a4079812e0b0c8f440738a260582038c5b905910186354808506e250e44858fca808701040428160806f0b0c007800b00fa4d9457291c5099a1dbc56d402f8d0a003a016c0151aee50e2005c2bf008a02140058045008200b46e5925307ba0de4142840d154500b6020843e804b0104012400b801601040228025857e3e9c042400b801601fc0228025040e010487f40258082494c0168f6f0082399c021800b00fe3ca401285fb008a040c0878117005e063c038402f9e520c0c0d2802f003500b60209253008a00b40308036805b002c0209253008a009408b810f00fe16142fd8103005a3b8c039809104c2201c3e4818f00f1024618182f51ebe3d0c017c6a90e7e309a016c00b022e043c020807f0b0a0094081807328fa00bc1968c27083a2aca012c0411cd241640128f71087600b2012c045004a002c175807f1e560c0c811830920ba0bd47e386a925c21d0c0978cfc805b009400582eb00fe3cac17a8fc70612417482c80411cd200b419f8103005e043c1968117184d01fe0cf8044804b002c022807f1e56015c020810309fe41642fb8e69087600946b68507190501fe0208e69005a0cfc82c85f704c2201c3e48103031e10ec03c400b80f600140208045001601fc31e80b31bee0a1203fc005110a0112005c0050016051203dc3d1008901ce0228061884e0212022c161008301fc042807d023201fc022804101ba060c113807b186e04d40028cce808b05c4020d14f00fe01f402080052905010603e8039047a014406e8041012204d412a8df08083018c8a7804105a63fe409b8005006d010603e8039047a014406e807f026a1e1c0304037806e058408182bf07a222141428e4b1c0e03d41818ad50d160dac1bc81dd15d214dc70b914f1689002e288800a806f01fc56d402f9b1a388a012c1030ded006e00e902f0036522c01b80e920420094022801b291600dc0079021004a00bc25f816b058900be01289748037408421b85fb006e39440169021004a006c007802f211e3e1c31c825f0ffe428442b80412212132c25f8e6f20360116243821723fa1172017d0210bea3af200dc0371ca240840128f6501a201bc00d8ebd020a00bc81480451f0e1dcc1624045855e0c9456080bb18b5006e068806f1eca17ec01b8e51005a4084012908f1f0e006c13187ff2142215c022807308c211e410b902903a214040c785ad204d01ce0128e6f04ca406a00dc06f006e408401282eb15820c248a1833901e640c40998bc30662298400d8dc7090e10fc65a81771a410116012848f008a406c47884910552372c8094045890e127410b4041808a155c30a9012806f40bc8108025008202840398637203609945198ebd291600da039c025204240bc02080a100e619fc728802d0c16427ca4580ab15810286039902f0cfe39440168f870c72496430580d1158101ce0129021205e010433f8e5100e6406c1328ebd006e522c5198f8722b648f428f4073a05e17ec33f8e51204218dc878860b11963d94a4580e522863e1c80980a10455010637d826508c100de05b80e8804b01040378037205e009481084792052142c818850122da409a020c025204240bc23c80f6806f009400e9021205e11e48148e510053063c286806e804b00a475e801d004a522c07c806f00820f9c01b4041803a394403e818f141d00de8108041090e406c4e3803716e1010600e8436804b00a475e902f022e043c084806f024e17ec00e8e5100523af401e810302d201cc8848041004a032c56e41098bf60074728810300e6063c3fa4073803a10dc8104029816e03a40148f87205e17ec00e8e5102063d94a45844f055e404c6b8804501f201bc084818f00e504261928ac081f300740684029a05e17ec00e8e5100524084081809926ba18e45889179045e3d94a45838105520bac6e58b0b20263ea41f08045059500de24784912a02404a013c037022a009c3d9823d02b6065c0ce926681ef143481440e9a05e3af4810801d1ca203342fa40e5867220aa068cf65205e3944016948b0a22141c2869031204e47fc74d87690e8e03440cf8ebd08fe03946e5844f22860aa47c3917901ed03966b890130a2e30cc1f38c0e81a340c48178747204e1a642fd82eb0d8623bc40481b880ef01dc23580a7a29e000c7dc871e80ef029c03b824102b6247c12840a7a29e0b0c053803501b2156405188770e3e000a053c2c100ee453c161891f00c62d045c2898d01ca034438f84d91802029c8758b8881a30b0c4c6823f02161f644559103078a2e2c9118567126901de06880e9149e091426a8077229e000c7d8871f2526317c2068c970a020a7a074c0d1229e0b0c00187ad05823ee434882d10fe203e2068c3e700ed029e0ad80810449027e9ea8002810f000c87e93d480ef0b0c04940618a463d12025c19d0b2d00361ee837706e22f42005c1290019000e160800b20b2000c7fc800501a2012c043800b20b219fc8a6860b0d420bac17d82fd1cce017c81081bb1e51012e005905908c2002c82c82c30ace11fc13284668007002c82c94cd07a2408400185670e9a495403b40038f5a1a44005902107b601841619053013e029c02585b71cce)) (q (ReplayFast.packedGroup 6 0x2202ed2b526c901663598005027606040848c990d56201440088d70f6e414c6d8905500c61acc05b8a6f03164d8c2e786950d6a3f0c02e8059061a02aa084c48b021204bc120815283031acc78d813b1b9a1c6c0c08b5a83ab07bc07a41d3853e03f20abd19f02ad072e26094e9065d0416082800a8213505c0848d1f1c49002e00584d8838f002c72241bf80161fba0dec91f058d06ee00582108373247c10c41af8016088a0d2c91f04250676005836681af002c06b41478016051a0ccc00b255d04c600581308273247c09c419780160fe20c7c91f10e105de005834082e7002c1324171801612ca0b6c00b101505ae00586c482d3002c183416780160b8a0abc91f0c2d054e005815682a3002c32d414b801614ea0a2c91f0ea104f600587c4826b002c3a74133801650a2097c00b09b904a60058288824f002c4854125801624ca08dc00b03d904660058c46822f002c0ea411580161252087c00b1395042e48f8ef48213002ca28410780162782082c00b1a09040e00589ea81f3002c93340f78016279a07ac00b0ff103ce005897a81e3002c42340ef80161172076c00b19ed03a648f846881cb247c66b40df801632d206dc00b073d0366005919081ab247c47940d18016319a067c00b12f9033600585d88197002c9d540c9923e4fa2062c00b23bd030e00592be8183002c94340bb801646aa04ac00b0129026600580d8810b002c06a407d8016036a03dc00b0589019e0058974808b002c4cc404380162622020c00b132500de005895c8057002c4cb40258016262a011c00b13a5007e00589be802f2704005c00b003e11ac02183ed002e47f41218045008201f4161843f006e167c28685010a16008c064820303e205a4015810f00ce42ac0a98493004a0dfc41f8e1d230a07aa011c043008210fc00b91fd003e11ac00582c318d6146c2768022806f005c1218041006e046c48f80f0806f010c020843f07da00dc00b91fd003e11ac121810f0192002c02082c30a36124c4084037802e010c208807b037d007e00b91fd00860f9c00f40298b1a079a00fc01704860114020801f28ca076408d878d123e03bc85d84e0803f034400b8243008a015c0218041087e10441f5801f07a208da00fc043081a103c20880170486043c02280c900ae033c1a9804105860e0c249924b2156019c15f83dd07a2082458c801f02e6054c2c68ab90a8220fc70e4025808a01f40148b191571005e0228099002e032c0624017808a021402082bf006e026492f800b0586009406f80f50daa0f447d380170b4618eca458e0b001e01ac2638b8b075a2d9a00bc045010a010415f8fa7002e37bc01b4025808a0f443d180df004a03043b44025808a02641e887a30a16500c3b183f31a79005e2b380bb018602ec2b380450f46021401b925f07a2005c01283e90ece1cac8cf846b00fa104c89840bb80d602ec92f80cc81bf497c068c71f00150336022808507ce099c5c240bb8ace00dc92f800b019a034400b82d3098e17b403580bb0f990346161800f00d6002c25d8579172903362b380c30132032c02280c59bb20212061c0450f46497c00583d10ed21c7c060c045010a03d40b484ef01bd02ee1f781c6806f497c01b4099a4be0114020800b049e02140d7884e805f001c147801a8047002c020802e803f007c932802281270c240fa409195ca04f456e407f9fde1a147f84067821e033c3b587dd1aa900be67d847d1c3900a609382908013010404940079c96001c00d80671be6002404880671be6392c017802900fe394a048c01b1c96522c519844f138e39243e58e4680cf392c003802f1bd20584014801b1ca61a142fb803d232248c41a0807904ca0794235848b17e20744724806f1c9e18dc048948b055e019a048c3c31caa17fc2828e4d14b60bac17a8a611c5d00be00d8e4b005e394a03fc975003613f400484b9249e547456f40298036392c729868505a5001e7298e21003617dc72586850c72026432b8007119623548508809005201fc7b285ff0036392c05d8e47087e02442168df30a72392205dc01b0bee372c8a182a91c5e42742888263015f0bd4037407f803617dc342865711aa20249a2885a8053006c2fb8e210c72392c34280990cae23343db8e550e0a00a421b8b268053006c2fb8e211c961a1404c80070c72195c46588cd0f6e3954382807f0c0e391c4128f65005241fc8a18df3065a38bc05790b524b101fe00d8e4b0d0a10dc3124007803617dc31c8657119a1edc46a8809291638548a693451b4618240378007092e189c35b807e8133388431c801b0bee392c23c8e4f0a02142c7268e55019a0f9434c87050bd638f404c948b12ae385204cce55003617dc04c832d067238bc17b829902490266725907f1c8e030471e882b1c42394c04c8df3015e006c342800f058642fc34887ab04ca128c38f8e4908d6196492c4099818238f4729882b1c42392c83f8e471ca2024604c83e10c0e0242057c03d1caa392c17582f7061238bc03783392286015c94a812b1bba14340b3863b1c9e54143b481108157002c3eb81071311028615784eb06d60f6c1ee827d0c1e02ba004c427003a002427e83fd291600a421f409188fa1a141fe80310bee18e40619259092e232c17590a1052a4cbc1548381059a2c2c71740299b96113c1548e210132) (q (ReplayFast.packedGroup 6 0x74c23e850b0211005637e8015006201241f3848501ba37a49488077229e00e43ab80ed01ae44f4164809707de21d437381bf08ae1d1c07483f10a22087a024c6fd002a00c48a780dd01a2063c95a84a9294a011c24283e707de114449a91d5034a0b24908819c808f1304077819708fa1fda018c009069a0144027801f229e00b60b3868f01a1007e00980dd0072453c6f48fb9005a03242358116802b037437e82d5002a007c018914f1bd200b2018c34d19f203441a68cf901ba142c2468bc702e1007e16a80dd002a041c00f80dd0a1612340cb84c0803f091c07e40158bf610a4084916f09220b3c96580c08023008c0b0801101ba005400f807f1fde3f7c16a8ea70bf610d427e8607010e189446488c31012233c87485cd1f0205d400e88af0e9a3fcc2858fec803f007c7dc8de904d6453c0e3402d81ba00e400980c91bb5007e016801f00120f9c8a7832e803f00c4242819b021e007a018d50501a100b606e816a802b037401c80150316121c22380a901ca09140c1401581ba004403f800f1fde10d42fd807f1fbe181c31288c3119e00e48a78de900ee334413580950186147c7c0401181ba00440168015059d00b6757842d1d490056023825b0022012401685fb08de110488080150eae014c4e3805502de237c06085ff039e0f2c02c8bf1006101661f3801e80ab11bc22085110e36374400fc0fd1886258c00f4015808e096c2fd910100220124016846f08820054288871b0a1a54142468071187d005606e846f088200e40b781bb11be0bd425280c10f8217fc00a83330063037c1ab402d8bf6051c1a680f11982014402782cf00624404175809b02de237c17a80c10f8217fc01640498022011c2fd801d0092051c66082cf006244044578303109a0302024c0dd08de1104024914f01fa37a4668826b07ce0662024c4410b1e092c8a783df0aca28d2008c4410022007406e803908de18dc220802702de06ec0198303094a427c8a781148023037401c81350022009c1a681bb2a0a12940688fb1038d011e237804700aa3abc024900b0e3630e400e8135200600445c485b907ce02345d44049808e015475785fb08de110401c8049021a142c80185b90e9a007406280110a0a3ffc2af854317062e7c1f3808c80ab17ec11840498bf6235440493451099011e34284350d3e398201fc0051ff217cc01f804700320084213843d1fc2181c02481dd206a145c63885091fe9012609d8ff90e0a330a023cfeb0c6e0f8c7fc85f31aae05bc01980591b461ffc04987050e021c2c78d85051fea0154213843d1fc2181c0a687fd0d0221e442580330c6e048428b83ff0d3a011c2748409103616842a4804903d6075c10e40559fd600e402a8505160a142c7f08ff508d611347fb40939ff205bc0198feb1b4620043db85f30eaa3f8421e8bed00aa06247fe8dcd22da151c1b28ff480b3024c0ca805f02de3fe408c8ffd0eba042c213874700b104660b780331ff217cc0979344812705bc7fc85f30dfa3c6c2ff850b1fee16ec00e80151f36248c686403f9ff217cc002803f1ffa142c7fb809302de00cc0928139023204be097812107a904e69f3817300bd04be7fc880710021f9c3db81430eaa06245f68fe0823305bc2ff86fd0232248c181812e82331bf42ff8d0d1f360464097c015003904960e88d6d095d04660ef830314b60f52049ccbd007f3fe42f980050e0a024c7fb87470216006401f8fd882171acc0b78dcd1275024e00285011fea024c15240c1a0161c9c06e8fe8810f3d341418fee804705847fd80dd0216008c0a384f5027e142c80285b902c60f9c58b80fd054e03ca011c1611ff6042c80480dd1fce181c21a80871fe217dc0c4808102321c6c96e813f09ea3ebc06084850a02400428b853f1862008c44584cb29fd03067fd950507ce03047dc902c82333fec085808101ba142c8029505023216e427a8faf039e0f9c2ff8fe71ff614140d290010a2e04f208ccffb200a54142dc81631c85042e01c80090eae13d409f80d7020f142ca82405597da015401c85110a0a17fc5828c9d086206f4211408782c23fec804844101ba3f9c248808709ea1d5c0a389c7020e05bc0858505200204844a4850b0a864012085c03303123fec80485f701121c6c96e8309118e40041f385012a0a40b2083c0dd00a6051c7d78fe70a221c6c96e8c4f0a2e141c8004087827e144409f85ff1ff603747f38491201210d422080390272021c7ab8053028e3ebc58f85170a0a4002043c4910c0e17dc23a834b10960aa445f80870c51027e01e80d8810f19fc03d404b80961d7c092404b813e1be40c290d9261a04ac02587af04a645940838313057604bc1c684b68097049404f818502321be40ad804b010e130402f828b02a1027e0f6914f013e19bc09281ad021507b68a784c1004106b61258179194a06b2043c7ad010d05a6255816883d71e4439185730ea6240c47e88f50b021a04387415380fa017a021cb5702a6010a0f4c6cd225e356a0d1c1a30115062e3448d6c820f1de40c54017820e005a0f3c057054107960ad82ee81cb056c07241b782b606da0b4c05702d102260448e76811b0fbc04641dd885e1d620ecc1df0aa1073e2ef827a83171e0c17c40178cc2005a0c0d1fd1ad9054e269800e825f0f6415b834482130bc437940ab839e) (ReplayFast.packedGroup 6 0x26c0348097001e457c45388e500d600a41d383bb15b220c490f402993e2025c034806b001e457c45288630052205c04e8ae90a622b82014c9f100d201ac0418ad9001e457c452883915ae00a48eb81611be2030a014c06900d6026c8a78f5d15d253cc0148043039a2b8a041c24503820054041820b0a562b8429b850f15d102760078d47295e0fdc6068ade81370244575406981222bac03483e7012d01a656e914f001e019c0348ae4812f453c90c409380562b6a048c5930126024404b83c503d22ba42c98f5c812f05440a940938b262b944f8859b23c207a436683d103c502362c980b30cea2b62042c15b010501b6288824c80d3132405f8579047e0322030cee505023822025c2831db9011e0238054809302f4088809b0055011e95a8058807f00fca45402ba29e01242138041001200ac0238e670082109c0664049884e0232020c02b00d201240158047084e010402580b10036092c1bb81af00862b0403086448097109c025802b008e0f440468ff88083003c0158047008201b42688e668097109c1a9824b0056012c1b1887b008501c603880d0809701a40154049805601a40158049010a109c04680470096399c299815b0106109c0468047024e025c021809d07a20dc4049409d8086020c0078cef17aa2eac52380c08097109c024815b005614cc1a9836306ba010c5b094d107820db40bc804b0ef60d3c0c99406812f0ddc7fc408580d201b4020c533008101a62998ae48093109c004802b008e02340668e66805701545748049084e328c007807727da2ea4015824b02f61e6c03680e726ea2e4c07f82d910fe01a40358ce11712025c1e8887b0352021402192f302762ec40fc8ba2812f01dc058801b07ba0ddc0628043075e2ec2034c15b248a0f441bb83551582010a022c045143a01a45754071a9ae01c204ac043002a30a456040478dfa011a049c2e11581021651d80972269020e00a895a80f30bf40374073862217c2038c321029e010a02bc0d107ba0f6c00f403b813201f40528a5c803f15bc00f8042806f024c30f8078804f009c0cf8037055a0d7c1228848806f056c125866901f1009e0b2807d004e0dac01d80850152453c04a805513460f9c02c8020804f009c0b04023801e033c0384015802a07040528132802b00540b08023006e09146b980b90ef207941d14037804600540b08073042a092c6a483a2804700540b083bb0046131200ac057002a028c099401580ae040c04e8037017600540f3839c806f027402b807d229e11ac01b809f07a20f6c1198083030a376a041c1031786020a04fc3d1006e027404f804306d6015c8a7814900aa029c1d187810f060af483f843f19b5029e02b8176813f0bac55c837f0676056204ec0570292040c1bb824b06e206dc021809d07a22ae43279231001902761bb83710496309c1e88057010705dc1ce405781c2167404f824500ae0ddc1dd836b00aa038404e81c525761e0c0418d4f057a016c66c850123fd020e01e80fa80af0eec95d8779048a1e0c04e812d239e015407f804300ae020c02c80d28107015c12289a8806f453c3d4808306e60df41bc819f006e09141dd80e1014e027427c80d50aa6155406540a780aa02e40cf804324620ac41cb8d4f0b3a032c07b8187014e2aca01bc08306f2067c021837d06e61ea48a780b70206035402a83db07a248c415881e9072e12b44368ac10d66003c03585ed01ae00dc50b8a15143a134c94740d7801e0574575804517560a3c64640d586f2010c1b987a907a20e745e184ac81071ea46b9816101ea01cc10a882901060152068cd390656010a064c65108b2229c4308482802709140e1858d03ee058405c80f100260352062c59b117a1b4c0a2404395aa010c00240ad81860582021d14f008501d683c93c31afd017611681408067030c062870d087a1c2481f8cf5015a00cc0718347019221a4229811d0242047c3ff905f00ea4234357805d1ef609c419689fb05c901760a382ff001e4ad402e80cf09ee01c2064c0c3018a1c3438492dd19ea10f41a383f105fe0abc15492b51f2a455c1f3805923fa0c5c17840c58e3610f4574800500aa453c95a81c68187018c00840c18c3e207a056c16f0e12044a044c74d0e960222023c137001d000e0018046805b000c01640438006010a055c0030345029e00181ca80bb000c02e409b800606aa045c0030115025e00180aa8127000c0c6408f800602b2007c003001d005e0018016811b000c0a5408780060f3203fc003036501ee001812880f3000c71f407780060b6a038c00301e5016600180d080ab000c03d405385e601d2001c00307ce029a01fc03f1c3901265d484cf005500fe3a48025961231f2005c00b020a00942648b768063107c003402387ce01f200fcdcf041d005618c829080071eb48a790fd01b6000a008c161004600fc00880150062007c8a78039090e0f9c0478cf905bd007e00a80310916121c06e86fd229e53346f4807700f2007c0dc804900aa014c2b1816d0a0e087a02ad003085a3f8a029c111084e1b9a024d16f1fde3fb428284350aba0442018c0150dfa00c402980fd002a1bf401880dd229e0122029c47908de3fb4285916e80931304077832f032e271c2378086806300e422380a900ee02d407281bb07120024028818100590056024801501fa)))) (q (q (ReplayFast.packedGroup 5 0x160008161000a0054021801b00ca00340008238801b1434978806d07ba0044015812b00262ba456d837102b6003402a83e7009219ec0118a6e8037038c0028015008600043228007003600640378013061206242c7802b0942031c7b49143202d007600c83030011005600080150622058200ac01f003a000c187837706d60de402a80152682008415b82b500ad00860098001005a0094004803f11be01145d881230e0a39b200fc01d05d6000402a8003061e0c441bb836b06f20f6c1ee906701c6004c00c8263100a211401780a122860adc15a801f0f160e041d883b3004214044f486a308961e4c02d8cd9046500be071800120ce098c00c8009007e33ec40281db24d900b601e86d928060c8c04c402183c207643a48112803b000420d4019800200ba004c001001100463ef80748013018414789cc800b0f44001c1610003002402180030002001400780130342004400e830305e6191400c8ac115661a1477c40198bfe004c0558055087a1aa453083550a161e8c15a815680230f44002c009008602b417d801d0002000c21e800500f60062002c011001202b4002875f06b1004600080030dfa0044002808103220152008c0010e3624a48bb8009000a01fc02a83c904960a8c0e44001806a000c01680010a221c6c0494001800600b4004804300c61d5c0088347005200040d8829b00421c34047892280030004019824b011500ce37e80090086018c008834705fa0bb401c94b9259e2fb40aa943900423b74779842f0af500b61d28adb06fa00aa014c2fb00f100863f48bd4801300240af8004802f008415380868017002c010400980120ddc0024009800600240198039087a001403d83e70a1606d401d815100bd00268a78003002628fc0208ada800b004c001c00301ba36ac0238004800700241a6804f00a2001400b914f00060de401640038012453c0028147087a00a427a83e70005005e0258043001203c40318147000a01640bf85d5023601b400e920507ce0c1400b80891eed01660a3804b0086191407580588097010c00480f1069a051c288800500a2013c02c83d1229e007418182f3009600b43ef8bc280b302b417e827e8097012c5604029805200d414e80ac806b20a40278051001207542c7803500ee00241b883770342092c414804f012900d6414804f00a207540984029805220a4027805103aa00241a980b080530a341a9802907121514028804f03aa006c17d804322ca28fc1a9817c80530d4c01a83e7062e02d406c91fd010a00cc3af805501962fbc03886f513460f0402c89230085004e8a78ae500d201ac014914f0122004c91d402980ce) (ReplayFast.packedGroup 3 0x3e009800f00230ddc021400f8002004c8b9800f003a00141e883db0b1e00545608ab91352004401b807d02a2023411a8e9c803b000400e8160800f0014003828f1581007600e83dd003e0de41bb802b07ce2dec506853724a22dda00fc3d1002f005c021401d80260df41f38092802f005c002828f00322b0400dc5110019005e002800100621444003400b887e143400b800a802b0bcc0574011800a3eac1818ef8800f0014000800706060bcc6fe400d800a0c140294005802a010c00080050a221074014800d054605bc0098303003100360008015000a1074354851100860f6c02e81a70026007419282b500e5)) (q (ReplayFast.packedGroup 2 0x6c003400b87ba0f6c1e8804306ee0dac83f8043001614148ff850b0b8e4a4a005c01d000a00040058328801f000470e8cfb23a2200c467880511ae010c002800f063a00fc0128011157a0132008c001004a38742588018801f00640808008801b004c008801d001e1444009816902b60014006815103fd) (q (ReplayFast.packedGroup 1 0xf4400e80050002009c03e80f7046e0ca2000c00100160f4400c8cfb001e1444004820d0201003e02183d1001600bc0b2800e80170f4400c800b000f) (ReplayFast.packedGroup 0 0xc00683d100020de400b400187a20064003804307b6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33019 : (runProg 6 (evenMask 217) (s33019,get4 s33019 0) p33019).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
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
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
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
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6465 := (m.poolC false [27, 39] [30] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6637 := (m.poolC false [39, 45] [30] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6641 := (m.poolC false [39, 51] [30] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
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
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h22 h44 h82 h84 h86 h88 h96 h98 h104 h106 h108 h116 h118
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u34 := (R u98 Z1712 98)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s33019 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3489,(R Z7676 u118 118),(R u1 Z3 1)⟩,⟨Z716,(R Z4935 u84 84),Z716,Z716⟩,⟨Z1785,Z5765,Z1785,Z1785⟩,⟨Z2594,Z6737,Z2594,Z2594⟩⟩,⟨⟨Z176,Z3704,Z176,Z176⟩,⟨(R u18 Z973 18),(R (R Z5080 u22 22) u86 86),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨Z1948,Z5890,Z1948,Z1948⟩,⟨Z2860,(R Z6894 u104 104),Z2860,Z2860⟩⟩,⟨⟨Z349,Z3875,Z349,Z349⟩,⟨Z1304,(R Z5268 u84 84),Z1304,Z1304⟩,⟨(R u106 (R u98 Z2167 98) 106),Z6168,(R u106 (R u98 Z2167 98) 106),(R u106 (R u98 Z2167 98) 106)⟩,⟨(R u44 Z3079 44),Z7110,(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4781 u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1447,(R (R Z5384 u22 22) u86 86),Z1447,Z1447⟩,⟨(R Z2371 u42 42),(R Z6576 u104 104),(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R u127 Z3253 127),Z7426,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3542,(R (R Z7715 u104 104) u116 116),(R u65 Z29 65)⟩,⟨(R u79 Z743 79),Z4973,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1814 u97 97),Z5788,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨Z2666,Z6782,Z2666,Z2666⟩⟩,⟨⟨(R u1 Z213 1),Z3749,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1071 u86 86),Z5153,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2019,Z6008,Z2019,Z2019⟩,⟨Z2935,Z6967,Z2935,Z2935⟩⟩,⟨⟨(R u1 Z415 1),(R (R (R Z4191 u22 22) u84 84) u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1335 u82 82),(R Z5288 u84 84),(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨(R Z2238 u108 108),Z6308,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3124,(R Z7145 u104 104),Z3124,Z3124⟩⟩,⟨⟨Z605,Z4818,Z605,Z605⟩,⟨(R Z1496 u95 95),(R (R Z5409 u22 22) u86 86),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2394,(R Z6619 u116 116),Z2394,Z2394⟩,⟨(R u127 Z3293 127),(R Z7576 u118 118),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨Z88,Z3596,(R Z7796 u118 118),Z88⟩,⟨(R u79 Z785 79),Z5025,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1871,Z5813,Z1871,Z1871⟩,⟨(R u113 Z2738 113),Z6825,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z268 u22 22),Z3794,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u96 (R u88 Z1217 88) 96),Z5184,(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨Z2041,(R Z6075 u104 104),Z2041,Z2041⟩,⟨(R Z2989 u42 42),Z6991,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z480,(R (R Z4310 u22 22) u86 86),Z480,Z480⟩,⟨Z1376,(R (R Z5318 u22 22) u86 86),Z1376,Z1376⟩,⟨Z2295,Z6428,Z2295,Z2295⟩,⟨Z3186,Z7321,Z3186,Z3186⟩⟩,⟨⟨(R u79 Z647 79),Z4875,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u96 Z1538 96),Z5548,(R u96 Z1538 96),(R u96 Z1538 96)⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z6651 u104 104),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3342,(R Z7612 u104 104),Z3342,Z3342⟩⟩⟩,⟨⟨⟨Z139,Z3672,(R Z7842 u118 118),Z139⟩,⟨(R u18 (R Z888 u17 17) 18),Z5052,(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨(R Z1918 u97 97),Z5855,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u63 Z2808 63),Z6862,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u15 Z302 15),Z3831,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1282,(R (R (R Z5202 u22 22) u84 84) u86 86),Z1282,Z1282⟩,⟨Z2095,Z6127,Z2095,Z2095⟩,⟨(R u63 Z3025 63),Z7057,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z502,Z4742,Z502,Z502⟩,⟨Z1408,(R (R Z5348 u22 22) u86 86),Z1408,Z1408⟩,⟨Z2344,(R Z6487 u118 118),Z2344,Z2344⟩,⟨(R Z3224 u118 118),Z7347,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z691,Z4902,Z691,Z691⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5622,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2529 113),(R (R Z6703 u116 116) u118 118),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3413,(R Z7653 u104 104),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3496,(R (R Z7685 u116 116) u118 118),(R u1 Z8 1)⟩,⟨Z720,(R (R Z4939 u22 22) u86 86),Z720,Z720⟩,⟨Z1789,Z5775,Z1789,Z1789⟩,⟨(R u49 Z2598 49),(R Z6745 u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨Z185,Z3727,Z185,Z185⟩,⟨Z980,(R (R Z5085 u22 22) u86 86),Z980,Z980⟩,⟨Z1959,Z5960,Z1959,Z1959⟩,⟨(R Z2882 u24 24),(R Z6899 u118 118),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R Z377 u24 24),Z3881,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R u18 Z1308 18),(R Z5273 u84 84),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨(R u106 Z2172 106),Z6252,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u44 Z3087 44),(R Z7116 u118 118),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨Z565,(R (R Z4785 u22 22) u86 86),Z565,Z565⟩,⟨Z1470,(R (R Z5388 u22 22) u86 86),Z1470,Z1470⟩,⟨(R u106 Z2379 106),Z6588,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R u127 Z3258 127),(R Z7461 u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3560,(R Z7727 u116 116),(R u1 Z36 1)⟩,⟨(R u79 Z748 79),Z4977,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u44 Z1823 44),Z5794,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2670,(R Z6791 u118 118),Z2670,Z2670⟩⟩,⟨⟨(R u65 Z227 65),Z3760,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1129,Z5159,Z1129,Z1129⟩,⟨(R Z2028 u104 104),(R Z6020 u116 116),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2947 113),(R Z6975 u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4254 u22 22) u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1339 u82 82),(R Z5300 u84 84),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R u44 Z2248 44),(R Z6324 u104 104),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u127 Z3151 127),(R (R Z7155 u104 104) u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z614 u108 108),Z4859,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1506,(R (R Z5413 u22 22) u86 86),Z1506,Z1506⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6627,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 (R u96 Z3297 96) 127),(R Z7585 u116 116),(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3620,(R Z7805 u116 116),(R u1 Z103 1)⟩,⟨(R u79 Z789 79),Z5032,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1893,Z5823,Z1893,Z1893⟩,⟨(R u113 Z2745 113),Z6831,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z275,Z3800,Z275,Z275⟩,⟨Z1236,Z5188,Z1236,Z1236⟩,⟨Z2045,Z6087,Z2045,Z2045⟩,⟨(R u106 Z2997 106),(R (R Z7019 u104 104) u116 116),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R Z484 u42 42),Z4590,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R Z1388 u95 95),(R (R Z5327 u22 22) u86 86),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2313,(R Z6443 u118 118),Z2313,Z2313⟩,⟨Z3195,Z7332,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z658 79),Z4880,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1551 u86 86),Z5555,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z6663 u116 116),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3357,(R Z7617 u104 104),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z158,Z3686,Z158,Z158⟩,⟨Z927,(R (R (R Z5057 u22 22) u84 84) u86 86),Z927,Z927⟩,⟨(R Z1923 u97 97),Z5859,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u63 Z2826 63),(R (R Z6867 u104 104) u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z317 15),Z3843,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1287,(R (R (R Z5206 u22 22) u84 84) u86 86),Z1287,Z1287⟩,⟨(R Z2105 u42 42),Z6140,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3045 127),Z7070,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z512,Z4748,Z512,Z512⟩,⟨(R Z1416 u32 32),(R (R Z5359 u22 22) u86 86),(R Z1416 u32 32),(R Z1416 u32 32)⟩,⟨Z2350,Z6503,Z2350,Z2350⟩,⟨(R Z3228 u118 118),Z7352,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨Z702,Z4916,Z702,Z702⟩,⟨(R u98 Z1750 98),Z5671,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u113 Z2534 113),(R Z6711 u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3420,Z7659,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3517,Z7701,(R u65 Z19 65)⟩,⟨(R u15 Z728 15),(R (R Z4944 u22 22) u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1798,Z5779,Z1798,Z1798⟩,⟨(R u113 Z2634 113),Z6766,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R Z191 u84 84),Z3735,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z990,Z5106,Z990,Z990⟩,⟨Z1978,Z5984,Z1978,Z1978⟩,⟨(R (R (R Z2906 u104 104) u116 116) u118 118),Z6921,(R (R (R Z2906 u104 104) u116 116) u118 118),(R (R (R Z2906 u104 104) u116 116) u118 118)⟩⟩,⟨⟨(R u88 Z385 88),Z3886,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1318,(R Z5277 u84 84),Z1318,Z1318⟩,⟨(R u106 (R u98 Z2182 98) 106),Z6272,(R u106 (R u98 Z2182 98) 106),(R u106 (R u98 Z2182 98) 106)⟩,⟨Z3101,(R Z7121 u104 104),Z3101,Z3101⟩⟩,⟨⟨(R u44 Z581 44),(R (R Z4794 u22 22) u86 86),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1481,(R (R Z5394 u22 22) u86 86),Z1481,Z1481⟩,⟨(R u106 Z2385 106),(R Z6596 u118 118),(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R u63 Z3265 63),(R (R Z7472 u104 104) u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3577,(R Z7731 u116 116),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u79 Z755 79),Z5015,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u44 Z1827 44),Z5805,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2700,Z6809,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z238 65),Z3764,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u88 Z1158 88),Z5164,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2033,Z6027,Z2033,Z2033⟩,⟨Z2961,(R Z6980 u118 118),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4278 u22 22) u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1362,(R Z5306 u84 84),Z1362,Z1362⟩,⟨(R u44 Z2252 44),(R Z6340 u116 116),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u127 Z3162 127),(R Z7168 u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z618,Z4865,Z618,Z618⟩,⟨(R (R Z1521 u22 22) u32 32),(R (R Z5417 u22 22) u86 86),(R (R Z1521 u22 22) u32 32),(R (R Z1521 u22 22) u32 32)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6637 u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3317,Z7599,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3647,(R (R Z7820 u104 104) u116 116),(R u65 Z116 65)⟩,⟨(R u79 Z793 79),Z5043,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1899,Z5828,Z1899,Z1899⟩,⟨Z2767,(R Z6836 u116 116),Z2767,Z2767⟩⟩,⟨⟨Z288,Z3814,Z288,Z288⟩,⟨(R Z1260 u17 17),Z5192,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2049,(R Z6095 u118 118),Z2049,Z2049⟩,⟨(R u106 Z3007 106),(R Z7031 u116 116),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u106 Z489 106),Z4638,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R Z1393 u95 95),(R (R Z5332 u22 22) u86 86),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2321,Z6452,Z2321,Z2321⟩,⟨Z3199,Z7337,Z3199,Z3199⟩⟩,⟨⟨Z671,Z4891,Z671,Z671⟩,⟨(R u96 (R u88 Z1643 88) 96),Z5563,(R u96 (R u88 Z1643 88) 96),(R u96 (R u88 Z1643 88) 96)⟩,⟨(R u49 Z2514 49),Z6671,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3376,(R Z7628 u118 118),Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z162,Z3691,Z162,Z162⟩,⟨(R Z941 u17 17),(R Z5071 u84 84),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z1928,Z5864,Z1928,Z1928⟩,⟨(R u127 Z2841 127),Z6880,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z331 79),Z3854,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1292,(R Z5229 u84 84),Z1292,Z1292⟩,⟨(R u106 Z2110 106),Z6148,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3056 127),Z7096,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z530 15),Z4764,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u96 Z1426 96),(R (R Z5374 u22 22) u86 86),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2357,Z6520,Z2357,Z2357⟩,⟨(R u63 Z3236 63),(R (R Z7381 u104 104) u118 118),(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩,⟨⟨Z706,(R (R (R Z4921 u22 22) u84 84) u86 86),Z706,Z706⟩,⟨(R u106 (R u98 Z1756 98) 106),Z5756,(R u106 (R u98 Z1756 98) 106),(R u106 (R u98 Z1756 98) 106)⟩,⟨Z2541,Z6719,Z2541,Z2541⟩,⟨Z3456,(R Z7665 u118 118),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3536,(R Z7705 u104 104),(R u65 Z24 65)⟩,⟨(R u15 Z735 15),(R (R Z4949 u22 22) u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1809,Z5783,Z1809,Z1809⟩,⟨Z2652,Z6775,Z2652,Z2652⟩⟩,⟨⟨(R u1 Z200 1),Z3743,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1063,Z5148,Z1063,Z1063⟩,⟨Z2001,Z6000,Z2001,Z2001⟩,⟨(R u49 Z2920 49),(R Z6939 u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u88 Z396 88),(R (R Z4058 u22 22) u86 86),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1326,(R Z5282 u84 84),Z1326,Z1326⟩,⟨(R u44 Z2197 44),(R Z6287 u118 118),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R Z3120 u108 108),(R Z7126 u118 118),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z594,(R (R Z4798 u22 22) u86 86),Z594,Z594⟩,⟨Z1492,(R (R Z5405 u22 22) u86 86),Z1492,Z1492⟩,⟨Z2390,(R Z6604 u104 104),Z2390,Z2390⟩,⟨(R u63 Z3270 63),Z7569,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3589,(R (R Z7780 u104 104) u118 118),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u15 Z762 15),Z5019,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1837,Z5809,Z1837,Z1837⟩,⟨(R u49 Z2707 49),(R Z6816 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z251,Z3771,Z251,Z251⟩,⟨Z1167,Z5179,Z1167,Z1167⟩,⟨Z2037,Z6040,Z2037,Z2037⟩,⟨Z2978,Z6986,Z2978,Z2978⟩⟩,⟨⟨Z455,(R (R Z4298 u22 22) u86 86),Z455,Z455⟩,⟨Z1369,(R Z5310 u84 84),Z1369,Z1369⟩,⟨(R u44 Z2262 44),Z6416,(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨(R u127 Z3166 127),Z7295,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z632 15),Z4870,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u96 Z1527 96),Z5543,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u44 Z2465 44),(R (R Z6643 u104 104) u116 116),(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨Z3321,Z7606,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3663,(R (R (R Z7830 u104 104) u116 116) u118 118),(R u65 Z127 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5047,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1906,Z5835,Z1906,Z1906⟩,⟨(R Z2777 u22 22),(R Z6854 u118 118),(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R Z296 u86 86),Z3826,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1267,(R (R (R Z5196 u22 22) u84 84) u86 86),Z1267,Z1267⟩,⟨Z2053,Z6108,Z2053,Z2053⟩,⟨Z3013,(R Z7035 u116 116),Z3013,Z3013⟩⟩,⟨⟨Z497,Z4710,Z497,Z497⟩,⟨Z1398,(R (R Z5337 u22 22) u86 86),Z1398,Z1398⟩,⟨Z2338,(R Z6468 u104 104),Z2338,Z2338⟩,⟨Z3203,Z7342,Z3203,Z3203⟩⟩,⟨⟨Z685,Z4898,Z685,Z685⟩,⟨(R u96 (R u88 Z1647 88) 96),Z5580,(R u96 (R u88 Z1647 88) 96),(R u96 (R u88 Z1647 88) 96)⟩,⟨(R u49 (R Z2524 u17 17) 49),(R Z6695 u118 118),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3395,(R Z7636 u104 104),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z166,Z3697,Z166,Z166⟩,⟨(R Z966 u84 84),(R (R Z5075 u22 22) u86 86),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1938,Z5868,Z1938,Z1938⟩,⟨(R u127 Z2850 127),Z6888,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z341 79),Z3866,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1298,(R Z5237 u84 84),Z1298,Z1298⟩,⟨(R u106 Z2116 106),(R Z6160 u116 116),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3063 127),(R Z7105 u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4774 u84 84),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u96 Z1433 96),(R (R Z5379 u22 22) u86 86),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2364,Z6531,Z2364,Z2364⟩,⟨(R u127 Z3248 127),(R (R Z7395 u116 116) u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z711,(R Z4929 u84 84),Z711,Z711⟩,⟨Z1770,Z5760,Z1770,Z1770⟩,⟨(R u49 Z2546 49),Z6732,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3464,(R (R Z7670 u104 104) u116 116),Z3464,Z3464⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3491,(R Z7682 u116 116),(R u1 Z4 1)⟩,⟨Z717,(R Z4936 u84 84),Z717,Z717⟩,⟨Z1786,Z5766,Z1786,Z1786⟩,⟨(R u49 Z2595 49),Z6739,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨Z178,Z3706,Z178,Z178⟩,⟨(R u18 Z974 18),(R (R Z5082 u22 22) u86 86),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨(R Z1950 u34 34),Z5955,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2870,Z6895,Z2870,Z2870⟩⟩,⟨⟨Z353,Z3876,Z353,Z353⟩,⟨(R u18 Z1305 18),(R Z5269 u84 84),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨(R u106 Z2169 106),Z6236,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u44 Z3083 44),(R Z7111 u104 104),(R u44 Z3083 44),(R u44 Z3083 44)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4782 u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1452,(R (R Z5385 u22 22) u86 86),Z1452,Z1452⟩,⟨Z2372,Z6579,Z2372,Z2372⟩,⟨(R u127 Z3254 127),(R Z7427 u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3543,(R (R Z7716 u104 104) u118 118),(R u65 Z31 65)⟩,⟨(R u79 Z744 79),Z4974,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1815 u97 97),Z5790,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2667,Z6784,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z221 65),Z3756,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1072 u86 86),Z5154,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2024 u104 104),Z6015,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2940 113),Z6970,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4218 u84 84),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1336 u82 82),(R Z5289 u84 84),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨(R Z2240 u108 108),Z6316,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3127 63),(R Z7149 u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z608,Z4822,Z608,Z608⟩,⟨(R Z1497 u95 95),(R (R Z5410 u22 22) u86 86),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2398,(R Z6620 u116 116),Z2398,Z2398⟩,⟨(R u127 (R u96 Z3294 96) 127),Z7577,(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3601,(R Z7799 u104 104),(R u1 Z91 1)⟩,⟨(R u79 Z786 79),Z5026,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1873,Z5814,Z1873,Z1873⟩,⟨(R u113 Z2739 113),(R Z6826 u116 116),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z269,Z3795,Z269,Z269⟩,⟨(R u96 (R u88 Z1228 88) 96),Z5185,(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨Z2042,(R Z6076 u104 104),Z2042,Z2042⟩,⟨(R Z2990 u42 42),(R Z7002 u104 104),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R Z481 u42 42),Z4566,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1377,(R (R Z5319 u22 22) u86 86),Z1377,Z1377⟩,⟨Z2300,Z6435,Z2300,Z2300⟩,⟨Z3190,(R Z7325 u104 104),Z3190,Z3190⟩⟩,⟨⟨(R u79 Z648 79),Z4877,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u96 Z1539 96),Z5550,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z6652 u104 104),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨Z3345,(R Z7614 u104 104),Z3345,Z3345⟩⟩⟩,⟨⟨⟨Z141,Z3680,(R Z7850 u116 116),Z141⟩,⟨(R (R u18 (R Z889 u17 17) 18) u22 22),Z5053,(R (R u18 (R Z889 u17 17) 18) u22 22),(R (R u18 (R Z889 u17 17) 18) u22 22)⟩,⟨(R Z1919 u97 97),Z5856,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u63 Z2814 63),(R Z6863 u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z305 15),Z3832,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1283,(R (R (R Z5203 u22 22) u84 84) u86 86),Z1283,Z1283⟩,⟨Z2096,Z6128,Z2096,Z2096⟩,⟨(R u63 Z3035 63),(R Z7061 u104 104),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u106 Z503 106),Z4743,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1409,(R (R Z5349 u22 22) u86 86),Z1409,Z1409⟩,⟨Z2345,(R Z6488 u118 118),Z2345,Z2345⟩,⟨(R Z3225 u118 118),Z7349,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨Z693,(R (R Z4905 u22 22) u86 86),Z693,Z693⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5639,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2530 113),(R (R Z6704 u116 116) u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3415,Z7656,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3498,(R Z7686 u116 116),(R u1 Z9 1)⟩,⟨Z721,(R (R Z4940 u22 22) u86 86),Z721,Z721⟩,⟨Z1791,Z5776,Z1791,Z1791⟩,⟨(R u49 Z2610 49),(R Z6746 u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R Z188 u84 84),Z3729,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u18 Z984 18),(R (R Z5086 u22 22) u86 86),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨(R u98 Z1968 98),Z5968,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R Z2883 u24 24),Z6900,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R Z378 u24 24),Z3882,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1311,(R Z5274 u84 84),Z1311,Z1311⟩,⟨(R u106 (R u98 Z2179 98) 106),Z6260,(R u106 (R u98 Z2179 98) 106),(R u106 (R u98 Z2179 98) 106)⟩,⟨(R u44 Z3088 44),Z7117,(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨(R u44 Z569 44),(R (R Z4789 u22 22) u86 86),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1478,(R (R Z5389 u22 22) u86 86),Z1478,Z1478⟩,⟨(R u106 Z2380 106),(R Z6591 u116 116),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3260 127),Z7467,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3563,(R Z7728 u118 118),(R u1 Z37 1)⟩,⟨(R u79 Z750 79),Z4978,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1824,Z5802,Z1824,Z1824⟩,⟨Z2671,Z6792,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z232 65),Z3761,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1153 u24 24),Z5160,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2029,(R Z6023 u118 118),Z2029,Z2029⟩,⟨(R u113 Z2953 113),Z6976,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4258 u22 22) u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1340 u82 82),(R Z5301 u84 84),(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨(R u44 Z2249 44),Z6328,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u127 Z3152 127),(R (R Z7156 u104 104) u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z615 u108 108),Z4860,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1507,(R (R Z5414 u22 22) u86 86),Z1507,Z1507⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6628,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3298 127),(R Z7586 u118 118),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3642,(R Z7812 u116 116),(R u1 Z104 1)⟩,⟨(R u96 (R u79 Z790 79) 96),Z5033,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨Z1894,Z5824,Z1894,Z1894⟩,⟨(R Z2750 u118 118),(R Z6832 u104 104),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨Z277,Z3810,Z277,Z277⟩,⟨Z1241,Z5189,Z1241,Z1241⟩,⟨Z2046,Z6088,Z2046,Z2046⟩,⟨(R u106 Z3001 106),(R (R Z7020 u104 104) u118 118),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R Z485 u42 42),Z4606,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R Z1389 u95 95),(R (R Z5328 u22 22) u86 86),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2317,(R Z6444 u118 118),Z2317,Z2317⟩,⟨Z3196,Z7334,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z659 79),Z4881,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5556,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2509 49),(R Z6664 u116 116),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3359,(R Z7620 u116 116),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z159,Z3688,Z159,Z159⟩,⟨Z936,(R Z5063 u84 84),Z936,Z936⟩,⟨Z1924,Z5860,Z1924,Z1924⟩,⟨(R u127 Z2834 127),(R Z6868 u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z318 15),Z3847,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1288,(R (R (R Z5207 u22 22) u84 84) u86 86),Z1288,Z1288⟩,⟨(R Z2107 u42 42),(R Z6143 u104 104),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3049 127),Z7071,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4749,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u96 Z1421 96),(R (R Z5360 u22 22) u86 86),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2351,(R Z6507 u104 104),Z2351,Z2351⟩,⟨(R Z3229 u118 118),(R Z7377 u104 104),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨Z703,Z4917,Z703,Z703⟩,⟨(R u106 (R u98 Z1752 98) 106),Z5694,(R u106 (R u98 Z1752 98) 106),(R u106 (R u98 Z1752 98) 106)⟩,⟨(R u113 Z2536 113),(R Z6712 u118 118),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3434,(R Z7660 u104 104),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3521,(R Z7702 u116 116),(R u65 Z20 65)⟩,⟨(R u15 Z731 15),(R (R Z4946 u22 22) u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1799,Z5780,Z1799,Z1799⟩,⟨(R u113 Z2635 113),Z6767,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R Z192 u84 84),Z3739,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R (R Z1045 u17 17) u22 22),Z5110,(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨Z1983,Z5995,Z1983,Z1983⟩,⟨Z2912,(R Z6925 u104 104),Z2912,Z2912⟩⟩,⟨⟨Z390,(R (R Z3986 u22 22) u86 86),Z390,Z390⟩,⟨Z1320,(R Z5279 u84 84),Z1320,Z1320⟩,⟨(R (R u106 Z2185 106) u108 108),Z6280,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨Z3110,Z7122,Z3110,Z3110⟩⟩,⟨⟨(R u44 Z585 44),(R (R Z4795 u22 22) u86 86),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1482,(R (R Z5395 u22 22) u86 86),Z1482,Z1482⟩,⟨(R u106 Z2386 106),Z6599,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u63 Z3266 63),(R Z7473 u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3578,(R Z7732 u118 118),(R u18 (R u1 Z43 1) 18)⟩,⟨(R (R u79 Z757 79) u95 95),Z5016,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1828,Z5806,Z1828,Z1828⟩,⟨(R u49 Z2701 49),Z6810,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3765,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u88 Z1159 88),Z5168,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2034,Z6028,Z2034,Z2034⟩,⟨Z2965,Z6981,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4282 u22 22) u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1363,(R Z5307 u84 84),Z1363,Z1363⟩,⟨(R u44 Z2259 44),(R Z6343 u118 118),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨(R u127 Z3163 127),Z7169,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4866,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1522 u22 22) u32 32),Z5421,(R (R Z1522 u22 22) u32 32),(R (R Z1522 u22 22) u32 32)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6639 u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3318,(R Z7602 u116 116),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3649,(R (R Z7827 u104 104) u116 116),(R u65 Z117 65)⟩,⟨(R u96 (R u79 Z794 79) 96),Z5044,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1900,Z5832,Z1900,Z1900⟩,⟨Z2774,(R Z6837 u118 118),Z2774,Z2774⟩⟩,⟨⟨Z291,Z3816,Z291,Z291⟩,⟨Z1262,(R (R (R Z5193 u22 22) u84 84) u86 86),Z1262,Z1262⟩,⟨Z2050,(R Z6096 u118 118),Z2050,Z2050⟩,⟨(R u106 Z3008 106),(R Z7032 u118 118),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z491,Z4678,Z491,Z491⟩,⟨Z1394,(R (R Z5334 u22 22) u86 86),Z1394,Z1394⟩,⟨Z2326,Z6460,Z2326,Z2326⟩,⟨Z3200,Z7339,Z3200,Z3200⟩⟩,⟨⟨Z676,Z4892,Z676,Z676⟩,⟨(R u96 Z1644 96),Z5573,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u49 Z2515 49),Z6672,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3378,Z7629,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z163,Z3692,Z163,Z163⟩,⟨Z961,(R Z5072 u84 84),Z961,Z961⟩,⟨Z1932,Z5865,Z1932,Z1932⟩,⟨(R u127 Z2846 127),(R (R Z6881 u116 116) u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z334 79),Z3858,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u18 Z1293 18),(R Z5231 u84 84),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨(R u106 Z2112 106),Z6155,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u127 Z3057 127),Z7098,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4767,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u96 Z1427 96),(R (R Z5376 u22 22) u86 86),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2358,(R Z6523 u116 116),Z2358,Z2358⟩,⟨(R u63 Z3238 63),(R Z7382 u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z708,(R Z4923 u84 84),Z708,Z708⟩,⟨(R u106 (R u98 Z1758 98) 106),Z5757,(R u106 (R u98 Z1758 98) 106),(R u106 (R u98 Z1758 98) 106)⟩,⟨(R u49 Z2542 49),Z6720,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3458,Z7666,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3538,(R Z7709 u116 116),(R u65 Z25 65)⟩,⟨(R u15 Z737 15),(R (R Z4950 u22 22) u86 86),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1810,Z5784,Z1810,Z1810⟩,⟨Z2656,(R Z6776 u116 116),Z2656,Z2656⟩⟩,⟨⟨(R u1 Z201 1),Z3745,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1065,Z5149,Z1065,Z1065⟩,⟨Z2002,(R Z6003 u104 104),Z2002,Z2002⟩,⟨(R u49 Z2921 49),Z6959,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z4126 u22 22) u86 86),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1327,(R Z5283 u84 84),Z1327,Z1327⟩,⟨(R u44 Z2198 44),(R Z6288 u118 118),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R (R Z3121 u108 108) u116 116),Z7127,(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨Z599,Z4813,Z599,Z599⟩,⟨Z1493,(R (R Z5406 u22 22) u86 86),Z1493,Z1493⟩,⟨(R u106 Z2391 106),Z6608,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u63 Z3272 63),(R Z7571 u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3591,(R Z7781 u104 104),(R u65 Z66 65)⟩,⟨(R u15 Z763 15),Z5020,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u44 Z1838 44),Z5810,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u49 Z2712 49),Z6817,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨Z256,Z3773,Z256,Z256⟩,⟨Z1174,Z5181,Z1174,Z1174⟩,⟨Z2038,Z6052,Z2038,Z2038⟩,⟨(R Z2986 u42 42),Z6988,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z459,(R (R Z4299 u22 22) u86 86),Z459,Z459⟩,⟨Z1370,(R Z5312 u84 84),Z1370,Z1370⟩,⟨(R u44 (R Z2263 u42 42) 44),Z6420,(R u44 (R Z2263 u42 42) 44),(R u44 (R Z2263 u42 42) 44)⟩,⟨Z3175,Z7296,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z634 15),Z4872,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u96 Z1529 96),Z5545,(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R u44 Z2466 44),(R (R Z6644 u104 104) u116 116),(R u44 Z2466 44),(R u44 Z2466 44)⟩,⟨Z3324,Z7608,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3665,(R (R Z7831 u104 104) u116 116),(R u65 Z128 65)⟩,⟨(R u18 Z878 18),Z5049,(R u18 Z878 18),(R u18 Z878 18)⟩,⟨Z1911,Z5836,Z1911,Z1911⟩,⟨(R Z2778 u22 22),Z6855,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R Z297 u86 86),Z3827,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1268,(R (R (R Z5198 u22 22) u84 84) u86 86),Z1268,Z1268⟩,⟨Z2055,Z6112,Z2055,Z2055⟩,⟨(R u63 Z3019 63),(R Z7036 u118 118),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u106 Z498 106),Z4714,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1402,(R (R Z5338 u22 22) u86 86),Z1402,Z1402⟩,⟨Z2339,Z6472,Z2339,Z2339⟩,⟨Z3210,Z7344,Z3210,Z3210⟩⟩,⟨⟨Z688,Z4899,Z688,Z688⟩,⟨(R u96 (R u88 Z1649 88) 96),Z5581,(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨(R u113 Z2525 113),(R Z6696 u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3397,(R Z7640 u116 116),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z167,Z3699,Z167,Z167⟩,⟨(R Z967 u84 84),(R (R Z5076 u22 22) u86 86),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1939,Z5869,Z1939,Z1939⟩,⟨(R u127 Z2852 127),Z6889,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z343 79),Z3868,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u18 Z1299 18),(R Z5238 u84 84),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨(R u106 Z2119 106),(R Z6163 u118 118),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨Z3068,Z7106,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z545 79),(R Z4775 u84 84),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1436,(R (R Z5380 u22 22) u86 86),Z1436,Z1436⟩,⟨Z2368,Z6532,Z2368,Z2368⟩,⟨(R u127 Z3249 127),(R Z7396 u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z712,(R Z4931 u84 84),Z712,Z712⟩,⟨Z1771,Z5762,Z1771,Z1771⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6733,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3465,(R (R Z7671 u104 104) u118 118),Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3493,(R Z7683 u118 118),(R u1 Z5 1)⟩,⟨Z718,(R (R Z4937 u22 22) u86 86),Z718,Z718⟩,⟨Z1787,Z5767,Z1787,Z1787⟩,⟨(R u49 Z2596 49),Z6740,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨Z180,Z3725,Z180,Z180⟩,⟨Z978,(R (R Z5083 u22 22) u86 86),Z978,Z978⟩,⟨(R u98 Z1955 98),Z5957,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨Z2871,Z6897,Z2871,Z2871⟩⟩,⟨⟨Z366,Z3879,Z366,Z366⟩,⟨(R u18 Z1306 18),(R Z5271 u84 84),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨(R u106 (R u98 Z2170 98) 106),Z6244,(R u106 (R u98 Z2170 98) 106),(R u106 (R u98 Z2170 98) 106)⟩,⟨(R u44 Z3085 44),Z7114,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4783 u84 84),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1465,(R (R Z5386 u22 22) u86 86),Z1465,Z1465⟩,⟨(R u106 Z2375 106),Z6580,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u127 Z3255 127),(R Z7431 u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3553,(R Z7717 u104 104),(R (R u65 Z34 65) u97 97)⟩,⟨(R u79 Z746 79),Z4975,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1817 u97 97),Z5792,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2668,Z6785,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z225 65),Z3758,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1074 u86 86),Z5155,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2025 u104 104),Z6016,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2943 113),Z6973,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4238 u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1337,(R Z5290 u84 84),Z1337,Z1337⟩,⟨Z2241,Z6319,Z2241,Z2241⟩,⟨(R u63 Z3128 63),Z7151,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z612,Z4823,Z612,Z612⟩,⟨(R Z1499 u95 95),(R (R Z5411 u22 22) u86 86),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2401,(R Z6623 u118 118),Z2401,Z2401⟩,⟨(R u127 Z3295 127),(R Z7581 u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3602,(R (R Z7800 u104 104) u116 116),(R u1 Z92 1)⟩,⟨(R u96 (R u79 Z787 79) 96),Z5027,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z1879,Z5815,Z1879,Z1879⟩,⟨(R u113 Z2743 113),Z6828,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z270 u22 22),Z3797,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z5186,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2043,Z6079,Z2043,Z2043⟩,⟨(R Z2991 u42 42),(R Z7016 u104 104),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R Z482 u42 42),Z4574,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1382,(R (R Z5323 u22 22) u86 86),Z1382,Z1382⟩,⟨Z2303,Z6436,Z2303,Z2303⟩,⟨Z3191,(R Z7330 u118 118),Z3191,Z3191⟩⟩,⟨⟨(R u79 Z656 79),Z4878,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u96 Z1542 96),Z5553,(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R Z2503 u108 108),Z6659,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3351,(R (R Z7615 u104 104) u116 116),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z146,Z3682,(R (R Z7852 u116 116) u118 118),Z146⟩,⟨Z917,Z5054,Z917,Z917⟩,⟨(R Z1920 u97 97),Z5857,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨(R u63 Z2815 63),(R Z6865 u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z308 15),Z3841,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1285,(R (R (R Z5204 u22 22) u84 84) u86 86),Z1285,Z1285⟩,⟨Z2102,Z6136,Z2102,Z2102⟩,⟨(R u63 Z3036 63),(R Z7065 u116 116),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u106 Z504 106),Z4745,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1410,(R (R Z5350 u22 22) u86 86),Z1410,Z1410⟩,⟨Z2347,Z6492,Z2347,Z2347⟩,⟨Z3226,(R Z7350 u116 116),Z3226,Z3226⟩⟩,⟨⟨Z694,Z4911,Z694,Z694⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5663,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2531 113),(R Z6707 u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3417,(R Z7657 u116 116),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3500,(R Z7687 u118 118),(R u1 Z12 1)⟩,⟨Z722,(R (R Z4942 u22 22) u86 86),Z722,Z722⟩,⟨Z1796,Z5777,Z1796,Z1796⟩,⟨(R u113 Z2632 113),Z6747,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z189,Z3732,Z189,Z189⟩,⟨(R u18 Z985 18),(R (R Z5087 u22 22) u86 86),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨(R (R Z1974 u104 104) u118 118),Z5972,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R Z2884 u24 24),Z6919,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R Z379 u24 24),Z3884,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1315,(R Z5275 u84 84),Z1315,Z1315⟩,⟨(R u106 (R u98 Z2180 98) 106),Z6264,(R u106 (R u98 Z2180 98) 106),(R u106 (R u98 Z2180 98) 106)⟩,⟨(R u44 Z3091 44),Z7119,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨Z579,(R (R Z4790 u22 22) u86 86),Z579,Z579⟩,⟨Z1479,(R (R Z5391 u22 22) u86 86),Z1479,Z1479⟩,⟨(R u106 Z2381 106),(R Z6592 u116 116),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 (R Z3263 u95 95) 127),(R Z7470 u104 104),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3572,Z7729,(R u18 (R u1 Z38 1) 18)⟩,⟨(R u79 Z751 79),Z5012,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1825,Z5803,Z1825,Z1825⟩,⟨Z2672,Z6806,Z2672,Z2672⟩⟩,⟨⟨(R u65 Z233 65),Z3762,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1154 u24 24),Z5161,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2031,(R Z6024 u118 118),Z2031,Z2031⟩,⟨(R u113 Z2956 113),Z6978,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4262 u22 22) u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1341,(R Z5302 u84 84),Z1341,Z1341⟩,⟨(R u44 Z2250 44),Z6336,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R u127 Z3153 127),(R Z7157 u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z616 u108 108),Z4863,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1510,(R (R Z5415 u22 22) u86 86),Z1510,Z1510⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6631 u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 (R u96 Z3299 96) 127),Z7587,(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩⟩,⟨⟨⟨Z113,Z3644,(R Z7816 u116 116),Z113⟩,⟨(R u79 Z791 79),Z5034,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1896,Z5825,Z1896,Z1896⟩,⟨Z2755,Z6833,Z2755,Z2755⟩⟩,⟨⟨Z282,Z3811,Z282,Z282⟩,⟨Z1242,Z5190,Z1242,Z1242⟩,⟨Z2047,(R Z6091 u116 116),Z2047,Z2047⟩,⟨(R u106 Z3003 106),(R Z7021 u104 104),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨Z486,Z4610,Z486,Z486⟩,⟨(R Z1390 u95 95),(R (R Z5330 u22 22) u86 86),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2318,Z6447,Z2318,Z2318⟩,⟨Z3197,Z7335,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z660 79),Z4882,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5558,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2510 49),(R Z6667 u118 118),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3372,Z7622,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z160,Z3689,Z160,Z160⟩,⟨Z937,(R Z5067 u84 84),Z937,Z937⟩,⟨Z1926,Z5862,Z1926,Z1926⟩,⟨(R u127 Z2837 127),(R Z6871 u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3848,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u18 Z1290 18),(R Z5225 u84 84),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R Z2108 u42 42),(R Z6144 u104 104),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3050 127),(R Z7075 u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4752 u22 22) u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1423,(R (R Z5361 u22 22) u86 86),Z1423,Z1423⟩,⟨Z2352,(R Z6508 u104 104),Z2352,Z2352⟩,⟨(R u63 Z3232 63),(R Z7379 u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z704,Z4919,Z704,Z704⟩,⟨(R u106 (R u98 Z1753 98) 106),Z5753,(R u106 (R u98 Z1753 98) 106),(R u106 (R u98 Z1753 98) 106)⟩,⟨(R u113 Z2538 113),Z6713,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3452,Z7663,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3524,(R Z7703 u118 118),(R u65 Z21 65)⟩,⟨(R u15 Z732 15),(R (R Z4947 u22 22) u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1800,Z5781,Z1800,Z1800⟩,⟨(R u113 Z2636 113),Z6768,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R Z193 u84 84),Z3741,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R (R Z1046 u17 17) u22 22),Z5111,(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨Z1989,Z5996,Z1989,Z1989⟩,⟨(R u49 Z2914 49),(R Z6929 u116 116),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u88 Z391 88),Z4018,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1321,(R Z5280 u84 84),Z1321,Z1321⟩,⟨Z2189,(R Z6283 u116 116),Z2189,Z2189⟩,⟨(R (R Z3118 u108 108) u116 116),Z7124,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨Z586,(R (R Z4796 u22 22) u86 86),Z586,Z586⟩,⟨Z1483,(R (R Z5396 u22 22) u86 86),Z1483,Z1483⟩,⟨(R u106 Z2387 106),Z6600,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u63 Z3267 63),(R Z7487 u116 116),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3579,(R Z7778 u104 104),(R u65 Z62 65)⟩,⟨(R u15 Z759 15),Z5017,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u44 Z1835 44),Z5807,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u49 Z2705 49),(R Z6811 u104 104),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨Z244,Z3767,Z244,Z244⟩,⟨(R u88 Z1161 88),Z5169,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2035,Z6031,Z2035,Z2035⟩,⟨Z2966,Z6983,Z2966,Z2966⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4290 u22 22) u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1364,(R Z5308 u84 84),Z1364,Z1364⟩,⟨(R u44 Z2260 44),(R Z6344 u118 118),(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨(R u127 Z3164 127),(R Z7171 u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4867,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1525 u22 22),Z5511,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6640 u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3319,Z7604,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3651,(R (R Z7828 u104 104) u118 118),(R u65 Z118 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z5045,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1901,Z5833,Z1901,Z1901⟩,⟨(R Z2775 u22 22),Z6838,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R Z294 u86 86),Z3817,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1264,(R (R (R Z5194 u22 22) u84 84) u86 86),Z1264,Z1264⟩,⟨Z2051,Z6099,Z2051,Z2051⟩,⟨(R u106 Z3010 106),Z7033,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u106 Z492 106),Z4686,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1396,(R (R Z5335 u22 22) u86 86),Z1396,Z1396⟩,⟨Z2329,Z6464,Z2329,Z2329⟩,⟨Z3201,(R Z7340 u116 116),Z3201,Z3201⟩⟩,⟨⟨Z682,Z4894,Z682,Z682⟩,⟨(R u96 Z1645 96),Z5574,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u49 Z2516 49),(R Z6691 u116 116),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3380,(R Z7631 u116 116),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z164,Z3694,Z164,Z164⟩,⟨(R Z964 u84 84),(R (R Z5073 u22 22) u86 86),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1933,Z5866,Z1933,Z1933⟩,⟨(R u127 Z2847 127),(R Z6882 u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z335 79),Z3860,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u18 Z1296 18),(R Z5232 u84 84),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨(R u106 Z2113 106),Z6156,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 Z3061 127),(R Z7100 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z539 79),(R (R (R Z4768 u22 22) u84 84) u86 86),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1430,(R (R Z5377 u22 22) u86 86),Z1430,Z1430⟩,⟨Z2362,(R Z6524 u116 116),Z2362,Z2362⟩,⟨(R u63 Z3241 63),(R Z7392 u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z709,(R Z4927 u84 84),Z709,Z709⟩,⟨(R u98 (R Z1761 u97 97) 98),Z5758,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R u49 Z2543 49),(R Z6724 u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3460,(R Z7667 u104 104),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3539,(R Z7712 u104 104),(R u65 Z26 65)⟩,⟨(R u15 Z741 15),(R (R Z4951 u22 22) u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1812 u97 97),Z5785,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2664,(R Z6777 u118 118),Z2664,Z2664⟩⟩,⟨⟨(R u1 Z207 1),Z3746,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1069,Z5151,Z1069,Z1069⟩,⟨Z2015,(R Z6004 u104 104),Z2015,Z2015⟩,⟨(R u49 Z2929 49),Z6960,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z406,(R (R Z4127 u22 22) u86 86),Z406,Z406⟩,⟨Z1330,(R Z5284 u84 84),Z1330,Z1330⟩,⟨(R Z2236 u108 108),Z6292,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R (R Z3122 u108 108) u116 116),(R Z7138 u104 104),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨Z602,Z4816,Z602,Z602⟩,⟨(R Z1494 u95 95),(R (R Z5407 u22 22) u86 86),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u106 Z2392 106),Z6615,(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨(R u127 Z3291 127),Z7574,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3593,(R (R Z7794 u116 116) u118 118),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u15 Z765 15),Z5021,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u98 Z1848 98),Z5811,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u49 Z2717 49),Z6818,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z260,Z3774,Z260,Z260⟩,⟨(R Z1181 u95 95),Z5182,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2039,Z6056,Z2039,Z2039⟩,⟨Z2987,(R Z6989 u116 116),Z2987,Z2987⟩⟩,⟨⟨Z460,(R (R Z4302 u22 22) u86 86),Z460,Z460⟩,⟨Z1371,(R (R Z5313 u22 22) u86 86),Z1371,Z1371⟩,⟨(R u44 (R Z2264 u42 42) 44),(R Z6423 u104 104),(R u44 (R Z2264 u42 42) 44),(R u44 (R Z2264 u42 42) 44)⟩,⟨Z3177,(R Z7300 u104 104),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z645 79),Z4873,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u96 Z1530 96),Z5546,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u44 Z2467 44),(R (R Z6647 u104 104) u118 118),(R u44 Z2467 44),(R u44 Z2467 44)⟩,⟨Z3325,(R Z7609 u116 116),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3666,(R (R Z7832 u104 104) u118 118),(R u65 Z129 65)⟩,⟨(R (R u18 (R Z886 u17 17) 18) u22 22),Z5050,(R (R u18 (R Z886 u17 17) 18) u22 22),(R (R u18 (R Z886 u17 17) 18) u22 22)⟩,⟨Z1912,Z5853,Z1912,Z1912⟩,⟨(R Z2779 u22 22),(R Z6856 u104 104),(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R Z298 u86 86),Z3829,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1274,(R (R (R Z5199 u22 22) u84 84) u86 86),Z1274,Z1274⟩,⟨Z2056,Z6120,Z2056,Z2056⟩,⟨(R u63 Z3023 63),Z7055,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u106 Z500 106),(R (R Z4735 u22 22) u86 86),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1403,(R (R Z5339 u22 22) u86 86),Z1403,Z1403⟩,⟨Z2342,Z6480,Z2342,Z2342⟩,⟨Z3216,Z7345,Z3216,Z3216⟩⟩,⟨⟨Z689,Z4900,Z689,Z689⟩,⟨(R u96 (R u88 Z1650 88) 96),Z5583,(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R u113 Z2526 113),Z6699,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3399,Z7642,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z172,Z3701,Z172,Z172⟩,⟨Z969,(R (R Z5078 u22 22) u86 86),Z969,Z969⟩,⟨Z1940,Z5870,Z1940,Z1940⟩,⟨Z2855,Z6890,Z2855,Z2855⟩⟩,⟨⟨(R u79 Z344 79),Z3873,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u18 Z1302 18),(R Z5248 u84 84),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2121,(R Z6164 u118 118),Z2121,Z2121⟩,⟨Z3071,Z7107,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z550 79),(R Z4776 u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u96 Z1439 96),(R (R Z5381 u22 22) u86 86),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R Z2369 u42 42),Z6572,(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R u127 Z3250 127),(R Z7397 u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z714,(R Z4932 u84 84),Z714,Z714⟩,⟨Z1773,Z5763,Z1773,Z1773⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6735,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3467,(R Z7672 u104 104),Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3495,Z7684,(R u1 Z7 1)⟩,⟨Z719,(R (R Z4938 u22 22) u86 86),Z719,Z719⟩,⟨Z1788,Z5774,Z1788,Z1788⟩,⟨(R u49 Z2597 49),(R Z6741 u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z182,Z3726,Z182,Z182⟩,⟨Z979,(R (R Z5084 u22 22) u86 86),Z979,Z979⟩,⟨(R u98 Z1957 98),Z5959,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R Z2881 u24 24),(R Z6898 u116 116),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R Z376 u24 24),Z3880,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1307,(R Z5272 u84 84),Z1307,Z1307⟩,⟨(R u106 (R u98 Z2171 98) 106),Z6248,(R u106 (R u98 Z2171 98) 106),(R u106 (R u98 Z2171 98) 106)⟩,⟨Z3086,(R Z7115 u116 116),Z3086,Z3086⟩⟩,⟨⟨Z562,(R (R Z4784 u22 22) u86 86),Z562,Z562⟩,⟨Z1469,(R (R Z5387 u22 22) u86 86),Z1469,Z1469⟩,⟨Z2378,Z6587,Z2378,Z2378⟩,⟨(R u127 Z3257 127),(R Z7441 u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨Z35,Z3557,(R Z7720 u116 116),Z35⟩,⟨(R u79 Z747 79),Z4976,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1818,Z5793,Z1818,Z1818⟩,⟨Z2669,(R Z6786 u104 104),Z2669,Z2669⟩⟩,⟨⟨(R u65 Z226 65),Z3759,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1075,Z5156,Z1075,Z1075⟩,⟨(R Z2027 u104 104),(R Z6019 u116 116),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2946 113),Z6974,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4250 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1338 u82 82),(R Z5299 u84 84),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R u44 Z2247 44),(R Z6323 u104 104),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u63 Z3140 63),(R Z7154 u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z613 u108 108),Z4829,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1500,(R (R Z5412 u22 22) u86 86),Z1500,Z1500⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6624 u118 118),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3296 127),Z7584,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3613,(R Z7802 u104 104),(R u1 Z101 1)⟩,⟨(R u79 Z788 79),Z5030,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1892,Z5816,Z1892,Z1892⟩,⟨(R u113 Z2744 113),Z6830,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z272 u22 22),Z3799,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1235,Z5187,Z1235,Z1235⟩,⟨Z2044,Z6080,Z2044,Z2044⟩,⟨(R u106 Z2994 106),(R Z7018 u104 104),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R Z483 u42 42),Z4582,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1383,(R (R Z5325 u22 22) u86 86),Z1383,Z1383⟩,⟨Z2304,(R Z6440 u116 116),Z2304,Z2304⟩,⟨Z3194,Z7331,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z657 79),Z4879,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1545,Z5554,Z1545,Z1545⟩,⟨(R Z2504 u104 104),Z6660,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3352,(R (R Z7616 u104 104) u118 118),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z147,Z3684,Z147,Z147⟩,⟨Z922,Z5056,Z922,Z922⟩,⟨(R Z1922 u97 97),Z5858,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R u63 Z2824 63),(R (R Z6866 u104 104) u116 116),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u15 Z309 15),Z3842,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1286,(R (R (R Z5205 u22 22) u84 84) u86 86),Z1286,Z1286⟩,⟨(R Z2104 u42 42),Z6139,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u63 Z3037 63),Z7067,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z506,Z4747,Z506,Z506⟩,⟨Z1414,(R (R Z5354 u22 22) u86 86),Z1414,Z1414⟩,⟨Z2348,Z6500,Z2348,Z2348⟩,⟨(R Z3227 u118 118),(R Z7351 u118 118),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨Z695,Z4912,Z695,Z695⟩,⟨(R u106 (R u98 Z1749 98) 106),Z5668,(R u106 (R u98 Z1749 98) 106),(R u106 (R u98 Z1749 98) 106)⟩,⟨(R u113 Z2533 113),(R Z6708 u116 116),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3418,(R Z7658 u118 118),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3505,(R Z7698 u104 104),(R (R u1 Z18 1) u17 17)⟩,⟨Z723,(R (R Z4943 u22 22) u86 86),Z723,Z723⟩,⟨Z1797,Z5778,Z1797,Z1797⟩,⟨(R u113 Z2633 113),Z6764,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3733,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u18 Z986 18),Z5105,(R u18 Z986 18),(R u18 Z986 18)⟩,⟨Z1977,Z5980,Z1977,Z1977⟩,⟨(R Z2885 u24 24),Z6920,(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u88 Z382 88),Z3885,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1317,(R Z5276 u84 84),Z1317,Z1317⟩,⟨(R u106 Z2181 106),(R Z6268 u104 104),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3093,Z7120,Z3093,Z3093⟩⟩,⟨⟨(R u44 Z580 44),(R (R Z4791 u22 22) u86 86),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1480,(R (R Z5393 u22 22) u86 86),Z1480,Z1480⟩,⟨Z2384,(R Z6595 u118 118),Z2384,Z2384⟩,⟨Z3264,(R (R Z7471 u104 104) u116 116),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3575,(R (R Z7730 u116 116) u118 118),(R u1 Z40 1)⟩,⟨(R u79 Z753 79),Z5013,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u44 Z1826 44),Z5804,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2673,Z6807,Z2673,Z2673⟩⟩,⟨⟨(R u65 Z237 65),Z3763,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u88 Z1156 88),Z5163,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2032,Z6025,Z2032,Z2032⟩,⟨(R u113 Z2958 113),(R Z6979 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4266 u22 22) u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1355,(R Z5303 u84 84),Z1355,Z1355⟩,⟨(R u44 Z2251 44),(R Z6339 u116 116),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R u127 Z3154 127),(R Z7167 u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z617 u108 108),Z4864,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1519,(R (R Z5416 u22 22) u86 86),Z1519,Z1519⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6632 u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 (R u96 Z3300 96) 127),(R Z7598 u104 104),(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3645,(R Z7817 u118 118),(R u65 Z115 65)⟩,⟨(R u96 (R u79 Z792 79) 96),Z5042,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1897,Z5826,Z1897,Z1897⟩,⟨Z2761,Z6835,Z2761,Z2761⟩⟩,⟨⟨Z284,Z3813,Z284,Z284⟩,⟨(R Z1259 u17 17),Z5191,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2048,(R Z6092 u116 116),Z2048,Z2048⟩,⟨(R u106 Z3005 106),(R Z7024 u116 116),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z488,Z4634,Z488,Z488⟩,⟨(R Z1392 u95 95),(R (R Z5331 u22 22) u86 86),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2319,Z6448,Z2319,Z2319⟩,⟨Z3198,(R Z7336 u104 104),Z3198,Z3198⟩⟩,⟨⟨Z669,Z4890,Z669,Z669⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5562,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2511 49),(R Z6668 u118 118),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3375,(R Z7627 u116 116),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z161,Z3690,Z161,Z161⟩,⟨(R Z940 u17 17),(R Z5069 u84 84),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z1927,Z5863,Z1927,Z1927⟩,⟨(R u127 Z2840 127),(R Z6878 u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3849,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1291,(R Z5226 u84 84),Z1291,Z1291⟩,⟨Z2109,Z6147,Z2109,Z2109⟩,⟨(R u127 Z3051 127),Z7081,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4763,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1424,(R (R Z5373 u22 22) u86 86),Z1424,Z1424⟩,⟨Z2356,Z6519,Z2356,Z2356⟩,⟨(R u63 Z3234 63),(R (R Z7380 u104 104) u116 116),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z705,Z4920,Z705,Z705⟩,⟨(R u106 (R u98 Z1755 98) 106),Z5755,(R u106 (R u98 Z1755 98) 106),(R u106 (R u98 Z1755 98) 106)⟩,⟨(R u113 (R Z2540 u97 97) 113),Z6715,(R u113 (R Z2540 u97 97) 113),(R u113 (R Z2540 u97 97) 113)⟩,⟨Z3455,(R Z7664 u116 116),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3525,Z7704,(R u65 Z22 65)⟩,⟨(R u15 Z734 15),(R (R Z4948 u22 22) u86 86),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1808,Z5782,Z1808,Z1808⟩,⟨(R Z2645 u116 116),(R Z6772 u104 104),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨Z194,Z3742,Z194,Z194⟩,⟨(R (R Z1048 u17 17) u22 22),Z5128,(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨Z1990,Z5999,Z1990,Z1990⟩,⟨(R u49 Z2917 49),Z6934,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u88 Z393 88),Z4034,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1324,(R Z5281 u84 84),Z1324,Z1324⟩,⟨(R u44 Z2191 44),(R Z6284 u116 116),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R Z3119 u116 116),(R Z7125 u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z593,(R (R Z4797 u22 22) u86 86),Z593,Z593⟩,⟨Z1490,(R (R Z5404 u22 22) u86 86),Z1490,Z1490⟩,⟨Z2389,(R Z6603 u104 104),Z2389,Z2389⟩,⟨(R u63 Z3269 63),Z7567,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3585,(R (R Z7779 u104 104) u116 116),(R u65 Z63 65)⟩,⟨(R u15 Z760 15),Z5018,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u44 Z1836 44),Z5808,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u49 Z2706 49),(R Z6815 u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z247,Z3769,Z247,Z247⟩,⟨(R u88 Z1162 88),Z5178,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2036,Z6032,Z2036,Z2036⟩,⟨Z2969,(R Z6985 u104 104),Z2969,Z2969⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4294 u22 22) u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1366,(R Z5309 u84 84),Z1366,Z1366⟩,⟨(R u44 Z2261 44),Z6404,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u127 Z3165 127),(R Z7172 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4868,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R (R Z1526 u22 22) u32 32),Z5522,(R (R Z1526 u22 22) u32 32),(R (R Z1526 u22 22) u32 32)⟩,⟨Z2454,(R (R Z6641 u104 104) u116 116),Z2454,Z2454⟩,⟨Z3320,(R Z7605 u104 104),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3661,(R Z7829 u104 104),(R u65 Z126 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z5046,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1905,Z5834,Z1905,Z1905⟩,⟨(R Z2776 u22 22),Z6848,(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨Z295,Z3823,Z295,Z295⟩,⟨Z1265,(R (R (R Z5195 u22 22) u84 84) u86 86),Z1265,Z1265⟩,⟨Z2052,Z6100,Z2052,Z2052⟩,⟨(R u106 Z3011 106),(R (R Z7034 u116 116) u118 118),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨Z496,Z4694,Z496,Z496⟩,⟨Z1397,(R (R Z5336 u22 22) u86 86),Z1397,Z1397⟩,⟨Z2330,(R Z6465 u104 104),Z2330,Z2330⟩,⟨Z3202,(R Z7341 u118 118),Z3202,Z3202⟩⟩,⟨⟨Z683,Z4897,Z683,Z683⟩,⟨(R u96 (R u88 Z1646 88) 96),Z5577,(R u96 (R u88 Z1646 88) 96),(R u96 (R u88 Z1646 88) 96)⟩,⟨(R u49 Z2518 49),(R Z6692 u116 116),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3392,(R Z7632 u118 118),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z165,Z3696,Z165,Z165⟩,⟨(R Z965 u84 84),(R (R Z5074 u22 22) u86 86),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1934,Z5867,Z1934,Z1934⟩,⟨(R u127 Z2849 127),(R Z6883 u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z340 79),Z3861,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u18 Z1297 18),(R Z5234 u84 84),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R u106 Z2115 106),(R Z6159 u116 116),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3062 127),(R Z7104 u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4770 u84 84),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u96 Z1432 96),(R (R Z5378 u22 22) u86 86),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2363,(R Z6527 u118 118),Z2363,Z2363⟩,⟨(R u63 Z3247 63),Z7394,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z710,(R Z4928 u84 84),Z710,Z710⟩,⟨Z1765,Z5759,Z1765,Z1765⟩,⟨(R u49 (R u18 Z2545 18) 49),(R Z6728 u116 116),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3463,(R Z7669 u104 104),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3540,(R Z7714 u104 104),(R u65 Z28 65)⟩,⟨(R u79 Z742 79),Z4969,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1813 u97 97),Z5786,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨Z2665,Z6778,Z2665,Z2665⟩⟩,⟨⟨(R u1 Z211 1),Z3747,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z1070 u86 86),Z5152,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2016,Z6007,Z2016,Z2016⟩,⟨(R u49 Z2932 49),(R Z6964 u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4190 u22 22) u84 84) u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1333,(R Z5286 u84 84),Z1333,Z1333⟩,⟨(R Z2237 u108 108),Z6304,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R (R Z3123 u108 108) u116 116),Z7144,(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨Z603,Z4817,Z603,Z603⟩,⟨(R Z1495 u95 95),(R (R Z5408 u22 22) u86 86),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u106 Z2393 106),Z6616,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u127 Z3292 127),(R Z7575 u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3595,(R Z7795 u116 116),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u15 Z767 15),Z5023,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),Z5812,(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,⟨(R u49 Z2719 49),(R Z6822 u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z262,Z3793,Z262,Z262⟩,⟨(R u96 (R u88 Z1216 88) 96),Z5183,(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨Z2040,Z6068,Z2040,Z2040⟩,⟨(R Z2988 u42 42),(R Z6990 u118 118),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨Z471,(R (R Z4306 u22 22) u86 86),Z471,Z471⟩,⟨Z1375,(R (R Z5317 u22 22) u86 86),Z1375,Z1375⟩,⟨(R u44 (R Z2266 u42 42) 44),(R Z6424 u104 104),(R u44 (R Z2266 u42 42) 44),(R u44 (R Z2266 u42 42) 44)⟩,⟨Z3182,Z7320,Z3182,Z3182⟩⟩,⟨⟨(R u79 Z646 79),Z4874,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1536,Z5547,Z1536,Z1536⟩,⟨Z2478,(R (R Z6648 u104 104) u118 118),Z2478,Z2478⟩,⟨Z3327,Z7611,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3670,(R Z7841 u116 116),(R u65 Z130 65)⟩,⟨(R (R u18 (R Z887 u17 17) 18) u22 22),Z5051,(R (R u18 (R Z887 u17 17) 18) u22 22),(R (R u18 (R Z887 u17 17) 18) u22 22)⟩,⟨Z1917,Z5854,Z1917,Z1917⟩,⟨Z2806,(R Z6861 u118 118),Z2806,Z2806⟩⟩,⟨⟨(R Z299 u86 86),Z3830,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1280,(R (R (R Z5200 u22 22) u84 84) u86 86),Z1280,Z1280⟩,⟨Z2083,Z6124,Z2083,Z2083⟩,⟨(R u63 Z3024 63),Z7056,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u106 Z501 106),Z4737,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1404,(R (R Z5342 u22 22) u86 86),Z1404,Z1404⟩,⟨Z2343,(R Z6484 u116 116),Z2343,Z2343⟩,⟨Z3222,(R Z7346 u104 104),Z3222,Z3222⟩⟩,⟨⟨Z690,Z4901,Z690,Z690⟩,⟨(R u96 (R Z1655 u95 95) 96),Z5621,(R u96 (R Z1655 u95 95) 96),(R u96 (R Z1655 u95 95) 96)⟩,⟨(R u113 Z2527 113),Z6700,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3412,Z7652,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z174,Z3703,Z174,Z174⟩,⟨(R u18 Z972 18),(R (R Z5079 u22 22) u86 86),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z1944,Z5871,Z1944,Z1944⟩,⟨Z2859,Z6892,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z346 79),Z3874,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u18 Z1303 18),(R Z5249 u84 84),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R Z2135 u97 97),Z6167,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3075,Z7109,Z3075,Z3075⟩⟩,⟨⟨(R u79 Z551 79),(R Z4780 u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1444 u84 84),(R (R Z5382 u22 22) u86 86),(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R Z2370 u42 42),(R Z6575 u104 104),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R u127 Z3251 127),Z7422,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z715,(R Z4933 u84 84),Z715,Z715⟩,⟨Z1782,Z5764,Z1782,Z1782⟩,⟨(R u113 (R u98 Z2575 98) 113),Z6736,(R u113 (R u98 Z2575 98) 113),(R u113 (R u98 Z2575 98) 113)⟩,⟨Z3488,(R Z7675 u116 116),Z3488,Z3488⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33019 ok33019)
