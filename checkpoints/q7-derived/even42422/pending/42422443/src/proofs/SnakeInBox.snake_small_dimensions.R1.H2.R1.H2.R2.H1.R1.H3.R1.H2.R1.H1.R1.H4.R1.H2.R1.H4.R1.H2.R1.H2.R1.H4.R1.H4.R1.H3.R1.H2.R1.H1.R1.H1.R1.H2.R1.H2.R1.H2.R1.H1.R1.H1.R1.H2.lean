import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s29167 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293521) (lf 57349) (lf 57349)) (node (lf 4362346513) (lf 95661001654296) (lf 4362346513) (lf 4362346513)) (node (lf 42336231399437) (lf 1080966172667117626) (lf 42336231399437) (lf 42336231399437)) (node (lf 1925227) (lf 8707773006888699510796) (lf 1925227) (lf 1925227))) (node (node (lf 92368641532036) (lf 3539327) (lf 92368641532036) (lf 92368641532036)) (node (lf 15906349197) (lf 981870486713958428) (lf 15906349197) (lf 15906349197)) (node (lf 133605092925651) (lf 981902372551442508) (lf 133605092925651) (lf 133605092925651)) (node (lf 7718199347) (lf 108863597101106) (lf 7718199347) (lf 7718199347))) (node (node (lf 936836693155233932) (lf 1080963977066709046) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 101717107957927) (lf 8855274917277769089064) (lf 101717107957927) (lf 101717107957927)) (node (lf 104576584825608357357895706) (lf 12819251250) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153060609606910172) (lf 8560226090190170095654) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 12550627467) (lf 756683906530738192) (lf 12550627467) (lf 12550627467)) (node (lf 138551150198940) (lf 102258876825652) (lf 138551150198940) (lf 138551150198940)) (node (lf 123709890896033) (lf 990907373118521426) (lf 123709890896033) (lf 123709890896033)) (node (lf 3375389) (lf 8707800059272789360708) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1204363) (lf 3539291) (lf 1204363) (lf 1204363)) (node (lf 88859811084653856798556166) (lf 1080966172666970136) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 100949364644900102929465414) (lf 123151745384512) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 68727060930667) (lf 9933062164) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 7453250302387237781643) (lf 981874338628845584) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1071961176664260774) (lf 1008892084880932892) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 5704933445) (lf 9298239993616737894484) (lf 5704933445) (lf 5704933445)) (node (lf 2023667) (lf 12348981304) (lf 2023667) (lf 2023667))) (node (node (lf 7748434236364146507923) (lf 14227767331) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772813337) (lf 1008898681950797864) (lf 31339772813337) (lf 31339772813337)) (node (lf 53332555817037) (lf 13960208464) (lf 53332555817037) (lf 53332555817037)) (node (lf 2105583) (lf 8560226096787239862322) (lf 2105583) (lf 2105583))) (node (node (lf 103914386186381) (lf 927820693310439440) (lf 103914386186381) (lf 103914386186381)) (node (lf 1630403) (lf 13825065012) (lf 1630403) (lf 1630403)) (node (lf 1990887) (lf 114358336749576) (lf 1990887) (lf 1990887)) (node (lf 3178801) (lf 1044949470544724048) (lf 3178801) (lf 3178801)))) (node (node (node (lf 10000375941) (lf 3211625) (lf 10000375941) (lf 10000375941)) (node (lf 7046766631) (lf 117653516156952) (lf 7046766631) (lf 7046766631)) (node (lf 8781650092016033906830) (lf 1135030259721961536) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194343) (lf 882786898610257940) (lf 16175194343) (lf 16175194343))) (node (node (lf 702640716170477700) (lf 89620667072540) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1466419) (lf 1134992876326453276) (lf 1466419) (lf 1466419)) (node (lf 121510330785989) (lf 990866691188293640) (lf 121510330785989) (lf 121510330785989)) (node (lf 17181769912) (lf 127556637229126) (lf 17181769912) (lf 17181769912))) (node (node (lf 954848892909928580) (lf 117658683621452) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 94905178124558541550665770) (lf 954858784151732270) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 68725718556701) (lf 1044928579018416170) (lf 68725718556701) (lf 68725718556701)) (node (lf 8658067521) (lf 8117504242315940200504) (lf 8658067521) (lf 8658067521))) (node (node (lf 8117414157133615939724) (lf 1080943082922835984) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12027664488512300269574) (lf 1135023662652096564) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15906709733) (lf 8707529812508821061644) (lf 15906709733) (lf 15906709733)) (lf 3522875))) (node (node (node (lf 13355901063) (lf 3309941) (lf 13355901063) (lf 13355901063)) (node (lf 127555698237576) (lf 8043537106642709839900) (lf 127555698237576) (lf 127555698237576)) (node (lf 123709085573265) (lf 123159530176596) (lf 123709085573265) (lf 123709085573265)) (node (lf 132507192107241) (lf 108862791794726) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1140973577) (lf 11275624488) (lf 1140973577) (lf 1140973577)) (node (lf 33538661834773) (lf 783718698434543656) (lf 33538661834773) (lf 33538661834773)) (node (lf 999917328870719638) (lf 1044912086343999500) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 68727732084845) (lf 14764900444) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 3825410057) (lf 1135030262339436640) (lf 3825410057) (lf 3825410057)) (node (lf 9224227823600260169882) (lf 119858445107246) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1135030266232520860) (lf 909835982755938374) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3318163) (lf 8707773033276978577468) (lf 3318163) (lf 3318163))) (node (node (lf 1269903) (lf 8855446040869469945872) (lf 1269903) (lf 1269903)) (node (lf 99740291233316286277107722) (lf 1008906378532192310) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16577781927) (lf 7453313345080875483148) (lf 16577781927) (lf 16577781927)) (lf 3211591)))) (node (node (node (node (lf 155655) (lf 3277139) (lf 155655) (lf 155655)) (node (lf 15100813469) (lf 102258474123288) (lf 15100813469) (lf 15100813469)) (node (lf 51132727140421) (lf 8855446063959214129210) (lf 51132727140421) (lf 51132727140421)) (node (lf 7181262891) (lf 8707854071681992327180) (lf 7181262891) (lf 7181262891))) (node (node (lf 5033271307) (lf 756694357259911184) (lf 5033271307) (lf 5033271307)) (node (lf 129754989936780) (lf 100066027552796) (lf 129754989936780) (lf 129754989936780)) (node (lf 133604958691475) (lf 1080983764853276748) (lf 133604958691475) (lf 133604958691475)) (node (lf 16846315699) (lf 127555295051826) (lf 16846315699) (lf 16846315699))) (node (node (lf 3422724115) (lf 524323) (lf 3422724115) (lf 3422724115)) (node (lf 135802102669479) (lf 1008898681950699560) (lf 135802102669479) (lf 135802102669479)) (node (lf 138003542139083) (lf 12819333180) (lf 138003542139083) (lf 138003542139083)) (node (lf 1139548160517701820) (lf 7674647268860702900266) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1286173) (lf 783705503489703952) (lf 1286173) (lf 1286173)) (node (lf 516151) (lf 1008908577555300404) (lf 516151) (lf 516151)) (node (lf 9445746397716005126304) (lf 1062970465587028060) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3522845) (lf 8707854102468317904964) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1597587) (lf 3408225) (lf 1597587) (lf 1597587)) (node (lf 127005338443943) (lf 117653516058648) (lf 127005338443943) (lf 127005338443943)) (node (lf 114912858300615) (lf 981897974504865856) (lf 114912858300615) (lf 114912858300615)) (node (lf 13429788191944845590604) (lf 7231952420594004721684) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 42333143932933) (lf 100066497314840) (lf 42333143932933) (lf 42333143932933)) (node (lf 4362461225) (lf 113260167282716) (lf 4362461225) (lf 4362461225)) (node (lf 46734814781461) (lf 8855446079352376918102) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577880279) (lf 114361826410556) (lf 16577880279) (lf 16577880279))) (node (node (lf 46731190542357) (lf 14631067738) (lf 46731190542357) (lf 46731190542357)) (node (lf 35737953542185) (lf 8265096200508301541416) (lf 35737953542185) (lf 35737953542185)) (node (lf 51133398294557) (lf 14966997074) (lf 51133398294557) (lf 51133398294557)) (node (lf 2056431) (lf 7674692312553558081592) (lf 2056431) (lf 2056431))) (node (node (lf 103914654638229) (lf 1008885487811067920) (lf 103914654638229) (lf 103914654638229)) (node (lf 11953940565911115702338) (lf 15033172020) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1925315) (lf 9127755784) (lf 1925315) (lf 1925315)) (lf 3391797))) (node (node (node (lf 1105927) (lf 3342697) (lf 1105927) (lf 1105927)) (node (lf 3825541129) (lf 138546787221528) (lf 3825541129) (lf 3825541129)) (node (lf 44535523155985) (lf 14362001484) (lf 44535523155985) (lf 44535523155985)) (node (lf 16040943791) (lf 8560226080294565445652) (lf 16040943791) (lf 16040943791))) (node (node (lf 5301985295) (lf 10940022812) (lf 5301985295) (lf 5301985295)) (node (lf 102816619585683) (lf 8855392004271011168284) (lf 102816619585683) (lf 102816619585683)) (node (lf 120960574963908) (lf 12818939916) (lf 120960574963908) (lf 120960574963908)) (node (lf 8255135803) (lf 127556905664586) (lf 8255135803) (lf 8255135803))) (node (node (lf 5838675991) (lf 1080977171206242382) (lf 5838675991) (lf 5838675991)) (node (lf 103916399648923) (lf 819750793988456494) (lf 103916399648923) (lf 103916399648923)) (node (lf 139103322218715) (lf 1062950674377728056) (lf 139103322218715) (lf 139103322218715)) (node (lf 2105597) (lf 945857084602859576) (lf 2105597) (lf 2105597))) (node (node (lf 270351) (lf 117657408552976) (lf 270351) (lf 270351)) (node (lf 118211393151111) (lf 1135030259721961524) (lf 118211393151111) (lf 118211393151111)) (node (lf 1892455) (lf 97865930522636) (lf 1892455) (lf 1892455)) (lf 3408193))) (node (node (node (lf 13745036271621) (lf 3187075) (lf 13745036271621) (lf 13745036271621)) (node (lf 10994736881380117200906) (lf 783712100559470620) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 123159329751184) (lf 131955757547606) (lf 123159329751184) (lf 123159329751184)) (node (lf 132507057856721) (lf 127554489745446) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5435957257) (lf 1080956280485314600) (lf 5435957257) (lf 5435957257)) (node (lf 64325524332597) (lf 8855220874082240544808) (lf 64325524332597) (lf 64325524332597)) (node (lf 6510272597) (lf 12819005460) (lf 6510272597) (lf 6510272597)) (node (lf 68726792364093) (lf 6936777503711955402790) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1946378251) (lf 783705503086870544) (lf 1946378251) (lf 1946378251)) (node (lf 68723839311931) (lf 954858784151928878) (lf 68723839311931) (lf 68723839311931)) (node (lf 794719) (lf 1062958370959122502) (lf 794719) (lf 794719)) (node (lf 3211529) (lf 8707800054874742849596) (lf 3211529) (lf 3211529))) (node (node (lf 1564823) (lf 85767007469592) (lf 1564823) (lf 1564823)) (node (lf 129206509461643) (lf 102259682181178) (lf 129206509461643) (lf 129206509461643)) (node (lf 1621357445551800420) (lf 7674692288364302270476) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3162443)))) (node (node (node (node (lf 1106053) (lf 3211609) (lf 1106053) (lf 1106053)) (node (lf 352291) (lf 116553870114840) (lf 352291) (lf 352291)) (node (lf 51132727140365) (lf 14227767360) (lf 51132727140365) (lf 51132727140365)) (node (lf 15906726059) (lf 103364025614356) (lf 15906726059) (lf 15906726059))) (node (node (lf 9597722763) (lf 89619861864464) (lf 9597722763) (lf 9597722763)) (node (lf 7449468971) (lf 102265050841116) (lf 7449468971) (lf 7449468971)) (node (lf 133605361344659) (lf 1135039055815114828) (lf 133605361344659) (lf 133605361344659)) (node (lf 68727329300533) (lf 107764488110136) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 10403094675) (lf 113260637044800) (lf 10403094675) (lf 10403094675)) (node (lf 7010591510958326464662) (lf 113260972589096) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 120410684874907) (lf 13154115652) (lf 120410684874907) (lf 120410684874907)) (node (lf 1056879) (lf 7231970447087142141994) (lf 1056879) (lf 1056879))) (node (node (lf 85837127537679366701088780) (lf 7822203192758487072784) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1564847) (lf 5100798004) (lf 1564847) (lf 1564847)) (node (lf 942183) (lf 81372987424776) (lf 942183) (lf 942183)) (node (lf 3490079) (lf 8117504252211544850506) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1409359877) (lf 3514795) (lf 1409359877) (lf 1409359877)) (node (lf 6715398561535624495238) (lf 622616) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 114912858267791) (lf 1008922871206674496) (lf 114912858267791) (lf 114912858267791)) (node (lf 16980517101) (lf 828743703081713684) (lf 16980517101) (lf 16980517101))) (node (node (lf 9887797112474236461060) (lf 1597464) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 7583834159) (lf 123155772080156) (lf 7583834159) (lf 7583834159)) (node (lf 6241820693) (lf 1564767) (lf 6241820693) (lf 6241820693)) (node (lf 16577650871) (lf 12617416764) (lf 16577650871) (lf 16577650871))) (node (node (lf 83418980840614172431630340) (lf 16107462768) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11511025036863824265240) (lf 8265123222106065813544) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 53332555767885) (lf 15570821224) (lf 53332555767885) (lf 53332555767885)) (node (lf 2023647) (lf 7748515317645549535288) (lf 2023647) (lf 2023647))) (node (node (lf 121508719763613) (lf 819734302119346192) (lf 121508719763613) (lf 121508719763613)) (node (lf 125908377182341) (lf 117653516156980) (lf 125908377182341) (lf 125908377182341)) (node (lf 8929278100447367282850) (lf 7674674271766769500168) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3424567))) (node (node (node (lf 4765048839) (lf 3285391) (lf 4765048839) (lf 4765048839)) (node (lf 101716168335497) (lf 1080987063388209176) (lf 101716168335497) (lf 101716168335497)) (node (lf 62128917192781) (lf 16912449612) (lf 62128917192781) (lf 62128917192781)) (node (lf 8855513644349823500462) (lf 990873289667346452) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13892722831) (lf 981874339434151964) (lf 13892722831) (lf 13892722831)) (node (lf 837769598262853778) (lf 9298122869240100470812) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 990909030104334484) (lf 1004410478438940684) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16980598971) (lf 120960238452816) (lf 16980598971) (lf 16980598971))) (node (node (lf 12282159239) (lf 1080980469741125716) (lf 12282159239) (lf 12282159239)) (node (lf 102816351084699) (lf 8855274920576303972398) (lf 102816351084699) (lf 102816351084699)) (node (lf 139103053766813) (lf 1004413780731969604) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105569) (lf 7453367414664683094076) (lf 2105569) (lf 2105569))) (node (node (lf 778267) (lf 138548129792016) (lf 778267) (lf 778267)) (node (lf 1035945575395639430) (lf 100060658925622) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 6912794663) (lf 108861046964236) (lf 6912794663) (lf 6912794663)) (lf 3547567))) (node (node (node (lf 9740061028098481635332) (lf 3441021) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 12550758539) (lf 8264925057125391384604) (lf 12550758539) (lf 12550758539)) (node (lf 131956429430928) (lf 131956428636256) (lf 131956429430928) (lf 131956429430928)) (node (lf 1153054011731837160) (lf 103365502009386) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 114908697059465) (lf 102265520603188) (lf 114908697059465) (lf 114908697059465)) (node (lf 93091568025198314593337364) (lf 954855485616848936) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 189122443133012) (lf 945837291984273428) (lf 189122443133012) (lf 189122443133012)) (node (lf 114852675792886373586534460) (lf 8707691956389057855526) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 3959644171) (lf 79169937670160) (lf 3959644171) (lf 3959644171)) (node (lf 35738221977629) (lf 8855392014166615818286) (lf 35738221977629) (lf 35738221977629)) (node (lf 1843423) (lf 990902975072010314) (lf 1843423) (lf 1843423)) (node (lf 3326221) (lf 8707908141265799938108) (lf 3326221) (lf 3326221))) (node (node (lf 1318945) (lf 783718697226534936) (lf 1318945) (lf 1318945)) (node (lf 1053962173196812426) (lf 12482871354) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1621357445551800360) (lf 7674728317161321299980) (lf 1621357445551800360) (lf 1621357445551800360)) (lf 3391821)))) (node (node (node (node (lf 1597573) (lf 3359067) (lf 1597573) (lf 1597573)) (node (lf 1466531) (lf 12214255640) (lf 1466531) (lf 1466531)) (node (lf 59928551661581) (lf 16107044928) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846250155) (lf 114359142055956) (lf 16846250155) (lf 16846250155))) (node (node (lf 11476787339) (lf 927831143100301328) (lf 11476787339) (lf 11476787339)) (node (lf 96218744414351) (lf 9297996768450533867548) (lf 96218744414351) (lf 96218744414351)) (node (lf 8929206032956583854226) (lf 8855446074954330406990) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 13724904574675183108148) (lf 115461069619256) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 14161207443) (lf 138549404860480) (lf 14161207443) (lf 14161207443)) (node (lf 9076653868811560468630) (lf 123156577386536) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956933029609626) (lf 14966898758) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 974959) (lf 6936804531906789441586) (lf 974959) (lf 974959))) (node (node (lf 85837127663781805736230924) (lf 837748699420852240) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 581699) (lf 123151745286196) (lf 581699) (lf 581699)) (node (lf 1990885) (lf 97865662087176) (lf 1990885) (lf 1990885)) (node (lf 3326247) (lf 8707854105766852788298) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630683653) (lf 3260771) (lf 4630683653) (lf 4630683653)) (node (lf 8486322024707295297670) (lf 15033171992) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8781650092566125297862) (lf 1080981565829988416) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7584211023) (lf 7453367392674450538516) (lf 7584211023) (lf 7584211023))) (node (node (lf 86321394720901) (lf 117660831105048) (lf 86321394720901) (lf 86321394720901)) (node (lf 7583637521) (lf 963856087936237596) (lf 7583637521) (lf 7583637521)) (node (lf 64327672045637) (lf 12818907144) (lf 64327672045637) (lf 64327672045637)) (node (lf 140753999036600) (lf 129755526299716) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 85771907383428) (lf 113260637044812) (lf 85771907383428) (lf 85771907383428)) (node (lf 33539064487979) (lf 837765192095268910) (lf 33539064487979) (lf 33539064487979)) (node (lf 53332555702301) (lf 15839518828) (lf 53332555702301) (lf 53332555702301)) (node (lf 9445859000902036996286) (lf 7674755362948341383224) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 121508719730829) (lf 9664200720) (lf 121508719730829) (lf 121508719730829)) (node (lf 1026937276495052932) (lf 138546787221556) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7047258181) (lf 81373255860236) (lf 7047258181) (lf 7047258181)) (lf 3359035))) (node (node (node (lf 13355786375) (lf 3178869) (lf 13355786375) (lf 13355786375)) (node (lf 101166412513416) (lf 756690503600504860) (lf 101166412513416) (lf 101166412513416)) (node (lf 12396716473473078771788) (lf 123159127523406) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 7584194665) (lf 97867675353126) (lf 7584194665) (lf 7584194665))) (node (node (lf 13892706439) (lf 783718705078321192) (lf 13892706439) (lf 13892706439)) (node (lf 8929061901273685835922) (lf 8855446047466539712540) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 135804116164807) (lf 936825694683004940) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846250171) (lf 127557442535506) (lf 16846250171) (lf 16846250171))) (node (node (lf 31337759301653) (lf 1135024764781297750) (lf 31337759301653) (lf 31337759301653)) (node (lf 7010609527555859234970) (lf 1008901980485582894) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 139103053717661) (lf 990899676537126980) (lf 139103053717661) (lf 139103053717661)) (node (lf 3195139) (lf 882808888842813500) (lf 3195139) (lf 3195139))) (node (node (lf 1319055) (lf 8855391997673941401616) (lf 1319055) (lf 1319055)) (node (lf 50033081278475) (lf 117659958689846) (lf 50033081278475) (lf 50033081278475)) (node (lf 15638257831) (lf 127552744914956) (lf 15638257831) (lf 15638257831)) (lf 3260741))) (node (node (node (lf 79174032212100) (lf 3359103) (lf 79174032212100) (lf 79174032212100)) (node (lf 8633913991695749628042) (lf 10469408796) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 102157552558725185994768402) (lf 981901273039798348) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1153054011597586640) (lf 11409457194) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 114909770817673) (lf 131952334995508) (lf 114909770817673) (lf 114909770817673)) (node (lf 93694038668630720082395158) (lf 102265856147496) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 51133398278219) (lf 12819152934) (lf 51133398278219) (lf 51133398278219)) (node (lf 141304224653533) (lf 8707709970787567370278) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 12550643867) (lf 85771570872336) (lf 12550643867) (lf 12550643867)) (node (lf 11658900736126696718364) (lf 9298167915131978907694) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 1843297) (lf 1062972121162809418) (lf 1843297) (lf 1843297)) (node (lf 3293461) (lf 8117477227315245695044) (lf 3293461) (lf 3293461))) (node (node (lf 6509830173) (lf 954855485616750616) (lf 6509830173) (lf 6509830173)) (node (lf 59928820162635) (lf 138550948364346) (lf 59928820162635) (lf 59928820162635)) (node (lf 16175145189) (lf 7453376395475658784780) (lf 16175145189) (lf 16175145189)) (lf 3490127))))) (node (node (node (node (node (lf 90117) (lf 3162451) (lf 90117) (lf 90117)) (node (lf 6509830161) (lf 95661806960664) (lf 6509830161) (lf 6509830161)) (node (lf 59929625469003) (lf 1135009369000869946) (lf 59929625469003) (lf 59929625469003)) (node (lf 8255283307) (lf 8117504218126684389388) (lf 8255283307) (lf 8255283307))) (node (node (lf 1138699) (lf 10939293760) (lf 1138699) (lf 1138699)) (node (lf 12617859212) (lf 1008892084880834588) (lf 12617859212) (lf 12617859212)) (node (lf 118211795902611) (lf 1008923970718318668) (lf 118211795902611) (lf 118211795902611)) (node (lf 16577880275) (lf 111062620389426) (lf 16577880275) (lf 16577880275))) (node (node (lf 936836693155233928) (lf 102265520652346) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 101717107957911) (lf 9297996775047603634216) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510733439179) (lf 14966734898) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153060609606910140) (lf 8707800042780114944038) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 14698111115) (lf 92368640737296) (lf 14698111115) (lf 14698111115)) (node (lf 1564735) (lf 12482723892) (lf 1564735) (lf 1564735)) (node (lf 1153045214564942032) (lf 1044950569250971730) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3391773) (lf 936856482417868868) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1335435) (lf 3277149) (lf 1335435) (lf 1335435)) (node (lf 88859811120682653817520134) (lf 524312) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 100949364644900102929465358) (lf 131948912148544) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129722712141) (lf 6936723450620822208532) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 1155085) (lf 1008895936393117712) (lf 1155085) (lf 1155085)) (node (lf 1071961176664260750) (lf 1080949679992602652) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 7852433491) (lf 8265123247394833252438) (lf 7852433491) (lf 7852433491)) (node (lf 2023655) (lf 107764756545596) (lf 2023655) (lf 2023655))) (node (node (lf 1220629) (lf 14228414548) (lf 1220629) (lf 1220629)) (node (lf 35737953558569) (lf 8043708250025619996712) (lf 35737953558569) (lf 35737953558569)) (node (lf 68725987057755) (lf 13959422032) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105567) (lf 8707800049377184710706) (lf 2105567) (lf 2105567))) (node (node (lf 121506572230797) (lf 954842291477315600) (lf 121506572230797) (lf 121506572230797)) (node (lf 1663171) (lf 14227767348) (lf 1663171) (lf 1663171)) (node (lf 1892547) (lf 120955406614536) (lf 1892547) (lf 1892547)) (node (lf 3326257) (lf 1062963869054238800) (lf 3326257) (lf 3326257)))) (node (node (node (lf 13221601413) (lf 3228009) (lf 13221601413) (lf 13221601413)) (node (lf 31338833174537) (lf 119852807847960) (lf 31338833174537) (lf 31338833174537)) (node (lf 1712209) (lf 1135039055815114816) (lf 1712209) (lf 1712209)) (node (lf 16175194319) (lf 7748542319452104507412) (lf 16175194319) (lf 16175194319))) (node (node (lf 1171471) (lf 819744752848519196) (lf 1171471) (lf 1171471)) (node (lf 32439284441139) (lf 7896134290838605381660) (lf 32439284441139) (lf 32439284441139)) (node (lf 121510330785941) (lf 1044909887320743944) (lf 121510330785941) (lf 121510330785941)) (node (lf 2056315) (lf 129755660517446) (lf 2056315) (lf 2056315))) (node (node (lf 116558702747780) (lf 119857706909772) (lf 116558702747780) (lf 116558702747780)) (node (lf 94905178124558541550665754) (lf 1008901980485484590) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725718491165) (lf 846774592856358962) (lf 68725718491165) (lf 68725718491165)) (node (lf 8657969249) (lf 8560226100085774745656) (lf 8657969249) (lf 8657969249))) (node (node (lf 8117414155484147122316) (lf 9664299024) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12027736546106338197510) (lf 1008923970718318644) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15638241477) (lf 666609718449569804) (lf 15638241477) (lf 15638241477)) (lf 3326269))) (node (node (node (lf 13356032135) (lf 3342709) (lf 13356032135) (lf 13356032135)) (node (lf 1400875) (lf 8264898035527627112476) (lf 1400875) (lf 1400875)) (node (lf 132505178595473) (lf 131955623329876) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507192107217) (lf 111061815083046) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1140957193) (lf 92369916100648) (lf 1140957193) (lf 1140957193)) (node (lf 64325524299827) (lf 95668786282536) (lf 64325524299827) (lf 64325524299827)) (node (lf 1108007568553951382) (lf 1062954524816015372) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 68727329366109) (lf 129757942218856) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 84626873552489231146975240) (lf 1135039058432458864) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1548349) (lf 123156980039726) (lf 1548349) (lf 1548349)) (node (lf 1135028616763703452) (lf 945864779774967878) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3326211) (lf 7748569363040101335100) (lf 3326211) (lf 3326211))) (node (node (lf 1564827) (lf 85765396856856) (lf 1564827) (lf 1564827)) (node (lf 99740291233317385788735498) (lf 1080963973643862070) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15503777959) (lf 8117396131735627300876) (lf 15503777959) (lf 15503777959)) (lf 3260743)))) (node (node (node (node (lf 155659) (lf 3293523) (lf 155659) (lf 155659)) (node (lf 15100813457) (lf 4295393304) (lf 15100813457) (lf 15100813457)) (node (lf 59928820162629) (lf 9298239979323086733370) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040960235) (lf 93468420816916) (lf 16040960235) (lf 16040960235))) (node (node (lf 2885804043) (lf 89619861766160) (lf 2885804043) (lf 2885804043)) (node (lf 15839232140) (lf 819740899189112860) (lf 15839232140) (lf 15839232140)) (node (lf 133605361377491) (lf 1135026961187029068) (lf 133605361377491) (lf 133605361377491)) (node (lf 16309182643) (lf 129754318340146) (lf 16309182643) (lf 16309182643))) (node (node (lf 5570207763) (lf 1335360) (lf 5570207763) (lf 5570207763)) (node (lf 100617327796375) (lf 1080956277062369320) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510733373595) (lf 12617244732) (lf 121510733373595) (lf 121510733373595)) (node (lf 1153060608667254972) (lf 7231952432688632627242) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 51129505521677) (lf 6715398548333900709904) (lf 51129505521677) (lf 51129505521677)) (node (lf 516143) (lf 1080966172666970164) (lf 516143) (lf 516143)) (node (lf 1153045214564843680) (lf 1062977062656868447) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3359007) (lf 990899677946413124) (lf 3359007) (lf 3359007)))) (node (node (node (lf 7158066364012550996100) (lf 3440993) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 100616656707719) (lf 123151745286168) (lf 100616656707719) (lf 100616656707719)) (node (lf 131405666967755) (lf 1008919572671742016) (lf 131405666967755) (lf 131405666967755)) (node (lf 16175177963) (lf 7674674278363839266836) (lf 16175177963) (lf 16175177963))) (node (node (lf 9887580933094851559428) (lf 10939269144) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 3154452497) (lf 116558702215196) (lf 3154452497) (lf 3154452497)) (node (lf 64327135158293) (lf 9298167937122211463254) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880247) (lf 120958896275516) (lf 16577880247) (lf 16577880247))) (node (node (lf 46732801155093) (lf 14631329882) (lf 46732801155093) (lf 46732801155093)) (node (lf 35737953542169) (lf 8855392010868080934952) (lf 35737953542169) (lf 35737953542169)) (node (lf 68725718605901) (lf 14765514844) (lf 68725718605901) (lf 68725718605901)) (node (lf 2056415) (lf 8707709980683172020280) (lf 2056415) (lf 2056415))) (node (node (lf 121506840682645) (lf 1080943082922737680) (lf 121506840682645) (lf 121506840682645)) (node (lf 11953940561512599404548) (lf 16107044916) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1925283) (lf 6936804508817045258248) (lf 1925283) (lf 1925283)) (lf 3424565))) (node (node (node (lf 2617319431) (lf 3178861) (lf 2617319431) (lf 2617319431)) (node (lf 7046897705) (lf 1008922871206674456) (lf 7046897705) (lf 7046897705)) (node (lf 62128917192783) (lf 14630469708) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040911055) (lf 8707800032884510294036) (lf 16040911055) (lf 16040911055))) (node (node (lf 9731956875) (lf 13087506460) (lf 9731956875) (lf 9731956875)) (node (lf 133603213631667) (lf 9298113862040845713436) (lf 133603213631667) (lf 133603213631667)) (node (lf 990909030104334484) (lf 9396019212) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16980599027) (lf 129755928952906) (lf 16980599027) (lf 16980599027))) (node (node (lf 5838921751) (lf 963886881576763476) (lf 5838921751) (lf 5838921751)) (node (lf 138001394393267) (lf 819750794793762862) (lf 138001394393267) (lf 138001394393267)) (node (lf 123709890977949) (lf 1004413780195098684) (lf 123709890977949) (lf 123709890977949)) (node (lf 17249050865) (lf 8707854095871248138296) (lf 17249050865) (lf 17249050865))) (node (node (lf 778273) (lf 119856431841296) (lf 778273) (lf 778273)) (node (lf 1035945575865442498) (lf 1135039055815114804) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7047274567) (lf 101164465455116) (lf 7047274567) (lf 7047274567)) (lf 3440961))) (node (node (node (lf 22541666230281) (lf 3219847) (lf 22541666230281) (lf 22541666230281)) (node (lf 12550791339) (lf 783712101364776988) (lf 12550791339) (lf 12550791339)) (node (lf 131955422773392) (lf 138552827412566) (lf 131955422773392) (lf 131955422773392)) (node (lf 141303419347153) (lf 129753513033766) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 82209907356971112272592904) (lf 1134999476013858856) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 64325255864341) (lf 9297942731852075089960) (lf 64325255864341) (lf 64325255864341)) (node (lf 5839167513) (lf 9932890132) (lf 5839167513) (lf 5839167513)) (node (lf 114852675792889672658419772) (lf 6936804525309719674918) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 3959660571) (lf 79168327057424) (lf 3959660571) (lf 3959660571)) (node (lf 33539064504349) (lf 981880382318805038) (lf 33539064504349) (lf 33539064504349)) (node (lf 778331) (lf 936859779543466058) (lf 778331) (lf 778331)) (node (lf 3293449) (lf 936852084371357756) (lf 3293449) (lf 3293449))) (node (node (lf 1564815) (lf 1008892084880637976) (lf 1564815) (lf 1564815)) (node (lf 1053962173398212802) (lf 954865381221597242) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 13282160193960349040680) (lf 8117414146134136815628) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3244363)))) (node (node (node (node (lf 1138821) (lf 3227993) (lf 1138821) (lf 1138821)) (node (lf 417827) (lf 123151745187864) (lf 417827) (lf 417827)) (node (lf 59928820162573) (lf 14362001472) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943819) (lf 107762072190996) (lf 16040943819) (lf 16040943819))) (node (node (lf 10403029131) (lf 10939924496) (lf 10403029131) (lf 10403029131)) (node (lf 3154436111) (lf 837755297698627612) (lf 3154436111) (lf 3154436111)) (node (lf 8929206034056162730178) (lf 8043744299713359953998) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 68727329169461) (lf 108863999754296) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12013707411) (lf 119857706909760) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925158) (lf 116559507521576) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138003407855771) (lf 14966882372) (lf 138003407855771) (lf 138003407855771)) (node (lf 1056863) (lf 7674692304856976687146) (lf 1056863) (lf 1056863))) (node (node (lf 85837127663781805736280084) (lf 7895990169053459496976) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4362575929) (lf 113254932676660) (lf 4362575929) (lf 4362575929)) (node (lf 106994141370981130044981282) (lf 6936642379230459625480) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522847) (lf 8707800062571324244042) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630585349) (lf 3539297) (lf 4630585349) (lf 4630585349)) (node (lf 8486322024707362447522) (lf 13825064984) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 131405666967695) (lf 1080980466318344256) (lf 131405666967695) (lf 131405666967695)) (node (lf 16980484325) (lf 7231970434992514236436) (lf 16980484325) (lf 16980484325))) (node (node (lf 86321394720907) (lf 10939367448) (lf 86321394720907) (lf 86321394720907)) (node (lf 7583686673) (lf 131951865233436) (lf 7583686673) (lf 7583686673)) (node (lf 7852433477) (lf 127556167467103) (lf 7852433477) (lf 7852433477)) (node (lf 16577798329) (lf 111063828348996) (lf 16577798329) (lf 16577798329))) (node (node (lf 83418980840616371454885892) (lf 16107724912) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12416639145) (lf 8855446054063609479208) (lf 12416639145) (lf 12416639145)) (node (lf 68725987057749) (lf 15570108511) (lf 68725987057749) (lf 68725987057749)) (node (lf 2023615) (lf 8117450199120411656248) (lf 2023615) (lf 2023615))) (node (node (lf 103914386137229) (lf 8855256889685120040976) (lf 103914386137229) (lf 103914386137229)) (node (lf 125358554259650) (lf 119852807847988) (lf 125358554259650) (lf 125358554259650)) (node (lf 1876069) (lf 8707691939896383438856) (lf 1876069) (lf 1876069)) (lf 3506487))) (node (node (node (lf 9597689991) (lf 3457393) (lf 9597689991) (lf 9597689991)) (node (lf 128105521160359) (lf 1135039055815114776) (lf 128105521160359) (lf 128105521160359)) (node (lf 53331750395921) (lf 116562057658446) (lf 53331750395921) (lf 53331750395921)) (node (lf 62129856946281) (lf 8707908119275567382548) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11745222795) (lf 1008895937198424092) (lf 11745222795) (lf 11745222795)) (node (lf 1089973376620322978) (lf 8265123215508996046876) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 120960574849172) (lf 909832137485139980) (lf 120960574849172) (lf 120960574849172)) (node (lf 16846315739) (lf 127557308317776) (lf 16846315739) (lf 16846315739))) (node (node (lf 14429642887) (lf 1008923975214694486) (lf 14429642887) (lf 14429642887)) (node (lf 138001260109995) (lf 11677466670) (lf 138001260109995) (lf 138001260109995)) (node (lf 139103322218709) (lf 936856481008582724) (lf 139103322218709) (lf 139103322218709)) (node (lf 17248952545) (lf 7674728343549600366652) (lf 17248952545) (lf 17248952545))) (node (node (lf 86441664369572614215221262) (lf 954842291477512208) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8486466157489704943750) (lf 1080963973643763766) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040927463) (lf 111060070252556) (lf 16040927463) (lf 16040927463)) (lf 3178821))) (node (node (node (lf 92918464454791) (lf 3473789) (lf 92918464454791) (lf 92918464454791)) (node (lf 15772115115) (lf 8855220867485170778140) (lf 15772115115) (lf 15772115115)) (node (lf 1728595) (lf 138553498501216) (lf 1728595) (lf 1728595)) (node (lf 1085498367919587536) (lf 108863060230186) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 88520417976457) (lf 10939269172) (lf 88520417976457) (lf 88520417976457)) (node (lf 1499191) (lf 1080956277062271016) (lf 1499191) (lf 1499191)) (node (lf 1549291054145634328) (lf 990873288258060308) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 139105067180253) (lf 7453331373773036159014) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 6107389979) (lf 954842291477086224) (lf 6107389979) (lf 6107389979)) (node (lf 68723839311925) (lf 9298113871936450363438) (lf 68723839311925) (lf 68723839311925)) (node (lf 1827035) (lf 1044946171204460618) (lf 1827035) (lf 1827035)) (node (lf 3490065) (lf 7453376426261984362564) (lf 3490065) (lf 3490065))) (node (node (lf 2214830105) (lf 92362466721816) (lf 2214830105) (lf 2214830105)) (node (lf 8634058124478159274122) (lf 116560715481146) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1621357445551783976) (lf 8117450174931155845132) (lf 1621357445551783976) (lf 1621357445551783976)) (lf 3359055)))) (node (node (node (node (lf 1138823) (lf 3391835) (lf 1138823) (lf 1138823)) (node (lf 1368103) (lf 100060658843672) (lf 1368103) (lf 1368103)) (node (lf 59929625468941) (lf 16912449600) (lf 59929625468941) (lf 59929625468941)) (node (lf 15772246187) (lf 120956211920916) (lf 15772246187) (lf 15772246187))) (node (node (lf 11476885643) (lf 954852740864573456) (lf 11476885643) (lf 11476885643)) (node (lf 131403384971431) (lf 10469507100) (lf 131403384971431) (lf 131403384971431)) (node (lf 8929206034056095482002) (lf 8855401042256591503444) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 112434676543674628493180980) (lf 120958627840056) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 12013756563) (lf 1335372) (lf 12013756563) (lf 12013756563)) (node (lf 1515577) (lf 131952670539816) (lf 1515577) (lf 1515577)) (node (lf 9224371956382669815962) (lf 13557555274) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 115457138689183988937637950) (lf 7674674294856513683506) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 86322065875085) (lf 79169132593168) (lf 86322065875085) (lf 86322065875085)) (node (lf 614467) (lf 131948912050228) (lf 614467) (lf 614467)) (node (lf 1876163) (lf 101164197019656) (lf 1876163) (lf 1876163)) (node (lf 3162411) (lf 8707854109065387671632) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9463472261) (lf 3309923) (lf 9463472261) (lf 9463472261)) (node (lf 1384489) (lf 16107044888) (lf 1384489) (lf 1384489)) (node (lf 8191291231262545068174) (lf 1135024762163740736) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7584210991) (lf 7748515297854340235284) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731940485) (lf 131952334995480) (lf 9731940485) (lf 9731940485)) (node (lf 7583834129) (lf 981870486714155036) (lf 7583834129) (lf 7583834129)) (node (lf 51132995510293) (lf 9127583752) (lf 51132995510293) (lf 51132995510293)) (node (lf 17181884600) (lf 13154287684) (lf 17181884600) (lf 17181884600))) (node (node (lf 954848892909928580) (lf 116553870311459) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 32439015923739) (lf 95661807009838) (lf 32439015923739) (lf 32439015923739)) (node (lf 68725987057693) (lf 1564788) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105473) (lf 8117477220718175928376) (lf 2105473) (lf 2105473))) (node (node (lf 6936696433977169445004) (lf 954842291477413904) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1026937276495052932) (lf 981901273039798324) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7852630117) (lf 7231790286609372577804) (lf 7852630117) (lf 7852630117)) (lf 3391803))) (node (node (node (lf 11208351879) (lf 3195253) (lf 11208351879) (lf 11208351879)) (node (lf 127555698237606) (lf 92369446043676) (lf 127555698237606) (lf 127555698237606)) (node (lf 12396644407632502292496) (lf 131955220676686) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 7584194641) (lf 101166210285606) (lf 7584194641) (lf 7584194641))) (node (node (lf 13892968591) (lf 819747502097350696) (lf 13892968591) (lf 13892968591)) (node (lf 33538930286643) (lf 9298239962830412316700) (lf 33538930286643) (lf 33538930286643)) (node (lf 118211661586583) (lf 1004417075508805644) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846119099) (lf 14093811794) (lf 16846119099) (lf 16846119099))) (node (node (lf 31337759285257) (lf 1008926174237950042) (lf 31337759285257) (lf 31337759285257)) (node (lf 9224227824150620029098) (lf 1080959575597252654) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1135030266232520916) (lf 1044942872669577284) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3219847) (lf 7674737350748855124028) (lf 3219847) (lf 3219847))) (node (node (lf 1564833) (lf 8043744265628499492880) (lf 1564833) (lf 1564833)) (node (lf 99740291233317385855918146) (lf 123157516910646) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16040911047) (lf 129751768203276) (lf 16040911047) (lf 16040911047)) (lf 3293509))) (node (node (node (lf 756683911430455428) (lf 3383707) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 12684976269) (lf 85767007666204) (lf 12684976269) (lf 12684976269)) (node (lf 102158438002440724053245970) (lf 1008922871206674508) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1990771) (lf 101167015591986) (lf 1990771) (lf 1990771))) (node (node (lf 720655664502898824) (lf 138549404860468) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 93696104730989123407855654) (lf 7600896320263237877800) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 67626206978123) (lf 14966636582) (lf 67626206978123) (lf 67626206978123)) (node (lf 141304224653501) (lf 8117477210822571278374) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 14698127515) (lf 7822122127965194256400) (lf 14698127515) (lf 14698127515)) (node (lf 12685107357) (lf 12214255668) (lf 12685107357) (lf 12685107357)) (node (lf 6510321745) (lf 945870277333106768) (lf 6510321745) (lf 6510321745)) (node (lf 3326229) (lf 8707773037675025088580) (lf 3326229) (lf 3326229))) (node (node (lf 2214797329) (lf 963862685005709336) (lf 2214797329) (lf 2214797329)) (node (lf 44535388921869) (lf 954865381221695546) (lf 44535388921869) (lf 44535388921869)) (node (lf 15638241449) (lf 7674755338759085572108) (lf 15638241449) (lf 15638241449)) (lf 3178833))))) (node (node (node (node (node (lf 155653) (lf 3195219) (lf 155653) (lf 155653)) (node (lf 6510092321) (lf 11677319192) (lf 6510092321) (lf 6510092321)) (node (lf 51132458688525) (lf 7896134307331279798330) (lf 51132458688525) (lf 51132458688525)) (node (lf 7315742795) (lf 8707800028486463782924) (lf 7315742795) (lf 7315742795))) (node (node (lf 1006739467) (lf 89619861536784) (lf 1006739467) (lf 1006739467)) (node (lf 15839232170) (lf 1080949679992504348) (lf 15839232170) (lf 15839232170)) (node (lf 133605361361107) (lf 1135024762163740748) (lf 133605361361107) (lf 133605361361107)) (node (lf 16577880243) (lf 114361155321906) (lf 16577880243) (lf 16577880243))) (node (node (lf 936836693155217544) (lf 1080966176089964602) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 135802102669491) (lf 11274813480) (lf 135802102669491) (lf 135802102669491)) (node (lf 138003542139091) (lf 12348547128) (lf 138003542139091) (lf 138003542139091)) (node (lf 1153060609606779068) (lf 936839989743452198) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 14698373275) (lf 8264898028930557345808) (lf 14698373275) (lf 14698373275)) (node (lf 532543) (lf 102259682132020) (lf 532543) (lf 532543)) (node (lf 1013431976714698912) (lf 1062964968028889170) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3440925) (lf 8117513256112264724548) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1597579) (lf 3318163) (lf 1597579) (lf 1597579)) (node (lf 100617059377319) (lf 5100797976) (lf 100617059377319) (lf 100617059377319)) (node (lf 100949364644900102929432590) (lf 138546787221568) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68727060930637) (lf 6936741465019331723284) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 42333143932939) (lf 1080953530431176720) (lf 42333143932939) (lf 42333143932939)) (node (lf 1071961176664227982) (lf 1134992876326354972) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5704933397) (lf 8855419057754612645974) (lf 5704933397) (lf 5704933397)) (node (lf 2023639) (lf 108864268189756) (lf 2023639) (lf 2023639))) (node (node (lf 29139004465171) (lf 14228676692) (lf 29139004465171) (lf 29139004465171)) (node (lf 35737953558553) (lf 9298086847040151207976) (lf 35737953558553) (lf 35737953558553)) (node (lf 53332555816989) (lf 14094426194) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105535) (lf 7231970454783723536440) (lf 2105535) (lf 2105535))) (node (node (lf 121508719730843) (lf 963849490866274320) (lf 121508719730843) (lf 121508719730843)) (node (lf 1728707) (lf 14362001460) (lf 1728707) (lf 1728707)) (node (lf 1892515) (lf 127552476479496) (lf 1892515) (lf 1892515)) (node (lf 3162419) (lf 990907374527807570) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13221666949) (lf 3260777) (lf 13221666949) (lf 13221666949)) (node (lf 57728185999399) (lf 123151745384472) (lf 57728185999399) (lf 57728185999399)) (node (lf 53331750412365) (lf 13825065036) (lf 53331750412365) (lf 53331750412365)) (node (lf 16175194287) (lf 8117477200926966628372) (lf 16175194287) (lf 16175194287))) (node (node (lf 3154255887) (lf 837759151358033948) (lf 3154255887) (lf 3154255887)) (node (lf 92487031301390908245950482) (lf 8043735265026314502172) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 117112149942421) (lf 1062924286098661384) (lf 117112149942421) (lf 117112149942421)) (node (lf 8389615707) (lf 13288505414) (lf 8389615707) (lf 8389615707))) (node (node (lf 1237015) (lf 131952334995532) (lf 1237015) (lf 1237015)) (node (lf 94905178124558541550600218) (lf 1080959575597154350) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 105181121531399715726983244) (lf 909832140437930040) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 8657969217) (lf 8707800052675719594040) (lf 8657969217) (lf 8657969217))) (node (node (lf 8117414157133615890572) (lf 113259361976336) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12027736550504384708614) (lf 1080981565829988404) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15906676933) (lf 91268860657676) (lf 15906676933) (lf 15906676933)) (lf 3350935))) (node (node (node (lf 7305658333200028598407) (lf 3252619) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 10994736881380318601250) (lf 8855193845887406506012) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 132506252353681) (lf 138552693194836) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507192074449) (lf 114360350015526) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 44531361882121) (lf 981877088682983464) (lf 44531361882121) (lf 44531361882121)) (node (lf 64324987412501) (lf 7822203205952626606120) (lf 64324987412501) (lf 64324987412501)) (node (lf 1108007568553853078) (lf 1062926485121916940) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 68727329366077) (lf 15570206824) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1269787) (lf 702640708586242064) (lf 1269787) (lf 1269787)) (node (lf 35738222026805) (lf 131953073193006) (lf 35738222026805) (lf 35738222026805)) (node (lf 1135030266232471708) (lf 990900776048754758) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3350935) (lf 8117504244514963456060) (lf 3350935) (lf 3350935))) (node (node (lf 1826971) (lf 85766202163224) (lf 1826971) (lf 1826971)) (node (lf 129207314800843) (lf 1135007169977614390) (lf 129207314800843) (lf 129207314800843)) (node (lf 9076870068535266164902) (lf 8707691942095406694412) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3293511)))) (node (node (node (node (lf 286739) (lf 3342675) (lf 286739) (lf 286739)) (node (lf 123156108116112) (lf 426008) (lf 123156108116112) (lf 123156108116112)) (node (lf 44535388872717) (lf 622656) (lf 44535388872717) (lf 44535388872717)) (node (lf 16846266603) (lf 97866467393556) (lf 16846266603) (lf 16846266603))) (node (node (lf 2885902347) (lf 819744752043212816) (lf 2885902347) (lf 2885902347)) (node (lf 1433647) (lf 8855256896282189807644) (lf 1433647) (lf 1433647)) (node (lf 120410953375891) (lf 1080987063388209228) (lf 120410953375891) (lf 120410953375891)) (node (lf 1126035163082014898) (lf 11946328114) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 5570453523) (lf 10939367488) (lf 5570453523) (lf 5570453523)) (node (lf 135801968418983) (lf 1134999473396121640) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003542139035) (lf 14966816828) (lf 138003542139035) (lf 138003542139035)) (node (lf 1056891) (lf 7453313361573549899818) (lf 1056891) (lf 1056891))) (node (node (lf 33537050976269) (lf 783705504295010320) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564859) (lf 1135009369000722484) (lf 1564859) (lf 1564859)) (node (lf 843877) (lf 76974940848136) (lf 843877) (lf 843877)) (node (lf 3408159) (lf 1062957271984472132) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1089541) (lf 3473761) (lf 1089541) (lf 1089541)) (node (lf 100617059360903) (lf 131948912050200) (lf 100617059360903) (lf 100617059360903)) (node (lf 114912858300559) (lf 963886874261880896) (lf 114912858300559) (lf 114912858300559)) (node (lf 16980484331) (lf 7748461254658811691028) (lf 16980484331) (lf 16980484331))) (node (node (lf 9887797105876965343236) (lf 1335320) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 7583686697) (lf 117658213859356) (lf 7583686697) (lf 7583686697)) (node (lf 6241820741) (lf 8855446081551400173658) (lf 6241820741) (lf 6241820741)) (node (lf 16577781975) (lf 127555966140476) (lf 16577781975) (lf 16577781975))) (node (node (lf 29139004465157) (lf 15033720928) (lf 29139004465157) (lf 29139004465157)) (node (lf 31339638497305) (lf 9298113868637915480104) (lf 31339638497305) (lf 31339638497305)) (node (lf 51133398229021) (lf 14764728412) (lf 51133398229021) (lf 51133398229021)) (node (lf 2056383) (lf 7453367412465659838520) (lf 2056383) (lf 2056383))) (node (node (lf 103914654638221) (lf 819734301314039824) (lf 103914654638221) (lf 103914654638221)) (node (lf 11953940565910645915652) (lf 16912449588) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1990851) (lf 7231952413996934955016) (lf 1990851) (lf 1990851)) (lf 3359031))) (node (node (node (lf 4764803079) (lf 3244397) (lf 4764803079) (lf 4764803079)) (node (lf 7046766601) (lf 1080980466318344216) (lf 7046766601) (lf 7046766601)) (node (lf 53331750412305) (lf 15033172044) (lf 53331750412305) (lf 53331750412305)) (node (lf 16040911023) (lf 8117513229723985657876) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731956871) (lf 954852741669879836) (lf 9731956871) (lf 9731956871)) (node (lf 133602945163411) (lf 8043744272225569259548) (lf 133602945163411) (lf 133602945163411)) (node (lf 120960574963860) (lf 14966423564) (lf 120960574963860) (lf 120960574963860)) (node (lf 16980599019) (lf 13556940874) (lf 16980599019) (lf 16980599019))) (node (node (lf 12282159251) (lf 981901277938794580) (lf 12282159251) (lf 12282159251)) (node (lf 138001394393259) (lf 8855256906177794457646) (lf 138001394393259) (lf 138001394393259)) (node (lf 139103053766869) (lf 1004418178241675324) (lf 139103053766869) (lf 139103053766869)) (node (lf 17249050849) (lf 990893080876646456) (lf 17249050849) (lf 17249050849))) (node (node (lf 221207) (lf 123154966773776) (lf 221207) (lf 221207)) (node (lf 963883583311200390) (lf 837769591349788726) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7047274535) (lf 103363488743436) (lf 7047274535) (lf 7047274535)) (lf 3506497))) (node (node (node (lf 79790579942186610048679940) (lf 3391869) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11745452171) (lf 95667980976156) (lf 11745452171) (lf 11745452171)) (node (lf 1080987069898670224) (lf 123159932829786) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 141303419314385) (lf 97867943788586) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 79724190736521) (lf 11678277678) (lf 79724190736521) (lf 79724190736521)) (node (lf 64325524299797) (lf 92363272126504) (lf 64325524299797) (lf 64325524299797)) (node (lf 6510272537) (lf 14966489108) (lf 6510272537) (lf 6510272537)) (node (lf 114852675792889672658288700) (lf 7231952430489609371686) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 6107144219) (lf 79169132363792) (lf 6107144219) (lf 6107144219)) (node (lf 68723570860085) (lf 1008901980485681198) (lf 68723570860085) (lf 68723570860085)) (node (lf 778327) (lf 1004417079669555274) (lf 778327) (lf 778327)) (node (lf 3326217) (lf 8707854098070271393852) (lf 3326217) (lf 3326217))) (node (node (lf 1826959) (lf 1080949679992307736) (lf 1826959) (lf 1826959)) (node (lf 981897982089117834) (lf 1008908577555349562) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13282160193960349040680) (lf 8707709956493916209164) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3260747)))) (node (node (node (node (lf 1204357) (lf 3277145) (lf 1204357) (lf 1204357)) (node (lf 1368227) (lf 131948911951896) (lf 1368227) (lf 1368227)) (node (lf 59929625468997) (lf 14630469696) (lf 59929625468997) (lf 59929625468997)) (node (lf 16040943787) (lf 108861583835156) (lf 16040943787) (lf 16040943787))) (node (node (lf 11476770955) (lf 13087408144) (lf 11476770955) (lf 11476770955)) (node (lf 25841409253391) (lf 8264979100320919928860) (lf 25841409253391) (lf 25841409253391)) (node (lf 8043744303020015894674) (lf 9298122896727891165262) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 64328208916533) (lf 111063023042616) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 14161191059) (lf 123156241842240) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925142) (lf 117659019165736) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8191345281055680184474) (lf 13289119814) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1007735) (lf 8117414162626811232298) (lf 1007735) (lf 1007735))) (node (node (lf 85837127663781805736280076) (lf 8264925050528321617936) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 96718788228421268288241696) (lf 116553870213172) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1892581) (lf 91268592222216) (lf 1892581) (lf 1892581)) (node (lf 3162407) (lf 8707809069770579001418) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1409392645) (lf 3162467) (lf 1409392645) (lf 1409392645)) (node (lf 8486285992611741450374) (lf 14227767320) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 131405532717255) (lf 1135023662652096576) (lf 131405532717255) (lf 131405532717255)) (node (lf 1135039063399416036) (lf 8707709960891962720276) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 9731940491) (lf 13086851096) (lf 9731940491) (lf 9731940491)) (node (lf 4362412049) (lf 138548935098396) (lf 4362412049) (lf 4362412049)) (node (lf 5704818709) (lf 630578720997998600) (lf 5704818709) (lf 5704818709)) (node (lf 17248886969) (lf 114362363281476) (lf 17248886969) (lf 17248886969))) (node (node (lf 117108525670547) (lf 16912769148) (lf 117108525670547) (lf 117108525670547)) (node (lf 12416630952) (lf 9298167911833444024360) (lf 12416630952) (lf 12416630952)) (node (lf 53332555767837) (lf 15839256684) (lf 53332555767837) (lf 53332555767837)) (node (lf 1958111) (lf 8707746009480191049784) (lf 1958111) (lf 1958111))) (node (node (lf 121506572181645) (lf 102264245534736) (lf 121506572181645) (lf 121506572181645)) (node (lf 116561454579844) (lf 123151745384500) (lf 116561454579844) (lf 116561454579844)) (node (lf 7315726437) (lf 7674692286165279014920) (lf 7315726437) (lf 7315726437)) (lf 3522871))) (node (node (node (lf 10134560903) (lf 3482023) (lf 10134560903) (lf 10134560903)) (node (lf 128104447402121) (lf 6420223628153316507676) (lf 128104447402121) (lf 128104447402121)) (node (lf 62127843418129) (lf 117661569302606) (lf 62127843418129) (lf 62127843418129)) (node (lf 7584211053) (lf 1062930883705405460) (lf 7584211053) (lf 7584211053))) (node (node (lf 13892706443) (lf 1080953531236483100) (lf 13892706443) (lf 13892706443)) (node (lf 1089971177395601554) (lf 8855419025868775440412) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1761367) (lf 909804096918732812) (lf 1761367) (lf 1761367)) (node (lf 16846315707) (lf 129756331606096) (lf 16846315707) (lf 16846315707))) (node (node (lf 14429905047) (lf 1008923977362178134) (lf 14429905047) (lf 14429905047)) (node (lf 138001260109979) (lf 954858784151830574) (lf 138001260109979) (lf 138001260109979)) (node (lf 123709890928797) (lf 1004417079266902084) (lf 123709890928797) (lf 123709890928797)) (node (lf 3162371) (lf 8117450201319434911804) (lf 3162371) (lf 3162371))) (node (node (lf 1319067) (lf 1008885487811264528) (lf 1319067) (lf 1319067)) (node (lf 1663051) (lf 12214435894) (lf 1663051) (lf 1663051)) (node (lf 16577798375) (lf 114358605185036) (lf 16577798375) (lf 16577798375)) (lf 3195205))) (node (node (node (lf 92918464454789) (lf 3506557) (lf 92918464454789) (lf 92918464454789)) (node (lf 15771984011) (lf 837755296490618908) (lf 15771984011) (lf 15771984011)) (node (lf 50033618231379) (lf 138554572243056) (lf 50033618231379) (lf 50033618231379)) (node (lf 1153054011731837136) (lf 111062083518506) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 114908697043081) (lf 1335348) (lf 114908697043081) (lf 114908697043081)) (node (lf 30239992635415) (lf 100066832859176) (lf 30239992635415) (lf 30239992635415)) (node (lf 189122443116568) (lf 1044916484390510612) (lf 189122443116568) (lf 189122443116568)) (node (lf 139105067180221) (lf 7674692302657953431590) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10537361555) (lf 1080943082922508304) (lf 10537361555) (lf 10537361555)) (node (lf 68723839311901) (lf 8855401021365870575662) (lf 68723839311901) (lf 68723839311901)) (node (lf 1827031) (lf 1062960575552520266) (lf 1827031) (lf 1827031)) (node (lf 3178773) (lf 7674755369545411149892) (lf 3178773) (lf 3178773))) (node (node (lf 2214830097) (lf 92363272028184) (lf 2214830097) (lf 2214830097)) (node (lf 44535388921925) (lf 123157785346106) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175145191) (lf 8707745985290935238668) (lf 16175145191) (lf 16175145191)) (lf 3408207)))) (node (node (node (node (lf 1204359) (lf 3473755) (lf 1204359) (lf 1204359)) (node (lf 30239724216359) (lf 12482723864) (lf 30239724216359) (lf 30239724216359)) (node (lf 100344827939109294114947140) (lf 116553870311488) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9224444023324234301610) (lf 127553281785876) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13624369291) (lf 954870333050617872) (lf 13624369291) (lf 13624369291)) (node (lf 131403384938639) (lf 85767007764508) (lf 131403384938639) (lf 131403384938639)) (node (lf 1744981) (lf 8265123246295321624660) (lf 1744981) (lf 1744981)) (node (lf 2023543) (lf 127555697705016) (lf 2023543) (lf 2023543))) (node (node (lf 14161240211) (lf 1597516) (lf 14161240211) (lf 14161240211)) (node (lf 35737953558581) (lf 138549740404776) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810525) (lf 13556768842) (lf 1810525) (lf 1810525)) (node (lf 2105595) (lf 8117396152626348228658) (lf 2105595) (lf 2105595))) (node (node (lf 103914386186389) (lf 9664102416) (lf 103914386186389) (lf 103914386186389)) (node (lf 680003) (lf 138546787123252) (lf 680003) (lf 680003)) (node (lf 1876131) (lf 103363220307976) (lf 1876131) (lf 1876131)) (node (lf 3309867) (lf 990906275016179792) (lf 3309867) (lf 3309867)))) (node (node (node (lf 10000343173) (lf 3342691) (lf 10000343173) (lf 10000343173)) (node (lf 3825541159) (lf 16912449560) (lf 3825541159) (lf 3825541159)) (node (lf 8781650092566125297806) (lf 1008926169741606976) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7449731119) (lf 8117450179329202356244) (lf 7449731119) (lf 7449731119))) (node (node (lf 10537279629) (lf 138549404860440) (lf 10537279629) (lf 10537279629)) (node (lf 1369129474180055056) (lf 1008892084881031196) (lf 1369129474180055056) (lf 1369129474180055056)) (node (lf 64327672045589) (lf 14966390792) (lf 64327672045589) (lf 64327672045589)) (node (lf 16510681272) (lf 111063962566726) (lf 16510681272) (lf 16510681272))) (node (node (lf 116558702747794) (lf 116559171977292) (lf 116558702747794) (lf 116558702747794)) (node (lf 67623924949035) (lf 11677368366) (lf 67623924949035) (lf 67623924949035)) (node (lf 68725718556749) (lf 950367) (lf 68725718556749) (lf 68725718556749)) (node (lf 8658067569) (lf 8707773031077955321912) (lf 8658067569) (lf 8658067569))) (node (node (lf 8117288054694580748428) (lf 963849490866372624) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1630279) (lf 1008922871206674484) (lf 1630279) (lf 1630279)) (node (lf 7315693637) (lf 7453151215494289850380) (lf 7315693637) (lf 7315693637)) (lf 3440955))) (node (node (node (lf 13355835527) (lf 3228021) (lf 13355835527) (lf 13355835527)) (node (lf 127554691580040) (lf 7600815248872875294748) (lf 127554691580040) (lf 127554691580040)) (node (lf 12396716473473078771728) (lf 117661971955796) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 7584161873) (lf 103365233573926) (lf 7584161873) (lf 7584161873))) (node (node (lf 1187857) (lf 837761900606865448) (lf 1187857) (lf 1187857)) (node (lf 31339638579221) (lf 783718697629237288) (lf 31339638579221) (lf 31339638579221)) (node (lf 135804116066455) (lf 945832893937762316) (lf 135804116066455) (lf 135804116066455)) (node (lf 9298289549712696230074) (lf 127558113624156) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1677893641) (lf 1080983768276009050) (lf 1677893641) (lf 1677893641)) (node (lf 9224227824150620029082) (lf 11677564974) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1008927827197329564) (lf 1062957271447494724) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3285391) (lf 7674755365147364638780) (lf 3285391) (lf 3285391))) (node (node (lf 1826977) (lf 8265105194513416765456) (lf 1826977) (lf 1826977)) (node (lf 99739700883462732043010058) (lf 131953610063926) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040911015) (lf 9396191244) (lf 16040911015) (lf 16040911015)) (lf 3342661))) (node (node (node (lf 92368171745412) (lf 3408255) (lf 92368171745412) (lf 92368171745412)) (node (lf 15906349227) (lf 927827290380206108) (lf 15906349227) (lf 15906349227)) (node (lf 102158438020455122562727954) (lf 1080980466318344268) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7852679251) (lf 103366038880306) (lf 7852679251) (lf 7852679251))) (node (node (lf 7674566190327676371080) (lf 100066497396790) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 93696104730989123407855638) (lf 7822257249148155150376) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51133398212635) (lf 12819185706) (lf 51133398212635) (lf 51133398212635)) (node (lf 141304224522429) (lf 7748569350945473429542) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 12550627475) (lf 6420223621556246741008) (lf 12550627475) (lf 12550627475)) (node (lf 16980091067) (lf 100060658843700) (lf 16980091067) (lf 16980091067)) (node (lf 106390194929471084095471648) (lf 1044949469739343952) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3375385) (lf 909834884653596740) (lf 3375385) (lf 3375385))) (node (node (lf 4362346521) (lf 1008898681950502936) (lf 4362346521) (lf 4362346521)) (node (lf 51132458688581) (lf 981886979388571706) (lf 51132458688581) (lf 51132458688581)) (node (lf 16175145129) (lf 7748542315054057996300) (lf 16175145129) (lf 16175145129)) (lf 3211601))))) (node (node (node (node (node (lf 90119) (lf 3227987) (lf 90119) (lf 90119)) (node (lf 10805813393) (lf 1080959575597105176) (lf 10805813393) (lf 10805813393)) (node (lf 59928551710733) (lf 8855419042361449857082) (lf 59928551710733) (lf 59928551710733)) (node (lf 7315742763) (lf 945832895347048460) (lf 7315742763) (lf 7315742763))) (node (node (lf 2885787659) (lf 734172510832263184) (lf 2885787659) (lf 2885787659)) (node (lf 15839084684) (lf 1134992876326256668) (lf 15839084684) (lf 15839084684)) (node (lf 120410819158163) (lf 1008926169741606988) (lf 120410819158163) (lf 120410819158163)) (node (lf 16846315731) (lf 120958225186866) (lf 16846315731) (lf 16846315731))) (node (node (lf 1204243) (lf 1135009371618508858) (lf 1204243) (lf 1204243)) (node (lf 101717107859607) (lf 954855485616947240) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510733439131) (lf 12819300408) (lf 121510733439131) (lf 121510733439131)) (node (lf 9445872513899808129212) (lf 6936777505910978658346) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 8043618171440365453450) (lf 8855193839290336739344) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 516155) (lf 954865381221548084) (lf 516155) (lf 516155)) (node (lf 1153045214564941984) (lf 1044956066809110620) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3490077) (lf 945863681672626244) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1335443) (lf 3375457) (lf 1335443) (lf 1335443)) (node (lf 96218610196615) (lf 116553870213144) (lf 96218610196615) (lf 96218610196615)) (node (lf 100949364644899552838074382) (lf 954876376337989696) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13429788193594314408036) (lf 6936804515414115024916) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 42333143965709) (lf 1134996725959720976) (lf 42333143965709) (lf 42333143965709)) (node (lf 8781505959233624260750) (lf 10469605404) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327135158341) (lf 9298140915524447191126) (lf 64327135158341) (lf 64327135158341)) (node (lf 2023607) (lf 111063291478076) (lf 2023607) (lf 2023607))) (node (node (lf 29139004497941) (lf 14362894422) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339772715033) (lf 7896161319033439420456) (lf 31339772715033) (lf 31339772715033)) (node (lf 51133398294605) (lf 14093639762) (lf 51133398294605) (lf 51133398294605)) (node (lf 2056439) (lf 7453331383668640809016) (lf 2056439) (lf 2056439))) (node (node (lf 88521223348365) (lf 981863889644191760) (lf 88521223348365) (lf 88521223348365)) (node (lf 1613893) (lf 14630469684) (lf 1613893) (lf 1613893)) (node (lf 1990891) (lf 129751499767816) (lf 1990891) (lf 1990891)) (lf 3326259))) (node (node (node (lf 882786900221427845) (lf 3309929) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 57727112241161) (lf 131948912148504) (lf 57727112241161) (lf 57727112241161)) (node (lf 62127843434573) (lf 14227767372) (lf 62127843434573) (lf 62127843434573)) (node (lf 16040943823) (lf 8707773011286746021908) (lf 16040943823) (lf 16040943823))) (node (node (lf 5301739535) (lf 89620667170844) (lf 5301739535) (lf 5301739535)) (node (lf 92487031319406406267060242) (lf 8265096193911231774748) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 121510330671253) (lf 666609717040283660) (lf 121510330671253) (lf 121510330671253)) (node (lf 8389615675) (lf 114362765934666) (lf 8389615675) (lf 8389615675))) (node (node (lf 3691192343) (lf 1008919577168183374) (lf 3691192343) (lf 3691192343)) (node (lf 103916399648939) (lf 1135002771930906670) (lf 103916399648939) (lf 103916399648939)) (node (lf 123709890978005) (lf 1062954527768805432) (lf 123709890978005) (lf 123709890978005)) (node (lf 8657838145) (lf 936849885348102200) (lf 8657838145) (lf 8657838145))) (node (node (lf 270363) (lf 116557896908816) (lf 270363) (lf 270363)) (node (lf 127008023109831) (lf 1080987063388209204) (lf 127008023109831) (lf 127008023109831)) (node (lf 129757943210180) (lf 93467883945996) (lf 129757943210180) (lf 129757943210180)) (lf 3375425))) (node (node (node (lf 1122313) (lf 3449251) (lf 1122313) (lf 1122313)) (node (lf 10994736874783047434250) (lf 9297915703657241051164) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 131956429430990) (lf 123159664394326) (lf 131956429430990) (lf 131956429430990)) (node (lf 141303419347177) (lf 120957419880486) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 5435957261) (lf 1008898686447255592) (lf 5435957261) (lf 5435957261)) (node (lf 33538930286613) (lf 8264925063722461151272) (lf 33538930286613) (lf 33538930286613)) (node (lf 9076798001593970114710) (lf 1062972117002059788) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727329235005) (lf 15838642284) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1946378259) (lf 756683904919994384) (lf 1946378259) (lf 1946378259)) (node (lf 35738222026781) (lf 138550143057966) (lf 35738222026781) (lf 35738222026781)) (node (lf 1826911) (lf 1044943972181205062) (lf 1826911) (lf 1826911)) (node (lf 3178761) (lf 8560226102284798001212) (lf 3178761) (lf 3178761))) (node (node (lf 1237135) (lf 10469212184) (lf 1237135) (lf 1237135)) (node (lf 120410416439435) (lf 12482773050) (lf 120410416439435) (lf 120410416439435)) (node (lf 1908841) (lf 7231970430594467725324) (lf 1908841) (lf 1908841)) (lf 3342663)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178841) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 319523) (lf 5100699672) (lf 319523) (lf 319523)) (node (lf 59929625501773) (lf 13825065024) (lf 59929625501773) (lf 59929625501773)) (node (lf 15906726091) (lf 101165002326036) (lf 15906726091) (lf 15906726091))) (node (node (lf 5033517067) (lf 837759150552727568) (lf 5033517067) (lf 5033517067)) (node (lf 3154468903) (lf 837755296893321244) (lf 3154468903) (lf 3154468903)) (node (lf 133605092909203) (lf 1135030259721961548) (lf 133605092909203) (lf 133605092909203)) (node (lf 68727329415221) (lf 103366441533496) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10134659219) (lf 13086851136) (lf 10134659219) (lf 10134659219)) (node (lf 135801968320663) (lf 11274911784) (lf 135801968320663) (lf 135801968320663)) (node (lf 138003407855819) (lf 13154902084) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056887) (lf 7674674290458467172394) (lf 1056887) (lf 1056887))) (node (node (lf 85835946946058649289785356) (lf 95667175669776) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1564855) (lf 524340) (lf 1564855) (lf 1564855)) (node (lf 876647) (lf 6936606350433440595976) (lf 876647) (lf 876647)) (node (lf 3440927) (lf 8707773038774536716358) (lf 3440927) (lf 3440927)))) (node (node (node (lf 872488965) (lf 3490145) (lf 872488965) (lf 872488965)) (node (lf 127005875364007) (lf 138546787123224) (lf 127005875364007) (lf 127005875364007)) (node (lf 131405666967751) (lf 981901273039798336) (lf 131405666967751) (lf 131405666967751)) (node (lf 16175177957) (lf 8117396136133673811988) (lf 16175177957) (lf 16175177957))) (node (node (lf 9887797112474236461066) (lf 548888) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 4362461201) (lf 119857237147676) (lf 4362461201) (lf 4362461201)) (node (lf 7852499029) (lf 9298240000213807661152) (lf 7852499029) (lf 7852499029)) (node (lf 16577781943) (lf 129754989428796) (lf 16577781943) (lf 16577781943))) (node (node (lf 46732801187861) (lf 15033983072) (lf 46732801187861) (lf 46732801187861)) (node (lf 35737953443865) (lf 8265105207707556298792) (lf 35737953443865) (lf 35737953443865)) (node (lf 68725718605853) (lf 14967079004) (lf 68725718605853) (lf 68725718605853)) (node (lf 2023663) (lf 7674728341350577111096) (lf 2023663) (lf 2023663))) (node (node (lf 121506840682637) (lf 100065222246416) (lf 121506840682637) (lf 121506840682637)) (node (lf 97926681115943859833552900) (lf 116553870311476) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990819) (lf 7453313342881852227592) (lf 1990819) (lf 1990819)) (lf 3408183))) (node (node (node (lf 2617368583) (lf 3260781) (lf 2617368583) (lf 2617368583)) (node (lf 57728185999369) (lf 1080981565829988376) (lf 57728185999369) (lf 57728185999369)) (node (lf 62127843434513) (lf 16107044940) (lf 62127843434513) (lf 62127843434513)) (node (lf 16040714415) (lf 8707854076080038838292) (lf 16040714415) (lf 16040714415))) (node (node (lf 11745239183) (lf 963877533110681628) (lf 11745239183) (lf 11745239183)) (node (lf 133603213598867) (lf 8265105201110486532124) (lf 133603213598867) (lf 133603213598867)) (node (lf 117112082825364) (lf 860288693293219852) (lf 117112082825364) (lf 117112082825364)) (node (lf 16980599003) (lf 115462680232016) (lf 16980599003) (lf 16980599003))) (node (node (lf 14429642899) (lf 1008922875703066708) (lf 14429642899) (lf 14429642899)) (node (lf 138001394393243) (lf 837765193303277614) (lf 138001394393243) (lf 138001394393243)) (node (lf 121510733455517) (lf 909834883244310596) (lf 121510733455517) (lf 121510733455517)) (node (lf 2105585) (lf 8707908139066776682552) (lf 2105585) (lf 2105585))) (node (node (lf 221199) (lf 131951059927056) (lf 221199) (lf 221199)) (node (lf 1035941177349128326) (lf 12214337590) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7986798663) (lf 107761535320076) (lf 7986798663) (lf 7986798663)) (lf 3522881))) (node (node (node (lf 9740061023700435124228) (lf 3416479) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 15772016811) (lf 783712102170083356) (lf 15772016811) (lf 15772016811)) (node (lf 1080987069898670224) (lf 131956025983066) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 9445818464107210014928) (lf 101166478721066) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 114908697059469) (lf 13087653934) (lf 114908697059469) (lf 114908697059469)) (node (lf 11363464596172608782356) (lf 11274715176) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 6510256153) (lf 909808494965243924) (lf 6510256153) (lf 6510256153)) (node (lf 114852675792889672121417788) (lf 7674674288259443916838) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 3959644179) (lf 9663873040) (lf 3959644179) (lf 3959644179)) (node (lf 68723570860061) (lf 8265096203806836424750) (lf 68723570860061) (lf 68723570860061)) (node (lf 778319) (lf 945866978798223434) (lf 778319) (lf 778319)) (node (lf 3293453) (lf 990895279899902012) (lf 3293453) (lf 3293453))) (node (node (lf 8191210140627507527822) (lf 1134992876326060056) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1053955576127045770) (lf 1080966172667019322) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1621353597059760168) (lf 7453367388276404027404) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3293515)))) (node (node (node (node (lf 1335429) (lf 3293529) (lf 1335429) (lf 1335429)) (node (lf 1400995) (lf 138546787024920) (lf 1400995) (lf 1400995)) (node (lf 51132458639373) (lf 15033172032) (lf 51132458639373) (lf 51132458639373)) (node (lf 16846250187) (lf 111060607123476) (lf 16846250187) (lf 16846250187))) (node (node (lf 13624254603) (lf 89619861962768) (lf 13624254603) (lf 13624254603)) (node (lf 61026049810471) (lf 8855274910680699322396) (lf 61026049810471) (lf 61026049810471)) (node (lf 8929188018558074372242) (lf 8855419053356566134862) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13724936101522781798484) (lf 114361557975096) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 12013723795) (lf 131952334995520) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651826838) (lf 119858042454056) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956933029675162) (lf 13288333382) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1007711) (lf 846770196219133994) (lf 1007711) (lf 1007711))) (node (node (lf 85837127663780156267462668) (lf 8855220860888101011472) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 565315) (lf 119852807749684) (lf 565315) (lf 565315)) (node (lf 1925349) (lf 93467615510536) (lf 1925349) (lf 1925349)) (node (lf 3309863) (lf 945866980207509578) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630618117) (lf 3195235) (lf 4630618117) (lf 4630618117)) (node (lf 8486322021408760414342) (lf 14362001432) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 113813078204559) (lf 1008923970718318656) (lf 113813078204559) (lf 113813078204559)) (node (lf 1957999) (lf 846758101591228436) (lf 1957999) (lf 1957999))) (node (node (lf 10537246859) (lf 117658683621400) (lf 10537246859) (lf 10537246859)) (node (lf 7583834153) (lf 954848888547278876) (lf 7583834153) (lf 7583834153)) (node (lf 7852433429) (lf 666607518017028104) (lf 7852433429) (lf 7852433429)) (node (lf 17181884648) (lf 127556503011396) (lf 17181884648) (lf 17181884648))) (node (node (lf 117108525670533) (lf 16913031292) (lf 117108525670533) (lf 117108525670533)) (node (lf 1531963) (lf 9298239969427482083368) (lf 1531963) (lf 1531963)) (node (lf 68725987057741) (lf 15838576735) (lf 68725987057741) (lf 68725987057741)) (node (lf 1958079) (lf 882806689819557944) (lf 1958079) (lf 1958079))) (node (node (lf 121508719730837) (lf 837748700628860944) (lf 121508719730837) (lf 121508719730837)) (node (lf 125357547602052) (lf 131948912148532) (lf 125357547602052) (lf 125357547602052)) (node (lf 7852597349) (lf 8117504215927661133832) (lf 7852597349) (lf 7852597349)) (lf 3309881))) (node (node (node (lf 11208302727) (lf 3506545) (lf 11208302727) (lf 11208302727)) (node (lf 128105521160329) (lf 756690502795198492) (lf 128105521160329) (lf 128105521160329)) (node (lf 62128917192721) (lf 119860592590926) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129722695761) (lf 93469628776486) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 11745222791) (lf 1134996726765027356) (lf 11745222791) (lf 11745222791)) (node (lf 1089973376418857106) (lf 9298140883638609985564) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 5839151175) (lf 1004413776973873164) (lf 5839151175) (lf 5839151175)) (node (lf 16846250203) (lf 13959594064) (lf 16846250203) (lf 16846250203))) (node (node (lf 963870385950048390) (lf 1080981569252753494) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 138001260044443) (lf 963865983540789294) (lf 138001260044443) (lf 138001260044443)) (node (lf 139103322218653) (lf 945863680263340100) (lf 139103322218653) (lf 139103322218653)) (node (lf 3187075) (lf 8707746011679214305340) (lf 3187075) (lf 3187075))) (node (node (lf 1319063) (lf 1134986279256686608) (lf 1319063) (lf 1319063)) (node (lf 50033081294923) (lf 116560447045686) (lf 50033081294923) (lf 50033081294923)) (node (lf 15638257863) (lf 120955675049996) (lf 15638257863) (lf 15638257863)) (lf 3227973))) (node (node (node (lf 756683911430455428) (lf 3539325) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 102816082649227) (lf 85766202359836) (lf 102816082649227) (lf 102816082649227)) (node (lf 102158438020456222141603906) (lf 1008919572671742028) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1153054011731804368) (lf 114360618450986) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 114909770817677) (lf 119857706909748) (lf 114909770817677) (lf 114909770817677)) (node (lf 65424633258023) (lf 837761893963087912) (lf 65424633258023) (lf 65424633258023)) (node (lf 1794139) (lf 1062930883168428052) (lf 1794139) (lf 1794139)) (node (lf 139105067049149) (lf 8117414160427787976742) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 10537361547) (lf 702640710196887568) (lf 10537361547) (lf 10537361547)) (node (lf 68723570810909) (lf 8855446057362144362542) (lf 68723570810909) (lf 68723570810909)) (node (lf 1827023) (lf 1062960569982378058) (lf 1827023) (lf 1827023)) (node (lf 3195157) (lf 7748542345840383574084) (lf 3195157) (lf 3195157))) (node (node (lf 4362346525) (lf 11274616856) (lf 4362346525) (lf 4362346525)) (node (lf 51132727140427) (lf 131953878499386) (lf 51132727140427) (lf 51132727140427)) (node (lf 15638257833) (lf 882782500563746828) (lf 15638257833) (lf 15638257833)) (lf 3457359)))) (node (node (node (node (lf 1335431) (lf 3490139) (lf 1335431) (lf 1335431)) (node (lf 56628540203047) (lf 102259682131992) (lf 56628540203047) (lf 56628540203047)) (node (lf 1695823) (lf 119852807848000) (lf 1695823) (lf 1695823)) (node (lf 1941613) (lf 129752305074196) (lf 1941613) (lf 1941613))) (node (node (lf 13624500363) (lf 963859940119330832) (lf 13624500363) (lf 13624500363)) (node (lf 855780147877691534) (lf 954848888547180572) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 6241820755) (lf 8855446078252865290324) (lf 6241820755) (lf 6241820755)) (node (lf 7986667575) (lf 129754720993336) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161436819) (lf 13826023502) (lf 14161436819) (lf 14161436819)) (node (lf 31339772813353) (lf 954855485617045544) (lf 31339772813353) (lf 31339772813353)) (node (lf 53332555817045) (lf 14966931530) (lf 53332555817045) (lf 53332555817045)) (node (lf 2105591) (lf 7674692309255023198258) (lf 2105591) (lf 2105591))) (node (node (lf 121506572230805) (lf 79169937899536) (lf 121506572230805) (lf 121506572230805)) (node (lf 1614019) (lf 622644) (lf 1614019) (lf 1614019)) (node (lf 1925351) (lf 111059801817096) (lf 1925351) (lf 1925351)) (node (lf 3326251) (lf 8707908152260916215888) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13221568645) (lf 3178857) (lf 13221568645) (lf 13221568645)) (node (lf 2751782921) (lf 116553870311448) (lf 2751782921) (lf 2751782921)) (node (lf 8781650092566125265038) (lf 1080987063388209216) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175194347) (lf 8707745989688981749780) (lf 16175194347) (lf 16175194347))) (node (node (lf 10537246853) (lf 756694358065217564) (lf 10537246853) (lf 10537246853)) (node (lf 1369155862459121680) (lf 1080949679992700956) (lf 1369155862459121680) (lf 1369155862459121680)) (node (lf 64327135043605) (lf 945830694914506760) (lf 64327135043605) (lf 64327135043605)) (node (lf 140753999036600) (lf 114362497499206) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 116558232961156) (lf 116561319460940) (lf 116558232961156) (lf 116558232961156)) (node (lf 94902964506261946789871642) (lf 95662612316206) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 51132995575837) (lf 1826932) (lf 51132995575837) (lf 51132995575837)) (node (lf 8658067553) (lf 7748569360841078079544) (lf 8658067553) (lf 8658067553))) (node (node (lf 8117414157133615939732) (lf 1008885487811166224) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12027736550504854511682) (lf 1080980466318344244) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7852564549) (lf 8117234002149041668108) (lf 7852564549) (lf 7852564549)) (lf 3506491))) (node (node (node (lf 11208417415) (lf 3277173) (lf 11208417415) (lf 11208417415)) (node (lf 1044936279962468488) (lf 7822176177757792567324) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 132506252353743) (lf 119860995244116) (lf 132506252353743) (lf 132506252353743)) (node (lf 111225898279995991999184976) (lf 107763280150566) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 1140973581) (lf 92369916002344) (lf 1140973581) (lf 1140973581)) (node (lf 64325255864371) (lf 6862972514117985091624) (lf 64325255864371) (lf 64325255864371)) (node (lf 1108007568553951430) (lf 990868890211549196) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2072701) (lf 129757136912476) (lf 2072701) (lf 2072701))) (node (node (lf 3825410069) (lf 1080987066810892384) (lf 3825410069) (lf 3825410069)) (node (lf 9224227824150619963546) (lf 116559910174766) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9298167940976811344028) (lf 1062972120760156228) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 3293443) (lf 8117477222917199183932) (lf 3293443) (lf 3293443))) (node (node (lf 1269911) (lf 8855401004873196158992) (lf 1269911) (lf 1269911)) (node (lf 99740291179273090748661770) (lf 963870381587398710) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16577781959) (lf 7231952416195958210572) (lf 16577781959) (lf 16577781959)) (lf 3162439))) (node (node (node (lf 92368641532038) (lf 3506559) (lf 92368641532038) (lf 92368641532038)) (node (lf 15906201741) (lf 954848888547082268) (lf 15906201741) (lf 15906201741)) (node (lf 120410953392339) (lf 1135023662652096588) (lf 120410953392339) (lf 120410953392339)) (node (lf 7852679219) (lf 107764085456946) (lf 7852679219) (lf 7852679219))) (node (node (lf 936828446616682632) (lf 12215148598) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 93696104730989123407757334) (lf 8264979106917989695528) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 104576584825608357357961242) (lf 11409285162) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139104127525053) (lf 8117504232420335550502) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 14698111123) (lf 756683905725431824) (lf 14698111123) (lf 14698111123)) (node (lf 16980091037) (lf 1135007169977434164) (lf 16980091037) (lf 16980091037)) (node (lf 141302345474257) (lf 1062972121565462608) (lf 141302345474257) (lf 141302345474257)) (node (lf 3424537) (lf 8117504248913009967172) (lf 3424537) (lf 3424537))) (node (node (lf 6509830169) (lf 1080956277062172696) (lf 6509830169) (lf 6509830169)) (node (lf 59928551710789) (lf 1008908577555447866) (lf 59928551710789) (lf 59928551710789)) (node (lf 1080992019110461608) (lf 8117477196528920117260) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3244369))))))
set_option maxRecDepth 524288 in
private def p29167 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfb61d183ec87d70e8c1f54fc784323f1a21dc577087510e62bb8438887f15dc21f4313871e0c4a18bc38f062d0c661c7831889270e942494361871a0d821adc38d06b50d661c68358846f085411b4233842a08ca11cc21504710b4610c82d085ab086416a449b874a126a24ac3a5092908c610a823087a30e841e844e78aea139a272c57509c9138e2ba84e286230e3c1884315871e0c5216cc21905b10b4e10c82d285af086416b4279842e09e21e9c3a107a50f3e1d083ce87970e841e543cd87420f321f7c3a307dd0fc61d183f089330e9424c44df8aea137a270c57509c1161e2b885868a3715cc28d45178ae6145a28ac5730a2914662b985189f7f0e8c7df45858ae216122c1c5710b0516262b885889fc315d47f041c5843207127f5c38f1fd542a60218fd29fb708547ed50a78206016c11a50a590561dfe433877ea14704540a0478d8f1a074a3d8c8670f61428602d81ee9fab3f54162509f8c8a19c284ec1790375426e34c83ad0fb6218284cc77910c1425e02d9093046942562f085d90d71424e06b80d300550eb61cb83ac95eb154c2c34327894612dc2598e3a86470c9c19189f7064a2bd2191c32f06450c9e5118bcf064e2c1224bc3a5092d42461c880cf0279423e0fb836702d6064a846c1f91066064c3c4c7d10f11422e368835a877300fc1dc46418c8218fc2d85089817a070a843ce41094a3e1a842c71f0e4e1c02828c397007204c482883ac892f1a2c24b50838e9618c43814497823e125a840c3a30c3616c21aec38d06b91e7e3e2879ea0ff045424c507d80ae08da83dc5e10bba1ce283cc26b06b50b1610982c4a0ef1b441ae50038e96400a83ac3a5092d0c8e50c8323144541ce2e5804d0bde01c4838c8470ed720943b5506f842a1764119506d8b26088c3b2883c86bf0e341af506b871a1b441af5069840e02f408042a587220a92833c5b90bdd419615090618c9a19242d842698422021c134505fa0be41846f983ff1c11418682f906107fa37d2831c5b907594186201905f9c0237fc20a8deea0bb104420683fb1ef1416e393871d0d7d41666448c910a46323282bc40508023e22829c03720a54156108808f04d1414e2de83ae8fb720943ed4779904a1de2828c7dd0ef71f143bd504f8b2e166436e4fc98bc63f22826c12f0325412e2e085d9204141263a083948e1702f405b870b00b600aa1d5c397081616f41d550478cfe12dc0848131058a04143ba5045a0421d2439c501f8416407a821c6b30d6a1ce2820c15d096e04c281fc08f04cd1e96136826f07e1041643487a481ff04140ec80fe931b0ab415b898ca07b034407e503b9d7216ec75d5039823e126a17ec38905f940de3b487d4a06b00cc1d550338742017406d83d29e1308441098f08a0630c047e4502f80563f341668314a05b025c1f6502b82f605dc1f650298aea3f3c015817503dd409e2b4857d03224096414902390de1e0a810c6cd0d9616c280fc0cf020508d610a8234a02f025c1f74fc9842a3f22702ce051f02405c7ba4e05a03e10041ff8e04a03f3e4c20c8dfaa03b185c1f783eb00461b4c2d8501b8d9e1544383501982da140280bc40707fe37c221ec57701b610f280ac09707e1404e36984850a2d40468088f81082e3812808c415083637c2807ce031f3610647bf500d819e03fa805c7cd105f20c4417500980823f5c01550078d9205cc1a15005871a1b64801c63f0e7120d62b885550b0d0ede02283b6838b1a2c08f82d48387070c0ea81c48c53164c41a8628a003174402883c48ed321ac3b44fff81ea01ea7fec6450ce93fee02081389ff303d40604ff782261b0602081b302711af6360871f0d793fd6371841b0c5120d6425886910693fce37184bd0d353fc63eb884d90ca21327f7c25b00fd3fb6372869a9fd71ac40aa83148fd31fa443487d29fd3009400983b69fcf16fc01c84bf075d3f9633386610e713f8e255810b02653f86358815509c53f7e02183b69fbb190c33a414383b2075c152872f062d04f632282a48103050c00a813c80ff0204008807e8b1715c42c54fd987463f627edc5d904a60c1c02f82368cf33f5c09c46738ce61c8433c4fd98c36027c1f7458f8b1e17b27ebc111021e07ba7eac7a510d221627d6c39f0b8a0eda21ec64f08790a8e1c882a29ceb15dc32784408e17066c0d380b703de043c73a47098e121c743854e75842a0304015819b034e3eb23ccc57708791d963b287988fcb20943f247df90d21fa23abc7570fbd202630386051ce91e6e434879a8ebb1d7440448418b960f0a3adc75b10811f863ad87e08ec31d843ce4fd3873e170c1db429f87220a7a3f7c39f076d1d863b087ee8f2b21a43ca4fd18b9a17ba7e7c14f02a600aa7e6c151029a00aa7e5c6750b8219da7e4c063046d3f1e08982d49f8b01cc03a802a9f87197432d8f4e9f833f0479984011e753f0620284171e593efe0bb817b07e13ef67de8f3d08323cb27dec40708023cd27ddc2150b420b2c11c4fb985b63eec7de8eb085b73ee417482db1d193ef616f8e7c9f773a3c7dccea105c639ea7b8c65b0cba3dc27dacfb51f623ede626845713853ed66278fb398e2114c4e74fb188a2111c62c4faf80b63eb602f81ee9f5701040a04e4d894212b47264fa99f523eac0178db89f5736447d4c031006a36327d3c2050729) (ReplayFast.packedGroup 6 0x3840b1516ba2d605fc16842238096088a8afc64f22bd45de832846aa2eb0a7c8b9c1e7063145ae0e2916b05a545c60e68162a2df049c0f98192a2db1b14377516b8d12145a8b4c03d00f10c460a68310a2cf1fdc416417582ea04d40de50078586401a8b2c2c306851c6e0a5871aa083044c16847b582aa1392376d0410dd91c6e2b683870d3e0b0c17e87b50e35411e39f9046a2c7424c1525161874a0e8c28a515f81b60a928aec69f05f9456e00e8138a2b31a4c0978e50a2af05fc0f7514d8e3e1c848a6515590ee06528a9c7870f7d43460b586c721a206523c1c53b0f053c8632c8f20a2a309b4151514f868a14043e287bea2970894150829f0e5e452a8a6c225054a452e0f38316a29311fc7f0514784d6419606d9064a28b02b48a1c7710fb9059e0928166a2831d6c3ea513f8c8a0a8c13f8ffca20708248815117871a445a89ec1e1020544ee01f83b4a27318c433a513784161d342c55135903620a2899c7870f99155e3a68556a2631d4c2c5512f8e52435a896c22d059200aa859c74d216544ae0ba81771f8944a6135906aa24f02e4814512584c644160b59104a24705d40bb802aa20b0dbc882512186160b523fac81b0fe906fe0ba8135037d447e1358282a23b1aa439c511b87ae446631e8422a22f1b541ae91158d0a1ce2884c1792211444e30c8278a2231b641af47078d9e1524383510f83c241aa886c53b0e7e15f2885c26b0e3a1c841af81e121ad44261359107a1ae1ca41af51058d8e0d12881c7530b11440637790ff90be1f2287ec7cd0f8a13fa87dc225062e079c09e50f981a241a287bc0c3039e42da87ac043076943ce2a48586a1e31b241eb8500a1df01d405d80fea1db3f3418b50eb81921092874c6db0a35059e0b38192a1cf0a0407f50e58c5e16c2871c0bb016a00aa870c51b0a3211fc2b250af8c7242ba86fc59905a9437602080c0a1b71b540be82cf06c1436606790d784d60a8a86ac1c506c1434e312873d0a8605b436283d70dde42f4280478da0461e32868c6ef10ef1e2443b50cf82e61b241a250cd84f20a1a865c0cf20d1432602b8234a08f411c2be50c78bb208d2862c5c50765155e10485570b11430e104858aa18305ec28c50bf8bc60f4285ec7c510e942ee0c286db0a3142e639784e4a16f0d1413182a2a16b033c15150b38aae425a858c0cf20f1402e805857ca15f031c21150ad8416161a84dc20b0b15425e1048586a10f1e4403d50798c8a0a8a832c64f0545418e2ec907ca0af170c1d950538eba1f62825c6c509fd41262008eb4a08f1bbc820c85f105140fe3cf87928f23014c02a81ee8ebf1d7c3c8483b83a620ea81ac643087d01de00d8076a05f16fc84d466f8c8619ba420c6c51081409e069829ea03b191415047c18f8220ca80cc11f0d160b5a808c0a301fd1c2e020870aa01f0e3c817500387224192109c213208d3ffe0fc90269feb085484b4ff3864e421a7d3c03120812bd62dd8ff2931b16ec7fa4881a022403a43fc57115e921f6203905690f7106482948798066418a437c6cd200521b61c8907890d70ae44c64869842a412a433c385209121961cb903490ab182481f47a587461e92420c56b2031050e0ed814290630e6442048258746407240fc03b1ffd0f8e3a4870484cb084413242678422099a1cdc39b07c515f62b4857c877f0e641df43c587320f1217fc38905fd088e10782228443083c11043df87360f7a17dc38905f50be61c482f886830e1c1a042c784260b1a3e8c3851f4d0e561c2839487530e5c1d443af872e0eba23dc39d08f50f061cc83c087870e641e14477873a11da23cc39d08f114062b58500884715bc211478f8fa21e3a3e7c7d10f9d1f063e887c08f6b1f443da41d39062074a3c3c8310f0d1fe641887f88f8b20c440f477390621dca007c7c5001d1f0e3e287c28f471f143d147718f8a1dc23b6c7c50ed91e9e3e287a68ebf20943af4817904a205a400c82510011dbe412876e90172094405485390aa214a3fbc8550fed1eae43387aa90bf21bc436481b90de206a3f8c86f0fe11eee43787ba8f5321bc3d4483990f620e23b1c87b0ec5206643d88188fe721ec3f947b990f61ee23d6c87b0f592146428885e90472144411481590a220523ffc8650ffd1fae43287ea902321ac40847fd90d61ff23aac8690ea9200e43488028e37220438d483d90fa1c6a41dc87f0e3520e643c871a8b2720e42c94837906e164a3c9c83d0b251e4641d859283a71e440e9478f8f26074a3c5c78f03a51d8e3c581d2801f1d8c007475f8ebe003a3acc759001d1d563aa800e8f0707e42b4857d105221bc3c1816b032621b436386ed104e21ec3dc82e5068542ae02284c707750cfe1c3833e86870e1c1a14345870e0d1227fc56b09fd109e2b78426884315bc21044258ade10921eec39b07b90f861cd83e087b70e6c1ed447d873a11f2726c4b51c99422e1c6908a87730e7c1dc507d842a41f2840c217210141de1c69076a0ff0e9483f50318bc640c282ac60920a940ae1d1902aa05b0e8c81650398d1640e280ac3a320293f9e1cb8fe6906b082441a5007870e401a80bc3a3202d40061cc9000876f0e7c1db4fdf873e3f7a809c573202504f61c8813c85430e4415042a787220a9a220c57708810ed61cf83b487770e7c1dd43b3873e0eca1f9c3a307e5)) (q (ReplayFast.packedGroup 6 0x140c83f421f87fe338a0b8c10d0d0211f2027c67b009e3424680817105c634ea0b8c38d009e342433d8d011a1e33240b88cfd0672056c1c8828f167105c690992072452346c69a860107fe05c433f8d3a82e334d42de8d09072e34ec0ad820f0e5a1c941c783910dca1c0c5a38629043e2dfa099c61f0509013e33d8d0f1a0247bc683804f1a4a1a04664923302b60e341c8828104f634d467e828f04ca33a40b88381037204cc6958415169d05c60ad8cc904f633f414782811a6a16f41b18cb10dbe34ec17281710d3509961409233071a01040d983810dbe34d42de8d011a4a1a0439687330d1a34ec1cb81e90e4a0e3c39984e3066a04e40148027003a1adc34b85f70bf621442c985b0809f3324396838d0e4a013c6748041036604541c081410502130c380404f999248cc027413382b609ec67e828f050234d41c78391037234ac20a8b3f05862d2a027cd3b05ca19fc2df803906c60e5c6648cb102b6083c140827b1a6a33f4303828f02e22bd4695804f0fba1e4c1d785d108160ffc68a8d211a3610a404b850307d9013e084815b07061dec3cf87a7009e04cc0988265058a05ac0f981470ec505c6303803902120e5c0ad838310b22184431879b020a1de43ed804f04ce0994162813302620ebc0b8814703e610543b1c7630f020652027c20f0116013c00752338942349424e84ad1a5606e469d84bf19d204547d551ef8636474233dd2330cf633222c9c15b041e18042cf859307a2174468a467ba3de3494687838d071e0b4482082d3020e0084674867b0b4e34ec91a9239070206e414092371a561b8c69a52399a7634946878ce90dbe48de25482811a6a48dc4308696a46f12a440587db08fa3f9c27b83ff202a346a91ac38d0b4e0e4413c8cfd1a7634946878ce90952056c68482ed051e0e341c88b4116722cec268836906ce2d1c2ac8a68a46734ec2df8d0ea3f700ec8fd5231802a0084060522d871a02f41c04fed895619f47f65229871a0e4490b5207871a0e443089216a407181c4c64cf98b9617b265cc2b30576280a1bcc38d072248aa0adccf9240e472469d9229071e0e44837823b04aa480c1bc8d0f0b7e345465c8ce90066056c25f8071206e0eb21bcd22906f2343a3e1c1b501810de61c783910bb208e400e801b00920044837823b04a60954918922d0b7e32e401983ad245e1f7406e87c306f2038c6644379871a0e3c0608189036645f46848d2b07261b9c1bc52318b7e0e3c1c885d90472007400d8049002241bc11d8255245a48c40da80c101ba32e4917c033245d48c62df8cb9199200cc071922f875a40dc037522d893a04fa915c28b0506184413c5229871e0e4483782531a0d40fe304903f20a9489e2cf8634a44b0aec1598b54a447183c80b4071809a01c28ebd1d7171d488604380aaa43f004400e813ea43b0e341c7839124370b4c16885a12433007411c5217812a09e290ac1b90509484e1c683912423186c04f8278a40f481c2e191c8a41f167c1f7520799f2481c3f75099a1323e9a902c5b705ca4812906c75d0fc5482e2b780c903a548263f08758a40f0e3c1c88011047217648e452058cfe47c28bcd17918b211244e65203871e0e44900c5e300c608e28ffc60f202947f62e183b6a3f701e48fcc01b018147de2e583bea3eb140c80a51f380b20f421f0c08f0c120f828f8c4b70d3147be1c6838f023e1a2c16c51ed8c1e18d28f5c5c3239d47a62318102a3cf04c484c8698a3cb2e6c1578b44971b0d9c5c651e3804204fa134c60704d1478653b8a7506d22a1a8efc5cb009a0f128eec5cb20cd476e2eb83d0a3b31a04086847aa3af2cf41588baaa3ab045409f51d396f628341928b8ea3a31c9439986baa39f00fc3f751cd8b860ee28e5c38f0669472639287330d6d40d62319034a38f0dcc43351c5a38a2e3c1b48b82a38b0db41b98be6a3870da40a5869f05860c7417e88670f5a1f1a8dfc5a1079e46fa8e0c217042a0a828dfc48f09cd46f63a785fd0ce144563449114a3771b1c37751518056424c8a851b9814e07d40ca513185460a9413782290b6111961058465226146de14591b58c2218d28d9c1df0a3544660649118a3631c7c39786708ddb148c362873f03f244341bb86eca35f061436d8516a35b1d2435d51ab8ea21aea8d4c0cb019a00aa8d3c55502d31d4484b40a5814a05a40ca51a582d61b1c1a151a386fa41aa8d0c751233f11ac2c5519d8d3e052c17f519b83e6150c868483d8f7620f2868c36f21a146666cd824d1d39465e7e784e4a013025410b9008a32b112c559512983f244a28c9c15509cd3e6636290469ef3417c43e8f7908323e628c8c11d023207ba56bc5370a72148456b518f807e01f28c6c47f09bd27be4f785370a7627a24f7ca490a7227ba8c5c44108cd42968528162a31314dc29c85311595301e36386c5180d461e0fe83730e820cac1ca5185871a05e40f751838a961622890c17906bd3eee7dd9120a303193c06d843ea2bb052c8ae517f83523f5a8bed0411f7145ee3dd87c8a2f3111422989c4a2a705b4294904ca25305ac3648525068a454c0ca47a582f244a23c5c64f20ca036c15287a5044e08a41e884408f0b052c34f81d30f660bf21c3c0d7045a0a92070c47f09c5037e0b5838703ea03840c780df01c61e2c3bf816281c31e143c0877f0ec6) (ReplayFast.packedGroup 6 0x392293ac20b08cd49ce390872f0d7d49c6009801b00f949be7ed81eea4db015c02a83189cb337540718da08fcb0b9472c47978f2e1f948005269a4da196c934526d9dc6197476a526b86320cd2934c6591da5499e026922ea4cb06dc040502788563f64813526383ce03ea838d07100dd49862a98700a4bf464424d40b18e421cbc35b40af88563f62001c0b1000602ba81bc033206d497602c8762a06f01bc81b8864a4b7033c14f482d905a214c32f52598536194292bd2571d66101c6e7525788320ffc6e952558816104c6e7525383aa078407d50278ca2409c1f75251840e06ea927c42b202d493602c83cea497081c07d52358b3216541808af5003a0b62385c2150e1545468e09150a263418489847858ada1e12896c2192259403e2d6900e9b8f16ec6e34f998a463e627ddc05f1f7545662a091588f070db43c1421385ca084a905c4b3248547c62de92349cc7174c8f84d25806e34920c6c2e51cc500d601a818ca34b0e2c905511b8192446a884c37b221143c60b990f0a2af05448ab518386de46923d2c37d0f494436104918290ff07e4886487b8e9a21fa1cbc39710f521e61cb887890ab084442a47d18e8e1f4281ac0d1206949260ea81e10201491e2dc8864a48b46641258da4a48716fc1d652418a060fc23dac6b10f6948fe2e985d50e7148de2a79236a47b0dec91dc26b127548e604a80910545459e2be9167084948de23f9232a46b0ffc1d4523382f6145a2c2c2090b0948a61758da8a41b1cbc394868d0c81481e03083cca37f00740a791bea40b184c1f951f18c1617042d851ef8bb60f3a8cac7370e5e15d40a984e5232701740f7515784560c5a8a0cc7321ff31942778a3ca1bf081c06681ee8443173411050bfa22a0b5a45cc57701a207ba45bc8b7117216c285bd0b7082a0ffc7af50b79eaa100c7a84a27a16e42fc5ca8127144d42fe0978129141542de4f28a7702562a7a836c36506ce2a0a833c6470b6140fe063844f0c72109281cc7210e521c027fcc7490d6d3fb62b991569fc705940f090b69fab07e40c94fa783f2065275ec2e51a0539ce26b91d89cc7042433f8fd52409398613591a29caf00ec04a8ff89ba30c041694cc98b8a3f7a310c699199217aa2f4c6210bd137268a090669b8f1b8c34b4d9f804204e26ccc1130271365e2338d549b1b1bfc2b044fd88ce35b224ac4c3092913ee27e84fb107534ee01e82510b23015c03e447982260b5a1dfc757100611ec23c859107ae0efa69acc5d09da3182695c5750aee2ce2692c401075d32862d3849a96e730d465082b116e534862b985771a37027c30d83f29a2b1c8c39886b68dd743fc3754d018aea15cc5a74cfd8aea15cc6408523190933a640887d499c73f7c07d483d8d9220f48034cc990a221125bfc301066912562ba8573022a12525a7c3a520712d2e2b98577167f183c1f54b3980b20f3249dc6db030a0d7a490c21504b5212603190be9063465455447e78e9e1afa3cfc05104411e762ec8af48f2736641728d908eef13b45d447658cd218d4306860b20851d8e2eb83ce8447088c1d9418d85da06347f1469b8c1e0fba340c6970c4a17a21e1c59f04690ec630d83f08447010c01f80450b8a0ec42e18223094a0f0a311c37f0515163e2c786268c03022420380ac8bdb156c0bd8564883f05ec28d43c389463882111c0130c02088c6c88db91c3e165c3408e211c320f0c70a83830ec6385a1e1c67d188e101c70b83f107de13dc20f83c30fc61d7426b847687bf3f8416a4269811218141ef42238b32165c2d9802d002a004c008810b0d3619f41118da71b1a1d946ce85ed101a200c3cf885910c60b946cc82d7066e0d1c1348d968bdb11f427b83f10ec6367a111c5990b6616543bb82230cfa042c2d985ed0f260b9459c86228f271a042cb8e850f2620143f08c47080e3a0c1f78429083e3a041e1c5cb009a0f0a3c9c47d09ee0fc43b18e828c47218443145ed8cfa3a2c17285ed10c247c22f6c10b1671088e2ca82230476093c12385ed1d3e2bd473545ed8cfa042c2cc85970b6616543b290df05ae091c12785ed0c451d961768fed031a21843bc8fe28c470e74311879d101611ec23e84d509ee0f441f887648c472cfc18091988bdb013462384070bda0fc41f784f7083e11f490688308bdb3a541808e62844716542d9867d021616642cb839d17460bb417582d505ae088c3f3880d109211ec23e84d509ee0f441f887650b9601341e185ed1242311c1eb87930c463b2a3b2c3371d263a947618ebd06020d1c2038e611ce624ec2e6903e84470cdc179879f0eca088c59f83011d3e3a3c13483471cdd2cfe19b8e6b04d239741a38e5690c719f48f8477790c61dda59cc7791f4d218e1ce867d10c62e8a57ac301046d088e2e6822290c70bb417582d505ae376c6e68dcb05e60c041a38dc51b8e083c2e682470096181c83647778eee1f6e1728dc88eef093433e810b02ba04c43ba877710061da423d84d507a201c46e8469b8d3637723d3c5cb0bdd1a6e7738da900261a6a3b1c407188d1a6e340810b0b2e311c76b84071d9a0fc41f7838309ee107c76284d7009a20c490684788d03104c62343df880e0f7a33dc30105a918a63128c628c03387451a815d1b49164e35891928707165c2ca8429079e0ce600d83ee858b09c40c0835884cb))) (q (q (ReplayFast.packedGroup 6 0x4cf404c81eea0bf07341a14f798a9a1c0243ed05f1ef221f420d84171ef546ee2a59096a17b1d041b490f1217a46ea9afc36d17d14d7603c825ca6b7085c14151258f7244925a4c5530e09262e5a4898aa6b30dac1b68aa49e4f3c9479583ff1e4d06660938198a6af150c6065225812a0a124ecc1b9212d26ee9128c33055e2dc24c8c9bb13b20ac44c853558c1618d29a9c26104b6015c4d64b4d8c6616c25a4cb4905762d32996d3450055428639b8735265a428411c52938e8e4a4a9a8d2311ff54d2e08f8498a3cb15243804bd387020a125a4cb4917a526ce8bc89c2935b00ec03c498b935a262c4d94b4985662d228b3c73f22cd32e62aa9102987307542c44b75a3f20f3a5abc8a5056222425a6c2af1699262e158898a93bf277c4c449e1a3ca0aec1598b3a93bf26ac158899a937f4d449a549bd937226fc4e7499393be26f44c9499593c226524efc9df05660abc61c49e199720aec9a949df96ae0aec5ba4995932a27824dec9bd0562277a65ccc3f055e2dda4dfc2b1131d25a64df8cb912da0ac44b4535385662d624dfca2d12ea0abc5034995932a0ac44df535185760acc5a9534f822a13229a6c017004603028fcc01123f14d2e5b282af18314d2637f90aca68f0dac5f353458e6e1cd408b928ca68709c40504ecb83023b2a9a0c20b01a21184080533f8e8a0e5299ec09b264d4cee2d285ab0ca1307e2928c1e85f3051c17c530fa61e303299cc2b116dd3d9e7b486591ecd4cde2008e3e96f30ac45bc53358c4a3e62998d3310a354cce31290469d17387c1728e8a97df034421d4a97952e2e6c5f7836b15454cc628c84870ac90336066806489231244346532f8e5209ec1ae9326a65b017c97a531b952e4c6a56ac5390a422b524f2c20503f207fc4f2532b8e6e1cd433c532998860ddc55153278c2a09e2992c8b908cd29c65388aa0a647081c05e80faa64342b4233531f8bb60f2a931c1d724c54c76066815100c94c362ca930ca637310c551836f17dd2f660a4814717b1403e8ab900ea32f4b2c8cb4a9986ca0dc41b98a98a5b7075c96d5319945607cc5505317842e0a1a98ac53918194c4e60b92ffa5fe31c2536cab3056229b2988cc6305622d7a987cc4f05622d720ccc37125ca44cc0cc528783f24a1a538ca7115b14c362cb865094e30ac4538530b8f720cfa984c5430a5e321a81bc5bd206d063e0fb837125ca44cc0c744898e521cbc2d6868d091200aa983cc3118822e648ac8aa0952f2a5c542836717152a5e1b88365152d2b6e1b8837315b54bd639b87290e6a1c8497a530586c20e02981c61307dd4c060688466a5ff0ac45b152fd978e2d0e1588b428127024c04881eea5f7046c1a482d0a5f301741e752f78586457297ad07b04714bce4f5812f142544f60ea913ca5e34b2426752b3982e4acc60652ef83c20d82976c2170432244c93e8902a023019c80852d983ae4b62853d0a706314bae0948af09fff14e47ff5175842e085410c9174a2a70dc48a952e98ba617fa973c01f079d4b960fb837107293cfe2558f3ea5c7085412c52e18b42169c32852df8a9a404a0c9c193031e10442029118a5bb0c54189815104694b6e0f38102a5b3079c08052d780ce058a96ac48109c54b4e0b5836b20994b4610a82190625419e32590669b8704bc0538dc2a59f1204966c4e309be054c1e752cb874a0e8426f52c984320e9434585b0a58f08940a152c5807601f2961c06106314b06364817309fd4afe23984d0a57b085c10a925aa48b0d1c1685199a48a09248cc500b840a1d1c29b900b25770ca48e35293840a0dc4949529b89ca4a6c26f52b9a1e21fd63fa911aa56f04ac52f487790ee064a95ac3d71eb94ace2228c0ea5631b1c1a046f18a7a1a4c3784f7d8f620bf26fbc41307f2102c7be90171bed43269588ed2a14f432485352b184823992955c24d047e39a2860c74703fa14dc80591868aa31544860483d8ad620f2953c127254d1eb63d692aaa55f06dc95052ad8afa20ac41387b125571ee417c828f06814aa60aa8318a54f0ddc9434ac9a54e2b2454252a7824e04a45df4ac982562b2241ec38910794236846857ca54b4a8432e92a39c3a1e5c77252a19dae38641728e848f2f0b9474445d18f2e174294fc1d50a2d4a7610388b8a537053c24c52999da609346d0476983be0c623acc06f0ed21d6294bc011079d4a4e29c9292a52b1d1c949d00b0fa141c62a48518993713b464d4cf9a0e233e2948cfd702ad434e5cf90d3174d4a3e230909aa51b046c0f74fbd9f7a37946ef83ff1bc11b8637088388f3f007403c45d18ba21e7a729c11b1ca54a2e0fb837510cd49d607d927501fd206e40d87c8a513464424c515582da45548b641c7824e058a0cbc197038e0662943c53b10fe40940cc47838e7e1e0a942caf3166e29948ac8b2a9f870f3c06b829e9e8749ec031864f23dd3b2e0be8fc49d8b3f0c7a286591e853a0602f8236847b092411e8d949c170b947054e159d8a38541728e809d73406418c4ddb9d72376c2008ecaa5070154273528195de27dc0938a5aa4ab495475c840d1bb549fe6348c7109da28ea93ec18506c149ee03182349b5336541208da48f271e4c6d45279987e28b42768c38a4ef1ca439092609ca70d2416b4e4b978e2b6464f9159195d3926724865d0cb6394a724ce4b0cb2) (ReplayFast.packedGroup 6 0x506c204840b282e129c23b88050fc20f046b385c11ad1506e2b7856d0ad2116c3fd87570782345a659c4b31965505e20683f5282d32ce06e85b327aa1034204840b07ea32cca0b9419875a414c23b54178b2e50542e08ce11b0e35cc8fa8d82a82b36246728d7723ea361223bc56b0ada19f423b4cb39966504e2e08d36a7ab15bc2b4845b27aa0ea2659c039006e16742cd85671966338467a80f301da3f5c871541181e622e221bc03b202a10dc04b850b03de03cc060540f812e00aa2a2c6e30a895036401880ea81720543f154098122025c3cc43db8ade15ac30283da89e7057427951f78ade15b48fb540781120f72a02c49d0769500e08a802aa8031d4c2c153ff80b201f2337cc4f188a31343a9866ea7fb17141db53fb898e4f12421c7ff10854fe600e822b05a101be017806ea52b1d0c2be5179840a4a524d9c9b322f231342268c44a7ef0e3c3538738a7eb1a7439782ff04360a92872c62b21c94fce32293b68763027c1d853f18c8a19dc33a85d725f2419421e8611013e0fc42ba864507223f2c840911527c21aa4369868ca7df136c45c53ed88c6033c09e93e780c64f9a9f5c5f90bea16c29f4c6a50d713ebe7d78238a7cf178c1e74e7f8d5a1392709ce1305ca39fa9f2d11505a549be937813ca7c7393c71f83fd1c8d4f6e7ec93db07dd4f8634386830e714f7e35487390d0e139a9eec69b1fb24f6e06982a2a7b3130486252f98ec6175c97c806302794f5e2ec8236a7ab1ffc3eb53d3826a04dc84953d1a2f60d027fec74f1ff94f3e35186a10b613ae63228e6d8c6246f25a6c62d1699382e3588eb89b73154c2c14bf98d4a1ada585c7490e011f6e3ed8db895d3382c7364ae180460fc24f0c4db00c20f424ddc6a509c9261e2e183ba92fb25f45748987055e2c2a4c8c9bb1321277e2ef8738937f47145fc49bd937e26f24c0c9e113bd25f64c082bb056225f24c0cae10566260298fc849054a193c98f53cd8ea2161a9e5d1c10056424c02b82a4854f0854153407b802e007c03d4bf998360d945fc52e78b4a4b9a9e4c5a125f14f1e02c807aa78b01141da505f8f961f1c3d887b920be0bf29e1c5590e114f06394871d0ce13ae60aa87b51fc249ec75c53bf8e3a1c9c35b53bd8e521c7433a53bb8bf217d481053b98ea2162a9dbc5fd0e9e19da67cc5d70bfd2996306904294b3013432c85b5049a33e242bc1d902791f161eb86390e7a189429586c50cbe215c3e287f90a02073c2114a5594aa29941588a588bdb17b49288564a76b171431a4af995f2296c1b38b0498872964586836f15ed2d663a1873f18852b9e5ac8ae6a76731cc60b837515613eee08b8fba9fe718547f950a3836a428a9c5c74d27154e1e30f9386a5ab1aa496a50718d9e41c2875c63d21d546fe35491bea41700cc90545518d9e154293dc5e324f5493e309924e89f715ac27d47658b821d92941c05925053d0e2ee8f42a76310bc8f753998cc24e629d7cc7118de14945594e059c0a3806700840b08260fe46f753ad87f23cb22c4c20b0b114eae00a801d00f9174e2e985c30bfd4ea628381869ef703d41454e019c020fec2068f7a9c0337d41fa8e00a74f2c6c58c8451161d4e9600b801f00f94e8e02c91ee96ef2ddc64f4f83895e12b47c14b65a72a4e8c5b282a918314e8e15682b716a54e862e291cea6f7176c21a924c9bf70ff46fd4c9d8a5a14e464e52ab813a14440c34dd39baa0fd46e9475f8ebe37325b8c2a9056e2dc292cc66501fd2aa65548ab3088e2a9a81ec20b08c240f264dc0cf01f52dde5bb8a4d149f13a45274b7789de326a5accb5905520adc5bb4ae795ce2c224f8c9ff13ea0ac44f84b2f89d62cba416c743105a15f2580cb0116153fce2ee92589c5b176c2178650875f12e41d74da9a6f6313a3afcea308023a9a028c0510ebd36569558da8864f2b9458382b11655093e7f9832709423b6a123c5bf1dc909167148e31094e38b2121c2431b4a36541228d9a8487091c12782431cd1091e72d82471d394e7e76a83ff1d8d4e769ce84bf09523d229cecf3709563cc2851c0410986428a9cdcd9d1d5a091c72e53998ba64e5e2e085fe94070ab45014b59987e0ab45ac4b0196020d9c5324ae796660ac4573539595c62c141588b1a96232c3c58d844716214e4e51184ef18214e4663384eb14713ec67d88c4c97df191c80a8beea71b4e346d0538f888a316a9c5c5530b1146561e591ef27024e2c2839194a71b3b4c1238e64a65b0864996538ba3de4e0400e8498a71300e425f902ea6971a2c9a553878b7a40ea4f5c6150ca127964f589e4a70b3064606938388a2305a98cc52518f1446e223911a93cb279498c53818e5e176c966931ea6ff08140fe8a389f633ec463852898e6e1cd4944537d83fa07dc4f3537b88963112713c15d1c4d4de638a834481fb075c0f380fc9ebf3d7c20483f71ea13d7e7af83f51ea94dde13680b5050d27ae4f281fd03ee27aa9bac11f099d4dce135817906f60d7a85ec52b217921de363816b10ed4dc6135837d05094dbe362816d0a5e13fa9b6c72902fa4d141b0487790ee1bba9b5c0f521354da623390caa6cf0e9400c839f00524d9609c84ca8fe31fc441447c190fe1f04882536381c21582998c17f26614d862428564a0370dfc80d47ad8f8e1ee482f87aca67b1cdc39a861504f2)) (q (ReplayFast.packedGroup 6 0x1bbc30f8fdd18c51b5e1d58c390886312c2c185470ade314c1d584431896162c0eb881113761b5c0448c390756110c6258811074220041d584431896162c0ed8c390b06151c40880890ace1a9466187fb0a0a0ecc7f284349003162c0ed85830ade159c49c86a51986141424586410e711b5e1d584431896162c0ed8c390b06151c2a48811011215bc2b386a51986141439c93550766311421acd3d011230e41d584431896160c36b8503100210d2625c75107550f062d085a5078e0f02314cc650c52311a408c3ab0ea215bc2b68c55075630e422185830a8e15b462e83ab0886162c0ec8c390b06151c84d80891a7a15b41d98435087a1e6432189928daf1b5c4088d4e87bb10d424e83bb008a12bc1ee8503096e128c678417f82fe00aa26ec4af07b910d625984af094635642818d5687cf004c6cf43ab8ade15a462c8c390112159c2b4844307560e9432b848b125a419c1e084d9078e1b4c2d883e50f3207ac0688739139a1d3c638845518990f068338439087e0f940f38e7f0b610eae2b6856918ce30e42218cd507561cbc39484352366138a1d5c44319aa0f1c1d08c39011215a41d5892d0da50eae61c84431962079c3cc83e7029e33541e483a10756022469e84dd1b060f0423b875d0fb232d41d58d3d0ad2356c49685bf075a00b401544dd8886335465884dd0ace07a439c81e70f320f1c1d08fe1011215a466e8a3917b631343a78c71208a1ad49c18c7323da0c946254cb58ad2313451c83b3076e3f7c8e7923701fa2ac44e680a7198e057465a4cdd8ad224b266ac4e109be079c397843e99871a9427181d7277133068808394996744cc1ca4ae195c216c2658c6a509c5315e3a68db8989718946a44c3998721d4461c8cb1088615ac84d8c4b0ade15ac62b8c151396190c3cc83b1055e41945b04c4b98de32cc6254cbb8ea2426a658c44303b2162c3a9856f0ad632c462b8c4b01a232ce22a89ca996315ac6374c398ad615a46364861a39e03fa1e0c49d0781210e0c290e890271d342a48c3920e120461fc8d5c8daf1024253840d07ea12fc6b88cd519de428c6b746d38da61b5c2d8466f81a210fa32ec0450775196e2df90528caf15b42b48c6688b302741f844378baa1aa42d843c19b060ecc2538d5a875734f41d583c10cae15bc2b685690cde10dc408865b081e12bc22c865d09e110de2b685691aae128c21b84f0902319bc0448d3d0ffe200625b84a3215633c23ffcd3d198a203c40184771a4d196e6c084a30cb519be1d586570ffe187c2f384430cdd1ffe1d58d3d078234441d58413081e02243ff8cdf09820eca3ffc0891fbd0f062db8cb087570eac1e080891fbe332a3fec7510b050f061d58089076e0f0232ec7ff1025196e4058d80886f503423b43c1875634dc69e83c1086e1274662849d101e200c23b845d9a4e130469644378756431469b43dd896e33ca1e0c51d08224314266856b0ada33021d5cd3d0b6e344421b8d11075634f467283c1094e11dc402881119c10f062db83c107ba35da1e0c5b719660f546c285b71b12505428185a71fce33dc01c865a875734f41d5840d08120f044008d1d012e1174696860f23ea349a22ec5b70ade15a4253905308ee00b401c88051a5a33ac3fe81b50cba117406043c19002347466f83c119ba129c405c477100a204466243c18b6e140c259865b078200e42618cc6900316dc1ee4609901621821d5cd3d0b6e0eaa1cdc56f0ad6023c304839a88bb037422e47fb8e9e2fe222dc75117f1022669e85b30b2e022422d8cc319d2170c2e284430ce6195c021856f0ad2210c65d87fb08b2117420783f901ba34b468e8097202a47d4060854f1a4e152c2518c9e8ff71fec4008757108e47dc2f98d1704764ffa421c56f0ad203a4126845d108617ca674c5c51a6d338666284af094612dc6c48d85214633da662c56d0ad213c2661c5c50b86110c69b8ccb0cae104c337c56f0ad219ba660cc4908fe312a22dc0890b8634ca044cd111a7a022422d4cb388120eaa658c40b0755116e22d84091a59196e2b68569096613ce13283ac88b716cc1d540899a7a16cc0448437881a0eaa044c0891a7a16cc665845b094e414c23b802d006600e4402875d0fc21f648fb83a907ea16742cd85970ace32c465d8ceb1a2e347402c81b5012e405c015810f086d116e69e8ccb0b2e16cc69391f51a3a0f761fa83ab8ada15a425983a904cb33a427840e58ade15aca0340899a7a099404485c107560f7465d87d50ffa1f4c3ef85970b6615bc2b4803320a6359c20583db08b603946658d2723ea34721d5c5b3197600cc43290530756504a1eec7d910460f746628cc1081612e42a243dd896616cc6b3840b07b902262d98cc30112361c20484b907bb03a49ea40898b6600cc8298d830b3215b42b480891fce33d425f83ad0fb2205427940898ade15ac2818d7307ea21943e987df07b60f746c58089011e338413f8d4084cb099469e43c18ad6317a132cd67081616642d9856f0ada32cc024805909660ea43e987d90eae1f7c401882307820f6c23b85451ac635846b282650cb53f9e261907e996732cc8b4865a84cb130c132465b9ace102c2b7856919d63f9c3ea87fd0cb611622a2c56b0ad21512a09c409282d414e25394189ad3414c1d64d67a82634ca659c56f0ada0374659804900b2) (ReplayFast.packedGroup 6 0x13bc5df531ba7ce4194864881110923f240aa84e309a63d0c1c8844324921e64a03871d0d7a40c413e835d263638cc63154078e72143ca015087932e3f242ef8ff89abb2bcc4cb88491f9205542ef84e327ce4194308927107220adc84392411aba10f29b1c6f90de61ce26aec07f01f24f9c02c92c5268221247e481550bbe20446958ff9260e3f9c8c2817b182e306c5c78be7144630346ae8c14a60f4d8c2b25087856e2bcc4cb8fc90bbe4f9c03f8059258a4d0403e803d20ca3fe484390c984fa070a843c05900fa00f401f84d327264c1a6aec1ff06da35725adc1ff040a28b24cbcaf3072234ac02c915f23de0a940f081d9019e421c01d803f132e2d6c23590c895e72bcc03f50c9a192039c20689c2a8074f8424c53ff960a0abc571509d86f642722efc5df0d6247ca9a1c18126852b160fc8525211914c629085390a622b129eac0d108c604029d1d27104f14e0e59c8286a6b3013c6878d75883210046ba50478a7607e48234af395e62d926e2c5df0d4a47ca59cc619069a09e2579caf308c649743fd8b38932f265c6e24ebb8a6e14c45964af396ca01641d0874f1d7619dc33a85d724ba47cc0688af29d77190c9d14af3a1a2183c3a792c5274a4b6408093eb1962076c3438d8895db384c75d4add95ba2bb2474c0592589236647488d90562237a56ecaf305622b7299ac60b0c1a1ce2913c8df11120abc46c4e3795da25fc1578adc93571654913496da66a26aa4b3c96705720adc4b649ab973638dc4d55335a66a266c15c8aeca66b0adc15d897e98830e041414c3ba0c216c430882a293ff2b244f6812f142925d64ba89fe945f310451784ed18754ca67af8f651ea6105c6f452d38d4e46b2954c7490d7d157e281855ea523435c1458ff907014a360da85849d67102c1fc8eb2a44b457c9819224a48f047c7f04f3987fe3ce2912cfd90541483e137828493eb13bc654497592ea0ad4516496792ce27d415d89fe8907120c8fac14f1961479e1c0828aa3c325a4277899487d303541f4504998fa412452351b9978e114c4d551b38416040271bc2b515e52b6e1b18a972366442c71b8adaa3670d8c54b9329221638de36887549c6746cc71984b31c6d46ce25a84b71eb13dc68af8fd894cf299c547837518853d9e7b88f66a2ab1ca41504f319e62128c79b4e419c8212bc71e4e55896a12cc72a4221851e181c110800704cd41262778c8c841f083c4b44c338d4e0c625b8cb7116aa0ab46194e5fa66215825adce5f04823ada4e0c5a72091265e1208dd890d721ac4cb82ab055227024cbc997056a2d6a8a2c0d101960fba8a1d225051544d638f872f0ced4496318828487d30fa43cc511d8ea24fa2880c7490e061c9c7fc50e9819e0a92111c22307694346068864308c61e623e2c4470f89428e3a8928ea0ff1ac49544dc99b92491a838c27320a71b641b0504984de400a7f3c1ef01f201fa1e1c3f1106e0f0a78cc6170a120fc2763c42927cd21662fc93ce906f0ec483283ec8d031c9c38145e9846e41bc02d82a2801b135c2e58399094619f4340800d00120f143f187570fc2214441f88370bd21a5a1c1c38308521fbc0088013241e0f3a340c67d0b9616ec26b847b100a200c3ad88590d010e7621483ce801f0e7402684d7001e203423d4e098a061262703c225054937d62a190d11bea187c3c09125050937d60b5836f032936e62979154951f478454c9359151d367e2e086690c69362e1618f189b1315d488e4d858a6e411a16cd11505b1360629f92d29aef166431a41c987ae1b240b990f10a0220740e487f708450d0613183409ae705ac19f4d7189a649042674d6f8cfa042c8f34d6786920b626b0c03d2805357622893348a0315f489a8500966f1c541a14b0d84c60cfa581d3e70f692bae02585b98b7248ba533cb37161a299c158836715d609ac581490f8d4e1afa122d39d048922d6487890d005522ce45a88b30055356e208840f1be90fee1fd90491d8d0fee1fd840d1d65352630783f09a8317dc2fd85b099ef4a440f744e78e4e139a625c40b189533d6674931699e7450c00142478b72091a678c40d08323b52677c4a10966381a674c5ab0b3a18d2672c5a90b3618d2670c59507a10a9e10b82a699bf08249dc4cdd8bfa1d3c19986be99ab0e3c0a6928d198f1a9c18a4cc3a24606ea65ac6410ce1314e07180ac98970e9c440840d081238224c5cfd7007a04fa3aacb4d0e05084655b8c7f0a7631ea043c211010e1d52107c321131501461078050987315d42bb818290cb4514432493fa3fa345249ec451252911f633e847c913b17148f64811a4f6036c9f348018d4a137a326c3910c9a1ce238bc207017a07020c1c5d7079505fe0c1817e8daf00eca074435824e2ef21eecab11752049c51c43c18da616c41f285188757061436d835c83330cac0cc41d18bae47ca044c4431a7a022461c83ab1022312c2c1858b0a92151c0eb81d90dae07441ee83b30f3210ec397864b0c8e190c9aa83a109c610d4245891b0b61074636b83ab0886312c2c581db03b2075c61c85830a8e426c40880890ace1c5c0e8893f127a0f0238bc89d11360f061e087170e5e419c24584e28e2f1b4c39c87990d520f942d841d18dae0eac2218c4b1872160c2a385490a3a430c22a8aab1822319438b81d10e260dd48dc878710ea)))) (q (q (q (ReplayFast.packedGroup 6 0x234445149479e6223b41538457089e251a469c891111e0d9c44348d188962262466c8cd12b6234c294894e919b2534468851f11992536292853512993dde47988fb06d223c27b9c71d212d3d26223845511310a9e06d864f054d3cc647692bd238208548af8217203a0a7c0ec8721233d39d610b8db9850a0a0c30f80a31b713936318934d262d392622891789c87086410b837d211538ee36787049c0f0b9475845df8432085c1bd85de9bfb02f49ad4df9842e449259bcb3705f923be0c288ee99cb082c43d4b8b8d4e0cd2565cf7124b525f6164836092eb193c98149678bb2095483e495581a247a24a5cc7326122ac2497c6a30bc924ae44988e111ea24b448d890b126a114c805492786e62b0248fc0190daa1b649f5491d8966128c7c2449f895e12b424f8f8691df086410b86db06c1233e0fb81f51121232e44688911116229c44791c3113d22de9a6935a90d721ac4be45158a3614543678564916322c41b98371159522c65e0837514fd22564b389748f87170431a47bd8e9e427a2d6c7290e0916a635383168b471b441be90828b373f046f144758e4e1c121d2d0b71ec23d5c1fe8f6c8747111473a43a18c8619c21cfc207017a326a0bdc0cf1c0d00a60ec90d680332e2c00c40259efa1ef200cc025210e05ec4aa8169004a00a41cf8019074a4d94843817b119e16a42d1859b0b5a22dc0128029073e00641d2894b027604a47268e3d093e38ea0bdc02502f64d9c458417b804a05a449740259716249c831892f112a0e8c2328e491716249c01280190f8603040c4817b1256247446583a1123d0e8e5c588ef124d0e861d183a508ea0f5c1d084b51c852e362678562926f3cc425984a11e9124ce2338471124b03442204895a12a24bc44a892487430e7c1d083a3074a3dca44ac8ef116224742a3849d08ca392449588cb123e22541eb80a71bf123be3a888b10aa6151c672891d125624dc49986251eee0f5c48f8b8d251e23bc15988949bf30e841d183a51bf2135c6fe49259716249a465c8cb12493e561ba916f2266461a7c7c8430ac122c67c788b09eef0e841d183a51eed3e3e2758924919715544654f779f2a135c7c74f739eee135c7b950959716421e493906389da22c2420c3d71081416635391aaa0ab079439c43138d4e0c4a2efc17906b1143e2ef850e8f87009400c87c2a09f1e6c82a50498d4e3372818c5bf245d3f9e393871d0d753f8e34086b89ceb148495c4e4b836e133a724c3a10746190c22f84389bb709ec85a4d5d83fe24f23c6c14707121e348b74d2b87fe3e42605cee11d0e0b7c74d41c98a4207220bdc54b02f52e3632783a10746036c2204b8b8d4a4b2a5adc643087105ee0bd916095e708141b48f9895b7036c73a4a998b2a16842fa8cb4951f1a9c189909525b9299e7e4915e9023495c6ed45df86ea2a3a287ca8f15322e320c6c18d0a1e2bca2afd17b2515143e03f874f019e4fb49f8931e831b2bcc1c88d2b00b206342eb925d19f237148f9915f01b6193c2cb85990b82418c0aa927121ae4b149d5828b05ae0c5482184e30a263f9c3cc850f07e1144e289818706fe413a1e1c6c727a106365798059031a265c067807e831b01fc56d903127ce0164579881110923d0c7e490650bbe4b149a0807d007e00f493881550786138c5ad818d02021e64103861b25223fe46b8827d14ce157c9428e33254a2bc20c6caf307862b6c4248fc902aa177c81893e700b234ac4088f4320ca4b1403e803f007a0bcc1c88ec71fce06347bd9291034a21f4587418d84fa063457782e185c238841718e0c85c30b841768e8c831b3ab47588e7d031a38425adcf4321b12b6e57988491e863f242ef81551fd62b6c2714997a2be47bc15243c3932e3f242ef8ff907852b6e86c901887872b6c4cb88491f924f9c03f8059258a01f401f803d275649c45798f4310222d6c15b8b8b02021e647248207144e45241e14b8b909205542ef84e327ce41942f18215072234ac1d08ec701f207bc5c5826b04de061c24585c70b612e2e0aa839103de0adc14581a510fa30325adcadb132e21247e481550bbe4f9c03f8059258a4d0403e803f1e86204457983911a562d6c5c58ec701f207bc646887d1aba4c1a5c5c07f258a0404103929096b72b6c4cb88491f9205542ef84e327ce01fc02c92c5268201f401f803d24e22bcc7a185e31022085469583a116b62e2c92481010f32081c98383c30916171c1e04b8ba7ce4d0442481550bbe34ac2218ec701f22e2c4248155072207bc9f3934102f6302c6aec1a50515302e43e81c3184641641b1832f22f12e2e983887d189d2d6e03f9065142a294c1c88b5b145a4aec1b987c704d60a2c3dc8a2107021b1c1038fe303dd2b6e4cb88491f9205542ef84e308e64f9c03f8059258a4d0403e803d24e22bcc8328f4310220e4469586111aba421c56d851d24824c1c13e8635087a081c8c292510b32110c80c81650a0e1b7418a873906361cec7258b5b0afa20cc3e78b8b181628b48e38a5297172e2c5cd8bcb06d245e2605cc1922f2461c1b28c0a9c9730fc6048a51178e32b465791870d9243f256dcd2b15e6265c7e485df00fe016496293ab00fa00f401f8d5d210e4c6c9f3906521920e8410a85e309a618449a086bd2062392c13e940725423b1c31a90490b322b6c3af5407942a) (ReplayFast.packedGroup 6 0x252600c9044928f00648144945803240824a1c0191f99250600c8fce923b00647e2402b803200aa2d8c0190b61245e3e587c70f621ee459b47db8fb63772486c6870a0a126a483c29b050d0c7e18f89608fcb086410a87e49167009c00f8023002e22cc2768940920b4fbc3b149018e5219da478c1e320a923b610c8215186520ee2cc883a91b312bc48e48418a56210217ac2f511b123ae2218c4a91cb1b3c7bc48e3812a4cba3c2c5af0f091da6354876891bb05f44be48db8236359a46bc6a11ff123563a38b5887d3191c1f448d38112354a468c0891af9232e0448d22918b022466c48c3811235aa45fc0891af522ee00c828d0186424a45bc5db232921de1b78876913f07e484644898b5e122241dc5a125e11e665f7866e833307f40cc47858d56403a3b4c5a1259d1c1e0f992a68bbb14fc64e45518bba428227dc1f722a511362d7802720ea093c49142f785ee2462099c89f02660ace061844d055e0acc48b444d96ae030a099cdfd02650e260688798826704cc46380c3113e1e12099c133116d08160138017027104ce09982050e9a085c44f838926b60a1484d833b01461d342b880c3051a085400b846101ea3f4c99d82590d6642b4027936287130e24226820502661d3410c82172116085427d825d26d64d6a27dc8dd06ce237a226d35b0476081444f81330e9a085419d936b1b290cee2ce85a50bfd0bd645f80c2852f1d343834295862623f2102c2050432085c099908b052a231c41d8902852b081410c82170266422c14a88c506ca230214ac219042e04cc845820506ce0dc44784205842e04cc45d8205224a23f406182b11201081610c82170266422c27d8219042a0a54774855106761da410b8297050a0814099863126b6028c48688c71186245c0ca902512790a5e10c8215052a3ba416180c30562227c47c42958aa21da4102844d01860a5414b856902660e2c10b833b05860bd489288ca840b08140fc88c691971d0c47c47698186245444f876891770c4c45d48c3918e14e448648bb9176030c44f88bf8552030c15689169177030c14688d9113f37e409945518266030c10b8551122a0a1431887698562257a2a8c5510266085c9ad8285014618c43b488c7122e24340b581f90a7224f44149023032a20ee1b588f28ed3028c061876906ce1e1615888d48ed304cc061859d042e005c15888d5128a44a429c895d1e2a153478b8951077612cc78845518432085c099908b09f7240c10c82170266422c06182850c620ac4482433d8a5e45ba153c6c30d8a1b1c97641338266009c00b82a711f613ec46b8371027222f4093833c89f723ec2ef890706ca0e22153c2a70bbe0e241b98f76854f0a9c1c4433d8186085410b8e25051e388a153c37306ea2302149c753106904ce0998219042e246419e84fb120623bc1ac82a70bbe244c0b288fd0ad6154446380c3004e085400b88f3115604e40f981270f1a0a4c71145518a562432189c219042a0c4a27dc219042a13ec47e831386660c4a27dc44d058623ca226c0c30432085410b8f07051e3ba219ed35b12320cf444880bd118e0ddc479433d92320cf42268902867b03749ad85df269904ce099833d1232240c1c4844d86da23ca1c4c2151cba030c10b828f1ce10cf619e82a901850cf609980c3051a23ac46e922726b6028c3a080bd11c622fc0fb8df4863f13b44ac42f78a6e243210ece071cf904ce09988eb01860aa448c41338432085c1ac817905ee04cc4638373118104ce0618219042e0d640bc82f7063e0a9c19e821d11de0dd4489852f02660a0c4778913018608541c491ff089a3bec15582ad1122245c868890d07ae2442226c59d0b5618d42b0846526990e2610a8e6a867b23f41ba88c2863f237c1ba88be85ef030c18f82f7043a0cf218fc2a7018623f415488da85ef0854153833d05ee0c7c19a8eea867b086410b835902f223bc46f88e5117e1d040fb8e7485ef086410b835902f2230400c8215042e08641ac817903c20d6c39488ef018616bc2ce85ab0b4a04cc77c82f71dee0aa4489890d0c6a15845708ef307ae244422f879885ef23bc2a1852f128504ce10b8132854f086410a821706b60d6439387688393224c03588ac818723b410a821724b6030c47682a71e62251c23640c391da0cf406192bd11a220ec22689471149030e19e88ed09f60a9c10c8215042e4af48e0901d053e1cbc31b8729114a030c0f081e722ea0d843a18891040a223c446856903920bdc1c488a71116232c18e91790a4614cc2a84389840a0e241bf888b110e0c74161816b22f21e1429a8525113e154644d80e111410bde1c48219042a085c78f8f1305ee3bd20e4c891111e226410b836311a60da49ad8285114e488c44b85510392228227dc4fb12151a7e00f801700f113ee19e88ed12920aec3a382a7042e20ec4a384fb06c60da41b3896311aa4d6c14291c12446251431b85510392257227dc0c70406085410b91c1053e1cbc31b872903c2079c8ba890109f60c9445d44fb8e8e0e143e891790f9a14743fc842508460ef41ea84e50a32255c4ae869f029613ea4a4c8ed0576086410a82172382407414f872925de241241dc2a7042a085c80e8948867b3cc4476894712be4af445182bb12290bde19d82f5867a0bd417b883a928f085410b901c91a33cc447682a7128e)) (q (ReplayFast.packedGroup 6 0x1c142b8838b176a34042ab8bff0292323c28e87350e5607b439187010c6209f464682a305622db20a4c365070a15c42b98c8702e61b242bb8c770aea320c39a8567148a05240fe91870f9a1f1c0e991a50f7243dc5b645578e5607941ae837d06f613f2291cd1f09f234a228fcc1f153913f61c585710ae612a46478c870a5e2af2254c4a91582148c55d44cb99fa13b45248523148512a6292853b19150f666768ebd1a7d0f5e1eb853526310f5e55d851f156d0e2e1c583d70ae215dc1ec83f707fa365c254838b07b20f5c2b8857708ce10141fb855689530e2c1eb85710aee119c254438b8ae615dc5a5838b07d50f661eb85710aee0f646a8840909f90f661eb85710aee119c2548d6d1992104466b43d79a2a16242bb857307b20fac1eb90a9099635446bc84090cd235b21ebc3d719ae19a42088d6c8b1315dc2b983d907d60fdc202840307fa34542c4866907ae42a46af45898e6a1c8c33a8d550aaf332466d43d987b2167c2d585a718650f66391838b07ae0f642658d7907fa357a265c41508063542254c4a9081e100c6b644a99af20fdc6bf43d98b2e16ac2d390a919690f5e1eb8ce7080a35e21ebc41b0806335a1c5c5970ae615dc81683ed1fd20e2c6af841b19a10e2e20a841719cd0cf635186a10e5e30cc8de431f8e9644e217bc5490b1101de0098076856707fc093853b22e245ba14ac53722f1081693d87b48393316403dcc5509da28ca028c10b095211ea004c009029e1382011c8f5040a01ec10c8027002e008c0288793027204fc3c691a7114501460e488e080470a54159874f00a2190c0118675056618c42bc820512550a9e1408132804715e410282b30266008c00b8669262e03041bf892a852b081403d80c9842a0322102c2b3042a08120acc0c3042a05641478e5a84070c84195829483eb22ac18e88a883271a9435d4159842e39ba09dc16d067904b65fc871d246d03266ca88e0818b22cc29b831f1179022629786a880a3014404480c51222008c013801f002e112445a40c58996022644c80c5114a014409d88a30ea6022444585df111e224409688a7113203144528051088616742d580171972443444d83bb112e22843498df72179022644388cf112207d4443812d114e1d04061889901920144044813306c60e2c01185ab07de225c22288a3110a080c44d8547114221040b6881d10421fdc3c487cf0f1e064c0ac839484074d3444b851d110e229c2ce8017093a04a41dd85631c0223bc30f8877111d07d644c80c5114a01442218897088a5004451412d91320144221812d1136315c451813b888a225a096c89900a2110c09980270b3a008c2d58017093a0fbc44b83bb088a228c2ab8813110e4d3409d88a1110a04a429f8e0107ae1bfc72240c580a23d2444b844f127101460fa82f70f5a04b449683d90996080c2b480c3018a04cc1b1838b11062444481863d11de390c48989190d3e05b4292887f0e7e0a9c0288f9887b3030c15788c680a3459c376882703f22b1430288390d220142096c7ad05ee07d444388a31112223a028c68f0fca0f6409681250b9e0142444c8ef114214940b6813306c6390c44888a711161d1c8bc86ed05d62b123d6c33705ee04cc1c082f71c9a0aca17bc2b303ea04cc1b180c3042a1eb4157878d122a0dec1bf82031206246447986c70e7e0c4c47e82c30bfa096c18d88ab028e0bdc95647ad8266030c451889105520dec1bf8889111e229c44586c70f5a0c4c44647ad82660d8c061831d05861eb43e841f58566237c011801703ea18c4060931683eb237c0fa478d81860a34155922683eb07d447a469f81860abc47942058bfa1a7c12e41f5a69a07d4449891b126a23242a180a71bad07d6102934d03ea224c491891b126a23243498dc283eb147400f85a5079e005c2ce87ef02660d8c06185af004e133c2a3849b13b21ed40628929119223fc456856b02da07d43c649d98186225c4438899114e22843fac7f51081237e159889302660dfc00f85ab042a005c26588f313b24c5c46f8e751b3e4d7273ac13304324abc88148df81860aac46f49d98ea6276409944cb855e030a243c487026a132a738c061232539ae24284c89cc714dc49e4e259aa606f2711c0db263d381e06c802a9037114494945018a0246b2354c16d2096206c94545019ff2410c4b1903883f305b40fc85008013137c3da86a905a900060008009026101962d285d90bae01940154dfd8bf2247c36981869bf30d3c1c04ddd8d9e1c0a421d017108530ee39e862522d9277e2a3858703ae03822f9c37f038517c60228115098a04fa2c6c5f30b1a17c22edc5db13bd006600c8c3a969b00645a64a9980322a626bec01922c5216600c8858938300644e04d61803235826a0c0191a811b5e00c86d68eab00643aa4ae180322b821e0c01907811b4e00c86d2886f006421b4cb5803232d20bfc01902fd330e00c8cc29af700649e54d6b80324f4a6b3c019224d354e00c91229a4700649dd4cd980324f3a64ec01921d9312e00c93ea986700648724bef80324cb25acc0191d952d5e00c912a966f0064833497d803248324b1c0191cc5258600c915092bf00648d4495d803244c24adc0192011256600c906092af006489649518032438a4a7c0191fe9190600c8640929b0064801470b80321c2a434c01910d1) (ReplayFast.packedGroup 6 0x290e37681a9033a25220f2c1e5182d27fe56489ff146928f637a86fb0aad28ce5e783211445262e47a81ee82c305844c54a29923a257c05049fd9282481a35cccd90d7127ee7868f0b07ea3c3a4ecd25324a127567ec8e04931f263c6f449a3a4e646f24c7c0e701c636d24c5c15f1b2525f67138daa92733d7c49c8f5292f7086c0ad81ef12861ce24bbc7490e0525ce00e8d7a835f1d1c0cc41a3835e068c0f746e98dd238624b2d06508d9256e1928c0c9293055c0f749399ebe24e22c6d20b0b1a1f5249fc3910536176449a49399eca0ff47ae493599b21622495c595047124a633480fe92470c04900491ba5c2258a48cc2eb1d61245630282389227044c01549119222244c4b5812f12c9244e094812b12ed24464b989a3024e25ea18bc8fd062d240e0ed81eb020123fe139861c91fb1c7c397867491eb045c0ab48df84fa0282374c2eb1dad1b9e37486e71f45233e15582b51675080e4a084e083eb080c0fa48c7a81613c245ec6a5259922d64be867491672c5458c84ed13ed22b64c789b90552260a455c70b05a9007e00e801f003617d46fe48a986ae09e2453c6d30a3d22961c6891f0aad228e28f84cc88972eac5d0844b175106060c088a182fa00aa44dcffd0929226642d858d8eb6163244bc8610ce642a48f580fe90c333242e288609127118c7ee4121829a0482448c74f0bfa427a447c3332295223606a80cb08dd087610e8e1091170c846c5427784ee060488348898b8a0062443c5c119f122163a690f29107017c02d81ee90ff047c345867a90ef16dc7e8486f86a207ba420c03d0ae1071e0fb832b038d20e643487c2904307bc6a98570903b20740b0815d1c1d20766cd815f1b2101460288e708bb701442ed450180a21402409c05127c91fde02893348fcb0144a0147ad80a24d8a3cec05119ed0b6602882d88c9b0144326479180a2262a3c7c05119a91e3602893de8f13014485f477780a249ba049c05101251d9602893e08e7301447d7473580a22992398c05127ed1cae02890de8e47014491f471780a21d92385c05122291bb6028917e8d5301448c2469f80a2256a348c05123211a3e02891168cf301443c8463d80a221ba302c05120f5177e028870a8b930144821458980a225222bbc0511fc915d602890048ae3014433c456780a23f5a2abc0510e7107be02881ee8a4707dc1b38cb3211d147e02893e124bd13a651584e9145112a6254851f165213b4593451f89de2cba254c9f913f613a44fe44a799b21aea056c051033619e2005c0511ce20f3a002c00b000a02b2252cad70951125602b8255218d0f661ba9178855f16842cc85fe83db05b456241c9a72213a42778a3680a301440e48a0c83cb304c2768a22839301442b885750eee2e920a4c4450391021e026808680a3014468c8c391a2901461578495029234bc69f81e51a52135c25180511a2607b43f1875d08f6042c67683c5898e49920f6c4a5197a01341578d2909ae0f6468184950a461cd40f6838b078a33ec68a85c90602094c2b38233003a49141514051894a32f41578d2909ae0f646818d3f03ca125429181491a5e482c3e9875710060e2c0288cfb1a2a33b42b381b70ae512962528ced092a0f640a48d2f036e00f46cc8d02894b0abc2bb81231a52345492e91eb099e129426b8d18894b0abc69484a50aea317224acd3f1a1a345424a851f1a26129c1768ced07b2340c29185df0fa61d5c2c48cfb04a61764180907d0aad177e2df83d91a060524697920b197a00f46cc81b5199a173e01b83ac8b1312542bb855724ba0e2c68c456784a61e722abccbd092a147c68983d91a06148c90587d30eae155c67d825316fd155e1c58c391a31147e176893f19d9125669482af829234bc2398495055d0f661ec82e31a7d0f661608d0d07b205246978d151a7e06dc24a8d290946155c6669265098e344c2df80370ae6147c2b38d188ae700448ad4557829234bc24a8d290946052469781b70aae34e424a8d290ae615dc9328ffb098e0074689851f1a3239cc3ae87d923e240b468f45679ad239ca2abc1491a5e15c42b98d8c8a471c8c39886ba8a3f15d42bb85d707a513f61458287065b09cc1c0432989fa0cb41948a2289fb27dc1958b0489f300f409c44cb8bb217fa0eecc7303ba28f21c5c4d720010abe2b9857507b22d3c69441e58cfa19fc6948d011a0507762768c6a829314740ee81490e560f8a0eec1dd06fe05261c581490ae6132a0eec1490716147439a872b03da1c8c2b984fd0a3e1c04318827d054607742928abf056229ba0eecc8905622daa0a4c38b0ae230840a485670ae2155a0a4c5230ae20e2c6108bb5055e2ffc1b281490ae6321c28e81dd03ca15dc0e08d4d205a13e22b3c5230ae20e2c1578bff18422ed42ba8c8306fe323c8e18be10ace15c439a81ed05462db439882b10552323466e8b208acf15c41bf8c8f06ca15cc64381730d92098c1a287b9148a1f1c8c345238ae6147439587230aee13f43808b3f0ae20e2c0a485730a46321a157c571071630840a48bb50ae6321c0f282af09fa2af41be91a306e234846a684f989f2352a157c5710716159c5b68c210a3a07941bd8717055e27522b3c72b03ca4dcc13591a309f905262b8838b029230822abc1fd14890526680838b0ae2155c5ff8bb50a3a1cac3918149191e))) (q (q (ReplayFast.packedGroup 6 0x365e7a58f3308163d0262ec11b03dd27ee62e80bd17121d3c2fa85f913f60e4485886452122374c13f867527ae3a047378c5495831d3c35d8fe71b2d27ee1918ee91d7a2e248378c5d017a03146f789fb050a3bac2218e4704e62b045714eeb8e9e36f647e86ba93f7317405e836313f6110c571cdbd163245e458249fb98ba09ec3a78ebd11262e2483790a9016a031433a930316ba27ec5714ee998ba1d3c75e80f511fa031435d49fb93f60a3c7778ef108163bb2765c74f1b193af662e8b890c560a040628e478e9e04cc6c64c5d864603145c48c5d01fe19a498b866d1b1a374c8378def0d761a944594dd384de42c262ecc5d05162e24333862b18ba04cc0628d8c98bb2e244b3909116ba2e24723874f050e17e498b80c518ba0cb42534c5da3d61d3c44982871fb2381407880f90cca259c848837b18ba374c9d1861926b2155a6e9c7330d4a374a252c4a522f139fe3a786ba9c8f2e244b390910cd247ac72383fb16b9391e2fa8669120618bc3158e7f206a391c6e285769cff49c434d4e7d94b62c741ba8b049ceb2bbc52d8b1925262c126d9cdad083236ca5aecb5d18192e2606286bc952b2a545c48b9906d62fb25c4d06d06e22e2254acaa120da2a52738c17d12a12fd66398c4d182e2fd455887411be91bae16891bf05a5118e6398c61182e2fd49bf8ba90d8e1a4c37540fd88c603f2660c7411981364e6398c4d15624ecc60b928b0a8644cc0cb40c5818a17f419a455f98e62ac460b855f1ce124b612e821519f51bae3a086eb10cd031623280c5125a364a738cab1220a2fd26eec7091bba1572494c28112512dbe59482a916dd39be00f8cb89ccf31cc5588ba922b231825b1cc1716c60aa458c4e518da61a32644cd95191103160628631066a17f45f84b21964222c45ca4e4d9282138a49cc50f22f103160628133066a1d3c2fe8e4c8ff7076c87f91c51271031619a85fd066a03146c9821504b9031619a831b00e623a422184631b26242c97383630af245e43fd89bb01891fee01387fb02ad393619e86b69b270cd419e8d929c9704cc691908297e31d2c299478398a22fc43c18aa6842315e48c48210921b24342694c4394f22e3c1ba8bac9583143c62140c9a74a032229ad263267a0a1a299d1b10d6d084610885330a6a2b026e1c62f19b2364e3a786b699ef1d3c315862f19f517b62f6908891d31d3c89a86b6854f370c82e8cf683b7364c51840fd8e9e434481a8643112623a430786771f96076c2fa86b30aee391c07f82a701f9391e93893a50da60fc2717c0f901e207ba5a5cb4b0aad389e69185c89c031d3c54c4dff8436056c02b913d110537f69a282d09bef00dc9104def9b3608fc72d4d5f99b23fe205cc34b05a5027604e83ec816702cc05c802a92ab357c6d148e9a7aa40d447489549baf3da46f484191ea51a1e20584131bcd03f6369861715c20fc480a8687003603f465883d09ba74eac2984dcf843608cc302c15b0c09228e93d85d725860f42102c38f040a228a62ed02b18b90816102907e9b873dfc82e8df29b7b2c7458c853b14b5070609981c1038600f46a94a618a4214e4530435b86be05f4455835a98cb0e3c4a1802b03de046c18c4b8b88ca158222cc17f08b10fee1fd8dbd1b9d2af65c586b69317311c6308c65052a30421fbc41107ee10246f748db91b6262a4a4c4d3099e069428385608a6319e44a4452987ae321c63d852915790f5e29883d696632cc42968a628f1b1e3473f85b08bcb1ab42f24dc18ac2392c2ad4dbd87f6374a5aecb5d05522c3a6ddc38d03dd36ae2b38691099d365e30e88589b2713b46244d8d90b21aea6c5c3ef1c09003e251800e9b1319fc76b4b03960641fa486c90d099d36168d887e6929712944a54d7f94f214e45d44d7b92be492a6a5c0f31a9535e63858c4a9adb079c7ed82a49ad305ac44f413da2e604f2673cce7178d359e69082589abf08fc7334d5592860cd26a8d3610ac1353633c92c49a9703b42b3891c9a7f16fc9c38ee695770d8436a8aba9a7312c47284d2f812e1102694ce1515da499c3c94d218bb21ce268fc765099d229e45385569a330a6c12c4d15a1d2344e39787210d75343602786909a071b5436c8d409a03491c7f54cfda07216225a7c5d71cfd15d61c685570aea2d3a67dccd90d6d33de1fa8dfe99db02cc6b34ce794a2049c56c4cdd8db649f266dc6a30471335e0be81ef022e0d8266ac24715d924063b2907483d7076c0f580fa8e3b1c744804cd180a20f42666c6050e7132f690c82d48d5f1bdc3574cb981ee03bc0f74cb58e4e0d2c18a4c8f87220a84151805b186d322e02d823692e7006c4b94c8993ee2c642778b1298ef3a8473d82e51c1d31760d2887c98b31d243984c558c8a0a3406183910e9e33642ab4c3983fe361261bc605046d30b61848556801307140044c1fa17a272a5b5c60d169f1b542d84973802225ca5a5cd890d5a16c259fc53b14f52cbe2748b27985a30c42768a3489d313a427784eb186d2c865ca8bc1177a0a545d74ad78d1a1a442408156958b436c1b08abb8db216c255bc69120e91abe37e8556897b4cdc72344bb9b7637041ff8dbc897312e425d84bd1e6d12e679984bf1e9912d625c8e2e896312d425b84b11f151aae35786ab0b6129be30b855694cb29e45d68bab21a62e82522c6110b61) (ReplayFast.packedGroup 6 0x346a48dcadb08cd24366d48c4c91fb2c3c60682b7189d238648685c8906320c455842f58c7e0bd2466cb6918fa0ac460e48b1966e10fa456c9590549229e368922a914b0e1c4b0489b94aa0aa4539489794aa0ab453548938b4e35da3bac4d3099e151c24d4761877e1dd21f0c8550ec20f82444ce951b96100474845258c7e2222289c74f114907e629281f8869f0d3c28940198c7e0062432c1331985015e221805690774b9c4fe48398cc2246a412c60d10711fee2958c3a8fe3153473544878a9e121a3c1d1c11af91dde2cb89c08e6b169c41d46e98c7e257213bc63f129902e634480b881a7034c13b42f78e9a0bda355c44f215d18fe95e80228933140c260859707e200842cc84988c0b086c302463d80662192289c11d0a2512ae2558d6e801b16dc006460b803e4da22d1c01f24e915d630587348a6b09f4832450f8a1e102c79c450f9e7a0fd47a244bf895a12fa258c4b11c810c5e18b8d96897f12cc69c4495803e01fa232c6e91d2d11367978e2b097e3d1a155c8ad05560ad45a94077807601dc0604149856a303200fc465003d03f69368c64803f03f4318801f17e103160b5916e803f1d3c07e863111260314353838f003e2e042268495017a02ec05a90a9088a0c6c725836304f642c40a481d703ce4b6c18389430ae2199447087310d5e255436784d31199052658185f90bea1a9c1c7863d11da24d481c851d16c607948bc814903b512562fc85f501fa18c406286a7071e496498b8588889b17e42fa80c50d4e0e3c07e863d0c62007c5c0926d258a4e949388935050e19142d19326840b0b8c74340fd81fa03143a782cc81fb03145c082050cd203f40a892db258a4b6207ec2050cd2225c062838f0d4e15dc33085f90bea007c3a78b81198e23b418c80fd0aea1b4c61993e7137620943b2844d01fe44f431f8929014627945c58bf509921fea226c74f018a0e3c10286610bea23b461987650d4e15dc2fc801f1702331c07e882506324f9c4dd86d306361b0c33488970c3e49b49628d3b092a347c12790b12196159413e89e522822c9c45893290a523302102c0c5003e1d3c5c0838f0a1e199429a81d703ce05540a8814d0d5602f405d90a912a225840998571070223bc5c5820508991aae06285350e9e079c0eb81df0a1e19943988b81071e4c5c9319271050e0a2c59c86190eee3632197c32f141914d63a780c50a1e19943988443112617e42fa86a7003e0e3c66388ed06320c6c36993e7137614d405e80bb01de03dc8548b8b114e15c4269824f0c833bb44c545358e9e224c06286a7003e0c649f38cc7137617e42fa850f0cca23b42ba8b81071e14d492991e70c7f0e7c39590c68a6b0c6c18c8443071e47ac69d80f11c5e03e414588a712920d8c127898a8a1f03145c0838f0a1e077c0eb92db1a9a4b62287c0c50d4e007c2fa8ffd0e9e19d49de83190a6a226c0ea820701fe238c9828284883b143c20e4535803e2e0406288fd214d111618a92d1128510768e28c1a88232e7c3c18c4c87ef10442048de6859710743f8857c854f015c7c88e0308023dfa02bc3f7054d007e02b82cb0e9e03141c786a7017a03bc05a82190176250c07b81ef02362544166874f0cca007c2ab440f9446049c54d42cd8d4e1ada165c6ab0e9e0b2c338909f059a0a2c1a38535040e2fc41c042cb80ae0314353874f0d5608641c782ca859b015c3a786ab018a1a9c5c0838f059a427c338863f24e20a1c1a38278859b1d3c10c82cb953219942fc85570e1616c403dc619050d015e10c80c50e9e1aac33a86730bf2190416682cb153218fc9648ffd277a224c5c0840f017a42a480b92171ff60a141c08b0b00ae44f428d8dbd0ab9015e35593bd0e9e19d410c86730bf219045c08ffd0c7e031416582cd081e02f490b828507022c2c28e83631ff6224c4a890a915324b24353805725060c6c41d824f00f62c9c8bc8b6e80f74acc6238b6f088a01ea207c0ff27460a1a18bcb070812103c79a4057816a086405d8943071e03d402b8316868f0a1c1a3828a9af33f641434b938e9e08643308d7880af086407980ed00ae2e4c0f74cf786522bba355c62f018a086431586ab071e33dc62586890aed3bb659088b1186a0ddc54f4cf7843233da75ec5650ac2141c2674dd3a456032c9914c9da5a232725c9c11b12a12e0682480c487472cec5c08b9717320e8c5c94dbd86fa40642674b89a15209825aecff10c4d2c1e7a28f2f082a3d02560c76509c5268e5ac8380863f17f431889a2818b031418f85fd124227ee19e87e68e97474c18e832b14310c7e1918b8913f617d42fc831f07224af43228dd312690c7e5c4906f018a27ec5c48b5d1d7a37bc18f86651b790c7e06289fb0c621d2c4498b8916ba02ec05e831f088603dc07791ad11c2348c85486310e961ccc84290830a3a0d8c13d857115822c64816917911ca140c1228b069dd3474449a4ebd81ea36f26a3c37d04f12d765ae8b8924b207ac4fd8631262e03142fa85f90b1224d43528dd320de37bc4594b5d9712259c84889fb0c621d2c8f59317018a348c6de86651d7a155c6a38d0f199e10645ae4ebd818a27ec5c48dbd01e203e44b39091275649c431893171a4647ac39986a5210a14c42d19083034a061c2858fbd16b936f6318874b1b7939be1ff8f3a9c8f3cac794840b1e49)) (q (ReplayFast.packedGroup 6 0x34e676b82ed1c310e861d086728a2b007428a451b8da6146a234c40b07f23d421d0c3a108d12bde6f38de9081237aa571ce7d15c507b654d81ed18291a3e3478d3915ed35de218800a9a2b2514381498f80a207bc00580d50055039e4c780e701d2363a57bc68f15ed0f2e089878886730f2c1e6859f06712dde3518b769467474c3a58a3286a70d4c68a495b92b62f526adc74f003e008c28987889a5f184c80a4c439ea63d741ff8f68812302446974b4f836a437225cc413188512d625c8e29096a38c247acb4f11ea105c20c8f4a91eb379420a8de290df23d443740c19ab6030420a8e6e9adf04d40cd80510055356e79a8f4b07fa3cf2119c2331a371af43a7801f004618ac6c6423384b208cc6c244d9899e136c26c40c19e66100c7964093812603025a7cf351e66106c6ef42338bea08cc00f8023169e1ddc7654b4f803e0aae1558d1a95831a948d54437969e16c421b8ac09a9b1d942494d3b8c8a229269cc2730b61240611e88b284673bac332874f003e008c7f386bb0e62216448082329a374ffc4c14b5d849236822deccdd0ac10eb62de8b5d0759240613785e88393072468d45158aba240428a450f8a1e3cd49d68f2e958b00745624d3593062c1415d8b1a9a3f1dd4970851e9a2b186436e4cf9822e0b5262ec01f08d12fc67f38b0a81b30364863423d847a37ba229cb0f1306114c58c4b8b9fce1cc25bbc6a507a12bde88885b089b3133c26984d9260d17a62ec85e88037006c00e93a900a12b1600d8187110502ce44180b294df1ed45374a85809a40c2537cfc91d0226ea526cfe11f92137c27085e11d01281e2e18cf8937f045c16b49a988aa11444d448eba6be3092440c36506e6300a25fc40d1ead104e2098c1b06ee2a6a258c4bf0961104e1b9837115690f968e289bf17590a9e44088eb1ab63e242098df280af015c15383e51a29280e3fb87c28bbb177456349f582fe02722c8cd891d0904be097812b13d10dd62c88b9114f60dd45dc49f186060d240f749278c5a2952354c1ff214a24f210ec2e1043916462c88c2506ee2a722c8c371124d141e92a8a4c87cb105c6fd41a5836206940f7403f807e01fc07a8cbb07c912a62698507099d0f9601f92c500b201545c543b982fe146a193c17d15890c460d681a103dd0a261c78117062106364f88a03140e0aa45164117822e317207ec567027d00fe01f803d14de06342c8807d00aa125417a807f01e203e493882af275613e4354847901fa04fc4e091a71a3d03f619a86b301f9063601f803d0b2201fc24a8c6516c900fe0c691eb064e0ee42cc86bd14de463c02a93ab24e24e9403f803f0b224e841448334864f06348f586bd14de06349d0807f231e3dec07c805300aa4eac93893a5007e16448f591cb066a19e435382891ff203f434589f5099906360c68335092a01fc2548a85055e4eac8d58bf1064d063603f8a6f092a2a141f280f901e20e3c157818d0f6a2adc127898a921f1d444874a8589521af42cdc59b0669280e15b8a02895312a424a8a8500fe2fc45b24a8589520cd435e44a987ca063424a87b509510f9657b83e5275612545bb82af0ea21dd435283350d751f165408a8714fa2a143e28a7a96ef0f9403f8751215a151c53780f901e21d4435e84cf01622fe48e5851e95ef0f949d5818d092a1ed457b82af0ee92bde1f2859b8d4e29aa1f2c49516ca0f942cd896714de12548af84668b37166c35e43e5892a29bc0c6807f01e2166c07c878f24e21ed468983e495d32ba473c49f5869206941c047c1975a2e0c3e08a788b371254537818d00fe03c419a87b524e24eac2cd8b64855b0ab456e459b88ce193c1f2c46707ca110225ecfc10b362bdc1fe8de0897712ec25e8407083238e24d2c9f516ed25ae4d4896b09da26925e2cbc7142a13b45e24bf5850e2fd414542e59c2e3b341728e829a3f119c02c8d1323a211047df8678974b2ea450684ed174933c62778a30994349042d38e08851303e4078838f0d4e03f47178e5305ae0d441444b81899e134c6b8850319412cee2418bb08237046c08b8dbb05a5141e283849a9593184c1f843e59ae2133c2d383e50935293675a8cf11ba90cbe5648a4c855b0cbc15b82ad167529be0c6849516ca01fc06792d9236626ec5c046138c2629ba68dcd35146934566f884051ee933de16892a08497092c7694b45840e4272171c2e31d090cbe5cd82a916890ca667b8329065e2e3a661cc590669319605890e8987746d41414c378e6230da5fac26b07012fc64b383351a292e2e4dd8495170322cc0f282b724fd2dc62c48a3d0265076e0ed8c4c96df045427c4b6982264dd221dce191dae4e2475a4439887610e48c081d903ce4cf25b1c34705ad2c9e1c786a70fed2c1e5db899f08ae2ed23c6d0b90f192bde7e08dde95bf2bdc1588ade864f1a941934b0393821f0a193c77520ea093c1934a998e921ae2539cc6316be0ac46084a6b8ea21ada533c8d7169929563198d5e9137299c8c048979136225c15b8a54949f41d412749c18b3e165c2ff44a989522702274cfd9216912a624e84e909520adc4fac9f5149e29424fac4eb13e927f62ab90e9167127065bb8b27056e12a2193cb71064d262e6318b13056e3042494c92924212576233844112ab0ec41d592109137226c551494d8e521a3459b49298756) (q (ReplayFast.packedGroup 6 0x3262cd80068157097410a8926800f02ac0038b648157032418d821704fa09fc1fb84ad0156295407f84430af609ac93182630636157c20e844308221d7c6e68ea31d8e105c4dd893903c9001e06483f71afe12b4003821704fa09fc055825d066626ac3208573047102ae9298df324a1001e13f80ff08860374131831b073e09ac2af827f093a08ec13e826b083a3734146826306361f047518ead1d62367412388790066163491787dd000e1dc43d1863d0156206c15e46418972224c6bd44ad8636032413e83f704fe03fc2218d7f08ce034499186410aca12e4256443f842e08a414d893487ef26f4064827f04fa09ac1368c271afe33bc14c829b0c2211c41f28de113060fdc21f889b087a4c7c9208fe09aff032452ac611042e2952613c0c904d60e4413f827d04ba08a414d8d7f184d377e6088c630576271a613c3e508e237847548c271b9935fe30882170c6624d2677d15f1305335612e833324012e966238c6118c61144320490d9f622434228938e8af709746ca8ae283570aec5ee4115816e02fc01540c98192335405e811504ba365469a4115819233545d28893017a0a0408a84710355045605e84710436056c2ef81b5022204540898135093e0d645d18c6119de15ec10241ab835641944de41ab8356378a66ac31b01920a045d28cd504ba36549d38dde99ab03241408ba5112612e466a8d7b863633c4719821d15562da433d4cf1973e2eac5c78ba91afe392266ac9ab1ff602042b99351022a11b483290b524461ca472f84c8995f3fec644d351021e044465c43a387462e425d2c0c9050204cc4934b5197062e3c1b38a7896034e9c294ce75161d149e4248fe124010f5e1eb85270a512b7e44b836715be2c041548b5095bf0adc56f4b6d96da0ac464645218a4214e45574b7996f232ba4b2ccd51a5111e6449847885730ae415a8c18929f41949f3827727920a7a4a4cb4d128a1a32496d3dd00ad17ce2ac85f291bb270c4e689b9133a4a4c4bc446d84720ccc11a420d83c206c60ec81ba819306c410680c9125a07ac929926301fe0c16103932481930c1406481b1041a4efc05882a303c207640de8047117641942ad93dd083e12340e4430581920a0c10681a9033a0c1423681eb24c64c9407f44a58436056a236d1c9135621ac231c25d06661ce2182c1b1050608345b381a924ca03241bd83630636419464d861f08da1a6c02b846319e2311a106c0c9112626ac14181b101020d8c18d8381277e02c446e825d0666083492990d906c208e400e867a841b08344de856520ca0c149ee80572176399c4d984a518192376644833511ba011c180894f06c20a8c929892da3c226420d8c0c912ca09746bd8de706660a0c1bd80470436056c4d588931ba2134c4a481b10e72419464d892d060a120c4d992a11749379e6bd89650506032419983811292379a6bdc96504ba086c0ad828301920ccc6bd81a9026a04dc0ce8883125a37a26bdc965050603241c08573066609746bd8de9935608e26bdc33301620a8c0f093bf06c2224c7e349659af60a0c6fd8d9512ca0dec703833492cb03246bd8d950636385c0648d7b1b2a25926bdcd7b23960a0c0648335060e37a46f79253073e1cac6f54def860e37bc704805b1bd538260d284d29bdf41944c14de9866a0c0414180c9070237a45b24d7b85060324674831b066a1a9c6f78d951c12498c18c81131af6385e07f844315c538266fd8335019225941bd8e079c1622ca4b2c31b12c937ee05882a09bdf2dfc6f792531be237ce09a8d7b826e35ea6f8cde5070137be19a8307239637bc0d48135026e0674441882101aa260a6f7cb7f0ae60e046f48deb935608d26f4c0b1054607846f24de7899e4efc86a4de5a77e0d824c1cd3508de3ed494c496593062b8a496c0b111760a8a43bd3430701032614186fb0c5a18cc49680c919f50c1664d896486070c0c182835511e207ba3eac38d0839173e75185cf1d5a397475887d50eb621da6f1c99d171e0aec5d54de19126363c6778b9e9bbf2b8c25c939a9307260c58d84571631035606a8e069b933ab47518dc91b3936ee3fb8e2d0aad36a65c88a9d06d62fa26cbc3651521363e7db8c4e87ef0fdc7554cef978611e41714b31966e11aa2d6c7210b5929865308b3088eb1c7c23a45e5a64211aa1e3c3c70bc930be3028b4c984f10347514beb9a72138a250ccef094212cc2008f9685c70b8c75441ab9f6a2f0a0cfc1ab033e07ba5b3c01323c52d566178b5517d64ae46134ad381422502256c4ad15a52bde0998633128a1c124dfd0411f8e1a24890435583de0d544df4af592860c6246ccc1b16ce0ac463a443385a2204c169811708664b82434c01d15e90fde57b83f7082e3d4a24fc49f11b117761f188691ff114a61eb85dd0a5101ae51a8b1300d6271a256c4ad095e3d626c6c71f1b19236646c8f8b09423e92569cf6f09663d52293c5290a4e14fc5694d8d8e4e1cbc5a54205840a3aaa08ec11d255536269a5923b203136166c282d325c2204a6c2c35f06b607849708cf88b9f091c2e745758aea1f0a6bec4cf038a0872171c2e31dad08161028ee09a731c9c39787331695046e08d82d49557318c6308c471822206c5554b07978608740e2824f18c6271c22b8c60935326a45834bc39a723aa2275cbc309d6284a4d4c9a92371) (ReplayFast.packedGroup 6 0x260c92d879e8abf001c128828304d62d042af90cb016225cc8b4875e8abf09446328b6d06661e7c168855e96db15cc8b44b41800e094405882bc8f3f00543cf4b0784da2472533c9c3181a0aec6274947814603cc0768951009e045a46fc3790acd1d7e15082a504fe08322f6c0b51a95146e1c682d080f302c403c43cf82fe146a096c26d130501e6003803f04a201e48748075125e0c6c0968cbb2392371402c89ab19d20f3c1e890f90712183c22c8a6725b232c49838b6f09a612c45d244d98e3e2faa096c00700b200fc49789ab19d20f3c1e884610852472409685ed09b2133c5ab89e11c5d17b607c80f119d203d403a875f16ae17b446f89468ebf15942588a72825b001c01f80f9125e03c48e4805913560f3c214846107a233a407a80750f222084420856703be250426d812d145209c42648dc107ca1d7c9874a67816a2504a08407994ce001c497803f04a20ccc02c8079007a00546e286b70ea226ac44983cf05aa457c43c92a123ad0b861c0838d05c1299e0038dc514d611c2453c8a70e0924be003803f04a22c1c0588931125e299a0ddc791037524c606189310562242a36bc02324621b5a583c0071b8a3fe2555c251007d253e1588b4091731d3485647d596da3082345c0cf0aff41942d1449b80ca480221cc25309950f362c0857f034a0b860f78df90aad09de26488dd09350196832806481b74c7c06b80db079902ae13b90db130501964a793e70b2a3f0a003c2e1000e019405580bd087102ae170800700461f0c5818253015510e60f5871701fd01961708065000e10e43a885758d66280c1c6838088730b8400387c30c2210e414142e180ca42cc00385c105c24e64265857521d22d922bac2b905c30194316800704a60b8413f8281026615d4105925b1a8221ec34591d68b072a6c2968c148aeb0b84140800700ca48c43f88ffb0aa6377c4de824f1b12157a170c00700ca1d34170820b03d615ec9a080fb01964d24099922b10721b442e442e1800e094c03282e10dfe1d34182858285c30a0c032857518ae02046ef89bd049e38cc1358d8905c22d422bac00704a60c16235915f137901960038065060a10e62e087c326aa183421c85c88ab3069c6b744e58faa342221cc0a3009d08fe11f8da0871f484421c4305800e0c140328335071e15d2182c00700ca0c140f58574860b001c129806500461f0c055c777137902662778a2280cb02ac04c828104fe019400386b30b5a17741508b64819b03bc8c540ab813209fc03280070de61be49cc8c59191e2d9204cc0650156001c2e081eb01321b4435a87230bfd026605580ff03d6019400385c1110e4e6426584670d660262032c0ab000e094c272838d00ca03fc9319253060a1562032c37d1c860e3431685c104fe02d405d906b24b6077c0f0913d02fa254403280cd1c5a24d22acc4e506fa001c3f880ab24a613941c6926301fe119c45c81f1000e0df4141826b20ee110c368862d0b82179c30f831b0a3a1be439186b30b924b246dd91d70c6e137c0ed81e525fe20b49498ab289cb02ac272837f073e02f46e944e5800e156427282810fe123769a784d28fe31ad42fb8af689cb15640038253015618b42e0831b03d603fc93192530886119c8af86b50d6617dc57b8b7106c61bd42158e2d261e146427281e50a434bfc2909178813328f404c4559800e094c05585c10dfe1bcc2ac827f24b602ec099862d06361acc1998d410bee33bc3458d7d098636644a4468b94e60204127868b0439156618d81eb01fe0a0c23383330b92193c6779327002600841688139043902ae00380ab071a1b4466f87f1015702ac00382b910f211c41bf86b5066617dc57b85591bc62aac5834099a2be0a0c9158c27013102ae00380ab071a1b4446e8cdfa732172246ec0ab0fe30df40038253137a09ac887829e81570ae4199887908e20c6c0558281246233bc16882e2815721e42388007004618b418d88dd0156337c37f8ed11a8213243f88481275e0aec0f24cdf863633bc43c847117862aae82082e281570c6c6778aab19be1bfc7c180aa99df2d446784cdf81022f0c5a88ea8984f3dc490840998132110252aceb520623b5a14ed21b10260a746fe498391760a7a49cc24d1b4521e66c78fb308aa11444e6481b937607223e0cfd905050326249824e8157380c0718db6805340cc152400781920a040558007005215ec5b2820b1356494c0f58462805300a44de47a3836e05a23c5c057188d00a6064827d20ca11ac0038cdf019209f4832846b0156001c1c080b100524ee22c6c2bb18390fde30882828193032412e80070b3616341fb80ab000e0a0c3c580bb13560ccc105821b02b61ce43a893bf03c202b49478d85043a475a3c5c3f7137916362c680c88c831d4467d458d84fe0fdc10d815b0156001c4de820b24a626ac231457b8416326a1fbc0c9000e08ec05583f70ea21adc05890970b0e1a9425c81d910920a8c755827f1b9a3a8c20b8ea51d5a172c6e443f7800e02ac1fb455f843a378a1fbc7510d6e02c435283f720ca42d4256c2a3082311ac0ec93b887ef0894113821b02b609fc135829910260f941fb85470f160ec42d1846b0ebe039c4e143f787ee02040cf810f02ad0fde719821d17450af68af90e908d50ae669a82b9139e0adc4dc4247a0ca0ec456d40ab8156)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18945d74bfd9232433248dcac912352fae39087290e0508fe11f8e649163165c4584bcb9d4e0fe47574bc999b246aa2edc5db07a12d460659382879b1abc1e64aff96a22bfc1b88d9691e34e7c75a48a98da225da04dc09b11e21864454492ba0ae0ecc495825c929f2e544a78bbe974b4ce46184b6f9dbe196476e4b6d803e119a5aecd6704c12d2669f903a968f0854031802a968b4c349744b43a5461e4c70a85b520e52516099894507c52b5e08b8ad69683036c12343c987921ed259fcab3156211445534affa68e2a6a1a8c35109592bde8eb8a7384d633ba4a4caf7129229ca57bcbb9167e2ed2147ce77051e399256bccf925c2146a04ec50b01392b4e00382868d031c7c34049a79a3e133a34bc01f134e03fa2dbc5b70d2d24e649c8edc950f2d1c5e582b1173916d62db85b51dcd29ce5438539179129165a18b989453148c57f49a7a60203ea475c95124c5233e2968cac8dc3254407d46538ca61b8223ac4c3036e16f47ec8474910309cc14242a9919e0aa2343c88111d512fe34384bf1bd922ae20a83ff1c8900263da80088a37146c45549a1833a04e24cfd07919160a822dec5bd0701266e5ae8e968497092c74b49998c620b4a4c4c7f1137525fe020813e8c0b181411c497b944a291c15d897081d707ec07548a18d8e1b145fe47c1a02e1f02162c359058a22824a4c5370a862a0a2efcb9122f22ed209ac1350bbd233e4678e36855325fc4cd82a91311251e2b08d511ca124fe1268d90925f18b449a42418c1e3ba48f641e395aa2b62056c1e3015908861208220925345f417446d7a3f21b5a456c74d1691192e31f88ac864f009c19343c78c960f1a48cc0bd168916962d28e008eef18fc3bb49138432244a482c217148923e6011801f11f1237e0f38ad6801f19f400748bd842a24fa453c075145118862db862085670ddc1594865920a476a0eac21512f502b60ea80ac8eab04cc3aa482185d236647dc47f183be079c569476f826e04d401546a98e9a152471d464d9e7e3d1a2f9c9590545177e10d815b0bbd0da65dc8b9106d22e12174c5f305ce246470842e785d20b9c71045f39d1e3a841768e0e8bdb1c7c69c45dd9d2e3b5c1748ea889b339344a084d88aeb2edc4cf82bb172112b608b82d0883f17141bcc3b70be505de0bb80a085a7001c1bc864d05a6107c3a885c5276a26ac8e787ef07662c9c00891a7066a08e42ba825c883f0b4c003837904fa193483285c526aa12b2169c9bd05a60de4326841f04fa0a0400385c526aa18d444987ef05420a8c00a81e103b219ec0de85ec883f0de413e90651f6a11bc003864d113a0d8c16985c50c3e0c6c28e93b527b226ac44987ef0c1a11d420f801506f622f416b81e503b64a848bc85dd179119361bc827d000e17141d9864d18ae45dc4de464d800e17143f7801506f20b4c1be847110f219344358981066633da326c87908e2001c2e280230c5a33641d983790dea1bfc1be874904fa0b4c32685b120ca1da42669019254207944b582bb178917762ee82bb0402301c66045dd934e266485e89a08b5b275c61282bb192111d67c7838086f3001c1bc83f799920fdc9da437986f2001c2e2874908ea16b466486a90fde004c45387fd0bba0af2354c37905a6001c3a4847115ee17148e787ef10f2004c5e188a712da1fc4114825c86f3001c2e283790c6a18443544379800e17141bc855307650de60038cc9000e1714011862d19b21bcc3a4876f05a61fbc9ec88790506004c00a8ff917860de44b689810e460ccc13582d112911e46199825d05364bd23b7c0071992001c2e28c3b0b8a008c31687490de633ec82b8b4908e11d7e5588aad09da279a354ccc9050502e605c92fb199917b683883808b9f436c1c0455f844e2582170c96104710b4e9fe8007800e01e4106c257007d070651e89aa80f301e401f800680f31d7c2af8079041a0a0413e81c105c2062406e823b0666475c16986a885c324bc1068381038209f4003875f0abe0ccc5b682d3838a133c14ac24f14e50706003875f03820a54834820d036e157c0398075019624c44af8d61026a127c53942958ebe07041068281249209f40038075125e0e046cc8de4841b04cc003875f00ea07042af8295017a41a487c828312be0834089892907f64c3a14ac0070ebe157c497833323ae12e4099807304a20a5410e894709720a548eb821d038a04cc141824f16822da45394295826608ec040849d1a1217b42e78dcc83830ccc17081c106f624bc14a889305a50a56003875f038209f4170818901ea03742af823b00f20a548eb86a995d24a8c70a8aed23ba211c3b78df70fb50a5649780070ebe110c2af88d905c207041b180f101f233a48e4812300e601d4033831b10421e440a291a7261e4c4c14a853714461aa460c45558d4a465a0e0c2e1000e1d7c07880f901ea01cc03a855f00f224bc14181c110ca224c46f802104e20b5c2aa48df8266237c48e455596ce1554058895c85c30ccc49782e107020e3413e80070ebe03e40788b6d112633e25b6c93116b23792170c92f000e1d7c2af807501ea03e407882e106660a0c09991d7043a2d040108379022d2d0648e827105a10b8609c810f0ae24cac01087330e4a0b841bc49838352067433c475f937a157e00382510abe09f46fd455f800e09442af803b04fe) (ReplayFast.packedGroup 6 0xa1c00f8cf506c60e041a3834d04d609cc06580ff0886094c18d801f0bee1acc2e48d41204e1944346903d1aa242ec0f640499086032c129827b24b602f418d80490bee17ec19986b301120df40d78295227a4b6c20481c50799102600f893115750a560d78363003e110c20481c50529102666e81ed929607b20d7c4d3099e07142de408981961ad435983330bf617dc024884304f602f4129823b06360e0404492db035e07146de83cd89c607220d7d25b0146007c1e692a115da4c4c9879385167e10240d785248747243495083a2811309ec92d828106c6007c22180f7086602244988c3b0a3a33f21e6c01f19dd022600f846705022d2405e80dd093a134c357842f1a5233ba024c2810196210c5a4825304f6496c05e80b501760d8c11d831b003e037410588130bee17ec19986b30d6a32ec2c380ef0a3a2b5c43d8381064e33742b1849d099e269c2398049079a20ec4a08d29118223ec47b808911e5012666e80bd0146179c00f80dd0e524cec1b0895102ca01242e7801f0f8a22b443f8a86915b07dc0f98a0a90ff06543c0902310321f248258867172d21ee105801f01ba21ec44286af25c222dc944824f1a52253a437c73d2335210e85480ca9027082c06884610205149600f8a3b08a228e2065c0cb0a4a03fa3d3c90d11ca1e6239dcce10fdd149605e852504ba085439d93bf0e92235c61789768e770974292837d0e76235c6e8473b8a4a0df413d825d01960c6c00f9137066602c485a92010cde24349508cee8a4b1e9c12e887f0602032c87788430636007c65d80b10a4a248c409866f0fde2434267824f17862c82292c25d0f4e032c65d89e5016221fc96d8cb10602086c42182c101460c6c00f852521b242d439d841d04fe3d9c43089ef134a0e5426687cb0f8e14743d887b913da066417c8a8c90c3007c5e248138b2a166465e452584ba007c067822910260a1400388930a49204e12e822706021e44135881290871e9c06590ef04ba4b6c43f8381197602c465890d9124619bc42184cf0391210e3f783b50b2e133442185608f4f1e9c065913d043a0c6c00f8cbb277e0d7467747a7819644f4395c27b1be1178600f8861000d16e62e2800687ef36940ae8e1c819716e4065801f000e0fdc2efc62d0b8a04cc6af43f7803e0fdc00345cf8f2648bc57645b9819609f412e828124a6498c28583330383085400f80070b8a09f40e0801d0e56249c31a8893070219ec82941c1a5ea08e42f081c08a1702c485a43d38416007c0038cc91f5a431464d82830026184413c93b505cb1b4445642cb9dc63b0c6d3804d0b71032e12e82cb08c2032c07b80ef042a007c05e80bb06661d449df80b10d6e1a8408d82e5044e258485a90d90d2209ec7ec91010772087420e8a6485cb032c077833301ee0b2c3a8825d0d6e1a8408d90ad277e02f423093e70476007c48a8ccd003a0274172821d12ee0f4c87a854709722992256c01f23ad0f4e3a886b70d4a1a842548ab7049e28ba172c0ef066603dc3a886b70d42046c85680b1277e02f412e846127ce085411d801f06c609ec30e86410b66171c87a887b0a8e0e0419b8a652546385457487a705ca413c41f435184f6173a165c2cb019603dc077825d063602f405d80b506660d4403185e3168e335434891f51c460f4a1a8c0b1050a097400f8351043a29cc4ae435186a212b4004888310dd13ae3948dda8597032c07b80ef04ba007c05d80b504f6119c83282cb168e1a4429342cb819609ec00f846720ca02d405e80f701de097410a823b06664efc05880cd09d60e041658cd712a2017c44189bb25f606141f885971fbe2e042588a2e89d70df43a48b0b122a33342858ac4859702f41c0827b0ac216f40c28fbb1971032e065828a857f196415f40cb8596097414380cb068e0e049fc8dd10e921e4438542cba4a6097406584eb06661454165820b0ea24efc66642cb89d6032c1658515850e033c13583810e9223945fc8b410b450b2e143823b063633544f283631f52110c00f80dd0a2a0e9c23380b1146e24941ea921106fa252454385df119e189439e82cb1489233e5cd9179178d0e8e1d1917925f9145624e801f01ba25948eb41e383c62b5446744eb81960a1c11d8a21125614542bd826b09d60e02529ca830252284a275c36309d6036c3528ff889d73ea4931831b088603749df89bb1616147451b8b2f22f213ac5de4a378f264a8c70a8b4314b2057470f492b8f2200441da451599aa0ccc0658a2124a6097428a820b110624aa28ac28724c6494c221831b003e14541be8565137626943ea8b6e8a2b0e049088749277e26ec58585151229032e929820724960e7c0658bfd0b3e118a510c5c7050e097410a823b06662884114826f04d60a6c49a8380944302c45104a2f803e03744b2894e944348042e38287042a110c18d80dd14420df413986410aca12c44b28b20944348041439253070248443a4892516da082c07d8b51199927b600f8a5313da460c51049ef803e49e23eac01f129228bc4f78a710a861f524f7c9ef0a6e13b429d8ab8945f007c5178b7913de13b4642929315a10d4e38583530aad07b600f931323ae45e446a840f03d91d661cc804d0eb1052e5ec8a37029628625d2cba5193d30ee00f931322f24e4a610c9c1067617049cc8b0319b21eb2603cbbf1782)) (q (ReplayFast.packedGroup 6 0x17dc00f8291065a496c41c83a3125e47b446e88a687471474013803f04ae09540bb925d04e20a442fb85fb25b216a400f832d24b620e44819249050624bc1b191ed0f86229c3068b691cbe2aec23a848714660e8a196c01f120a1a848d68892852335e496c89bb1c0a076a138c271004e00fc0bb825504ae007c48680f301da028c148804f10810a46148846504f6496c2564291816a04cc07980ed007e2474051801f121a013c2b381170bba164421d427181da41a2013c03f04ae47440134101818623cc15888f8804f00fc12b85f70202009c148807500e603cc138802b0b5617ec6898fe70cde0e240e88dc50d761d2419688650a224052196c1330b5e16ac10b84e303be0d8419681b924662b82196c38102650a4610c891d04e3344ca044027807e0344039810101e600840518d0d00ea17ec01382710cde47d40e842718e5e2fbc4a64101807e095c689803f0202009c33781d104e2123c8fa42718bf617dc1c48d412102183c1434101807e095c2fd825525b216a40ac891d07d2240c2fb832d007e095c2fb85fb04aa4b642d48159123a0a4401f891d01a204041038287228609c41c0432d9a2624d2148c3e91206007c31a82759a2624ba0acc90b04ea23e40fa815884eb0ac40614177997647ac01f825704aa17ec0bb821704ea18445e442758ea2118400f85e501e203d47bd91d1007e082c1488fd9042e0cb448e827517910cb62b3869106590ee6192832b16f90cb600f8d13049e43a440888cc8523085c3a891a7094e154c1964177807e32ec230825524b603d414385fb003e1d442f282830dfe01d492e91ed19ea2624987803f04ae474401f8cbb01ea0a1c3a885fb003e11842f282830dfe18d4593860d26aa224c67a91ed04aa47ac078820b00e601d43fb869d02ee151c55b83b882ef03c4105803f00e6007c07a82870ea211842f282830dfe224c46d8cf50a3a496c22180750a3e0a440bb8567049e118a0bbc1771239118e2b38dab15da253a148c28306c612840bb802b0ace335c6d58b5516e6253c3a0829082ef05dc43b44098e821bba1e9cf811eea100c7bf43cd882a34aa1e3c6330bfe17548d6439d8bae0e72107c20f13010eb62a3847f13be161c393929e85232ba462f8bd716be2fcc148883c86bb036c56d42cb989e270c2278c44852b0e4415541ed84a2457a0e0c631000d06be56d844103c207640f384e71999048e1e386d2816727144da89b913a2307c4e14089a1ba2d3c84b404ba2be193c616404980961784024804b003e048c04481330166007c00385b9050618442ef8634816703bc07b8caf0336159c059825c8113007c024804b024608140444123a3fa001a044c33304fa494c931825d0a160702025c0490476048c12985fb0d6a0edc04480ff227a012c05e80410bf617dc12983e7010215cc6cc828507a60f32025c0ff1976007c06e81b31fee1b0404085730906237424e827b23b6012c3d385bc81130124044828b017a32ba044c049040a022410381b702d21a5a044c0490ae602041f3820502461ad43598253003e0a1c4fe8729276202240f68b0b0a9a0df448d932681130124091820524c615cc35983e70d6a094c14389fd276226ec98b86151a8217dc00f902724a617ec1db8089035e0d1c81e894710fa076a102c1b3195d048e20480ff017a1024024820501fe0b2c88082cb00823fec0888d99014632ec091831b003e0d7428e8295083a364c6778f6711aa28ec60c819915650d7604088dd1ff50b2e1f3808119761274199823b003e037413d825d09360d7436f874911ca1e641f6890d1d6a3684165803324d220241d6435d80823fec0888d990e55081620480ff081201240408cbb098e4efc58585f1008a04e408885171296120c6cc872b06ba10747b3820510c110ce9df8b0a8813102410380bd0d2e102405e828b08121e8c024442f88fe252a204c049195e0a2c2048049195e110c12e836324c601242b9808107ce0ccc18d82870a2a2ce4900891513761d2400f81e525fe1f548bc4409809232bc929820b0af61d4435b86a308c50f4e06790e90912192a1a6c20b2715032e2a1852b155d012e6d08a5500963992024c0490266032c12985e70636007c2fb85fb0d661ad41a6861f14061fdc4a285891a82147431b85e1000e110c1e990a920ae1a5c23389d924c64b540f8915f003e102425681e506e22ac44168ab28813007c0f2917926250d36024813301961ad42fd85f71a2a0ccc18d801f051602f414290a9069a0a1425c8e3315ee35f43148eae869b032c05180bd066617ec2fb804904a6007c1058813197603bc1a686b50d662b5c1e689eb01350f3635a813311c617243478619242d0d3600f90e904d637f410e8b8f175629e45d68b9f17064df43a28df4852b41dc1d58560835f0a1c00f834704e209ac838865113f9022614392630702081c925839f035d012604480cb009203fc221926324a60d8c129831b003e0dfc14a85c1000e18b437f86fb0dea09f47e990570e46496c0088017169a24d49d8878d202642b40f2852103b50a56044837d0196012407f8253003e4c5c1438c2703da119c8af85f70bf61acc2c4932700263f4c408930e83db0a1c1be9263041615ec0d780fa8113032c02480ff0e2e498c1438089040e492c1cf8919035f2d4499e85c88113032c02480ff0e2e) (ReplayFast.packedGroup 6 0x471c70a92a30f961f1c2e585ef0efe20fc4238757102e47dc27884f509ae071c76d8ab30ca63a2a35fc01f015e0e8a33bc2ab003e2d94130807304b61d4435f890f19b519d633b800f0ce90aae15589bd00461d3c19e870a8e4b0c744d7470b937a0aac2fe86b68e03190c0fa4093808206cc04946fb803e26ca2f0c049066907ae0f586fb004e178435e46fb83d609fc07f41eb8c2207ac3e186350b721af20f5c27f03d61cbc3198611042e1b5437ad3991ff107ae319827f0c22085c0f586d58e92336467d86bb004e118a0f5c63304fe184410b803f03d61d246af893519b21c8c2eb87ad0d9e17941d889248d9b18443e182608d1f0ca45714389966e0e2233dd33f0fa231c2333c3e71225198666480068ca319443a2874119211946611873d1849191e24e8a4e8c530a2c6a3828684bf3fbc12f462381ea16ba1e0d013078117fe6348c490c4a31aa2efc23b007d1776013807e8b9f013490491de8247048c5a545af935a47ec02980550345016e10d815b23f2016c02f81a28b17211442885b6809f028c02787250e6642a435b4577807e08ca2b1c74b03c905ce0b9914e86332bd418c80bb24c514ae1998aee8a430aa400f8adc892f002424b4159819e056228bc20110cd12fe0bc89bf06b112ae06d9180892b366c7498a851d410d9e6cd8e9d1d222bac72d43038222268214ac04904c109d60ae84aa84e31c2c181421d843a4adc52b421d824e4baa086c4bf1bad039e897886c81671d246ee408f9b52023c549836514f5023e1b383711709003e2fe8271052a18ac28b86310cd2199c33085c1003e008c30f84950556460400790c30b1609d40ec85d920f244fc86b86d304fa107407380b2801f19a400f82ab230218ac33093db052a145c318821d0cce170401185f518961b4c3b2800f1b820a0424f84c90f15003e2e086690c62125400f82ab230226cc14a862b0a2e1984333802318963f9c3b2861f123e17d436980b317264f6c393821d0a42003c89f83e501cd003e14c8f0907ca36d47a98f5b1eba3c7c7b58f631e2600cc047810d001d14863308d6d24d50876315821c8a2f007c01188590aed08762e086690a2e500486285532156199c861801f23d6332414a86610046129c2e4891f17260e0420e821d01ce267228bc5c1003e09c414a86670cc2008c31585171b1a137c3b28c4a8a2f18ac2e087ef0026007c13890c5076e0a5433486670cc2008c4598c4b094e2e4c3b285c9099a3c645ad89b303ca4a8415a896a852b007c2fe829484e3175c3338661003e008c61982ab072209c406d8765149914561f485d90479144620c90368a17095401f44e790923fac24d44bd8a060ec2056c57300a6004405681a70cf106b60d68d7706210dbe363836f208d1246221890d21f221e203cc631083e0de403c862d0c660dfc0998a98883f107c1bf86811ff20de61bc837f092212b609987490bee17ec68a44a5804e4c8a248c41f0382124220fc41f218912461bf863306f212442fb894489230dfc37c862d0c6604cc253437986f202f424882b886f30de4248862303820f1a250c365200d0de682b90a90b860de220fccc9083d12461bf8e4a81934a6c064448f9a464f02244c5c30995121e9f188ab1c7a100c71c4475983a2fec1b28bae88cf15b42b58c8088771c0421d86cd0d963502231c1eb009110ee82d870087d308ec01f9198879f127483a849e87470124252825c865b47240248abc8627061466e8fbb03dd0c0e181811a859f16642ca88690cf50a4e0e291af22d50a46327843d07620a8a13ac01f0ea6162c42b82aa84e3457c97c424188be3f7210fc1f5052611aa0facc5d08cd07462f386bc82ff01cc01f4177807e03fa0acc03f020504060da8cae81f303bc0568cb8815f4e840034027807e01d42fd87ef05220564013803f0bf617dc0bb8257003e119c07c842b015e47b430781011dd102be01380af01ea0a1a07cc0af004e03d414380af007e007c0bb802708ce03d42fd807300ea03e40bf8ce926aa249414181d10fe238bc6a989a282ff03e401f81590bf617dc12b827502030c4c0fa810081f300fc12b91d0815f00fc00f802701ea17ec2fb8257042e02bc687921301f2241430888930e6e3ba207ccd75043e334a057c03f02ee009c2fd8257015e085c00f84670c8e1c8425340af807e01d403982550bee17ec013801f02ee119c057821701f203d412b82cf03a237142c4832d10fa05fc5ab8865079e37047bd417f9fce15840bf90e082b3009c07a803f0bf617dc12a807300ea095c138829102b20904057c39d015e0b3a120c241042e007c7de89050d42224c68985888483343c6679213080235120acc03f04ae341c01380f5050e05641208291004e09c407880f5007e17ec0bb807504ae007c9aa91ed19d2249425e828303a21fc40d293068483009c138803f0bf603d400f872f1b8a24948f6828682b30a440138271007e095c2fb85fb01ea007c1d1872f0d4e3714492828702b209021d1c3a31f7a23d421586af026616221d1cb7108560a0c37f84bc859f085c492809f0c36420461383b10056336436a82cf09210a461488270865b224c4824291807e095400f915f261d09c6013817716d9009e13892d9004e49740bb881b007e095c12a827125b216a40ac803f04ae09540bb802724ba09c448192490bf6))) (q (q (ReplayFast.packedGroup 6 0x86010812c8a7714ec63e454786e20d9455f87a5180114ee2c689d28a33157c3c143d98a760f620a4cb0f0292007c47e44ff8c9e243227dc39f014913c623d87bc89cb2d040fa412f8312139451f812f141d13960938129175d135e32191bc89731d2424cc2b50d4a2fe435d80270091125e2fe89fa88f7007c317862b0e9e003c0118cfa88c70344991445596161b3c3658276867310a419c41498292270a21fc23b007e36521fec22916d50da61b48f9307fa3e6a203c2af0c9621aa1fcc84909062d1a110c79b0f2a08821fbc03f04a21af21efc02701fd0f363078813228a488c2d143bf92ea42d21d1c0451b310e46067826b053e255c11280bb007e494a1acc26b05460a7c1138729223e39c41af40ab84d602aa073c26b06b20784073438ba1520a2a176c94b06ea3d92167c70108e10ad61c880a484eb47ac12c41b98c6218cc00382d3239e01220a0cc1116260ad44e34131805e314a018ce1900623682085c16b0a46106c0c74109893213041dd8013002a3282038cc891f55013e0278ec908063b72027cec907fe3adc76483f91da63b242038dd9009e36946988622809f3b242038dd9008601c4263804f036a32240a040719d9238742038dd9074616542d985991dca01c476090f509823b6433e810921ea130476c8d311dca00c4021827505da3ab40dc8e5302161cec66880f723f1042e8fa83de80e30e8c77285b3077a01c476c84c1021619fc24b8e8882173b941de8497021312dc3cb8e890d32042484c40719dca12dc018810b0cfa04c495182eb1d3a019c1fb84d7077e11ec3b3880500e21f8411d838b059e39a21d1c4071fbe3762098c10b0062057426b8761026102b60569168871b013c6a541738d9205ca080c04f020102b602780ac870b0e3466b436988160f320cbc72d032d0d6e027869e86ab1d341c242418ea60902164c62f0b7107ae00f81ea856708dc2d082150b2a17cc11841e983d2237a155c79104c10a76020855884e30e4421f41ff871a0d6a0e6c20719d9070690e829c832f1a241aa4191809e32ba0b3c68706d1052e22a844918b5029605c814b182a02a405282ab1446007c60c8b530196028c05e8a9b261e07cc0b68583171e103c0c887810fe6446c8518c0e82970aac05480a50172007c98786a9019602f45c7840f14462a6c0f980bb0146007c60c8c1b09721cf43128df517ce24ec1d581eb1b3238d2054c0a5055602e4511801f262602a460d814b0d9e13bc608854d07c5056e2078b8e82970aac00f80b90152306c1388b8f081e2a6c60a816d262630643a180a5261e4e147ff80a3019502a615580a5015202f406540a981722e3c1558a23003e4c4c54d853b081e1b7c20981ff18321d0c5a9863b16ca4c3c9c286250295029605c82ab003e02941bf8c1b06f62f9c60c873d16ca24c405e80f106c62d4c98786250152056c9a08c0f088e059c29e91a71821059e36386ef257221d460a87f922320f547b9851882b70aac00f80b9183202941bf8c1b261e18941bd8be70d8e0d8c5119313270a30e2054c2ab003e02e460c80a506fe306c312837b17ce1b1c39e80bd06c6288c5a9851d0dde21d441787f90152357498940a9803e30649a0854b181e446c60a40a586c60aac05c8a23003e306454d81f3014a306c1be8b8f17ce05ac0ad916f0f02408c40c8829261e24f498980a90aa615246088081182a0e8c960415b81722a6c155801f014a306c0ad93152625056e28e80a991720aaa052c0b915364d5c05c8c0d0556007c05c8c190e7a1b7c5118a9b03e60d8c5a9863b16ca18945c78381081e02943fd86f1182a30440549313270a052e7318707113e20b441581cd0bce1dfc05186bd06364b5c23140a98416151c9e640a581722e3c1558a2303e6007c60c8b530c7624245b2823b01ba21c443a88730efe20bc3c387f910a624f4052916f02ce065c98981cd02da028c0549341182a303c36d844721d6197c3ac85e702c60c6c51992730ea21cc205cc2ab003e02e40ad92ff19ca1d24498814b0c6618b48628cd903821aea0a5c2ab003e02e40ad92ff216629b49878ce5262214fc10587490296475c04082c9070a31bc0b684fb05661e04386881909fe0e8e2398223049d0e1636791e485931d1415882b302da22145b042b383fa0dc41958cb32099056e05c82ab003e09c4536815b0a724c3a138c0bd06fe032a0adc2ab003e052c8eb87470af207f400f83710656049c0cc867b22f2028c3e587cd08861dfc3c380ff1faa019c8b840f196ae494a05cc2ab003e02e498988d90e82052c987853723ae430419591870886114424887cb0f9a2acc3bf87870332404415940cb803e0a2c0f58282817309c4155801f01e2009c9878b650bf617dc3a8820b04b202e410d815b004e082c92990590e7102e6155801f0296475c19588d912622d9405e80bb016a2084140827b070202e455d8cdd02ca032c7ca8e9f0c4a2aca05cc21b02b602e418682c922ae00aa138c2ab003e03c40138b6508c6012405e922d09c903c6155801f16ca19dc35f91d711b21d4410583a301e2171c35b93b90d421a8c07a930f050e4204408414b940a0ac451d40f18666116c0a583a30d7e08ec89d845b239e16548f985b300ce0c6c3a8820b0af21d041c2801f093a20d465d80b10d6e161c8e4937d01e209c434e84c127f6) (ReplayFast.packedGroup 6 0x30da2a3c2b51c4d14ee15a8a3c8a630ad45a54523856a1aba28fc2b51a41145e15a8cb88a030ad449a44b9856a220a252c2b50a3d002e15a800a80a30ad402844a1856a140224cc2b50fed125e15a87e488eb0ad43d64409856a1e7216cc2b505b10ff615a941087730ad43c44341856a1d9219fc2b50e710cde15a8fec86430ad4391431f856a1c5a17ec2b50dd90bc615a869085db0ad433c41ef856a17220f6c2b50b11071e15a857083870ad42b3417d856a155a0b3c2b503dd058e37d890c80e30ad40384149819e1292047c08f1819050e12381f4825b0dfc9e1402180260082088c37b04d60a12047c2b5011e0524052863f028604b418d811102c6070c06782072646432c05e817d221201cc03a8b5704a202bc85991a702ce03f47128e2f21d24ddc328854b128218dc1ca81fd1436283c5248a1f1482228438d41c382c604b418d8111011e02944bd857503fa461c2d690b30f4a070c1b28547057626da0e1d33f0fa232320b1c12d063604440a480a5003e3ae419b816702c607f44338c5082c725c428b8a48825b023c0a480a507fa04b2088c7c70f720524052811102c60bec0478149014a04b44bd80cf264602f40be8a0f221202bc14390b30d0e287c1318a4905864ac20b1c1110f961ec43d5808f029202940a381c702c60c7c09681c3019e12940be93f514d5070e29d857506e604ac34982ed05e1058e15a81c70222058c3e4885f011e0524052863f234e07b4322874f27e6224419e83370aae187c0b381f50d861024832915f0a3a09b413e827f044e1dbc0e142ed811e029416082c3064207ce1bd80e683db02940a4808f234e04b40be8a66838f04440b18c5082fb033c99181ed0c15058e3e387b9011e0294859837f0f4a01e43a4901b2786058c5ff8bb50942321a0b1c16309de31e20b1c7c70f7213bc23a8bfb200e2eba047c08f0223050c5ea408f892e007c0b186510292029404789e9144a283c18e92e503e61f2c50f87b104d6436492d87210436467424c8a40811f303415a814705e6023c24b801f02c61944052814903fa0c941ca87cb0f8e1dfc3d887b902fa044413182fd07020bb40e380670bc224a2176cb85220a2ee2097c01f0c9e3fcc68c802704b504460528149092e0c9400f81630ca207f404783950f961ec40be8c41064a125c00f81630ca207f404783950f961ec4052925b0292089c0be863f017602d44a88111014a419485a8649202e028c192801f0ca207f41ca87cb0f62496c10d919d0e52033c31f82fd070204bc10580f72662397c176894b0332112a097c2b50ae207bc7088941024e2ec2088c325092e007c0b1865103fa023c1ca87cb0f62029492d821b233a05240be81110702384417e8127167604ba0bec63f04d6436492d87290436089c17c82c106c22d640be895124a5023e24b8149014a0d8c1ac808e85ff05ac177c7cb0f8e1ec43dc937905fd058e17782f3014a052424b833f011e1b7c00f82fd02c62edc5078b91115a1d141dc83950f961ec41a0821b233a12e45d8434197220bcc50783b9115a007c5db8745072a1f1c3dc80a502920cfc5c2925b21d2098c0f587210e52433c5d98b0b11ca1474097852285fb0bcc047801f014a27a455f8a9d152629ec0fe83b9028e4cfc16187cb0f8e1ec43dc82f905fa086c38a834124b50bbe0a180a50292125c19f8bcd1516286c1778b7c86430c844db4497863e299a1fec63f092d0cde15a88910c5e18fc19e86450e9e155c1358b6b0452407218fc0a502920bee23d889082c70ad40b18149014a18fc17d831f06ea300c13583370b5a19143a78891067a40742ab862f07f90cde052826b184a0c740fb801f21b2496c648865114921ca410d933f024e051c3e5877f0f62071c17c806705820d840b292530146063a18fc143029202943a48eb9063e0cdc19fc37d06b10cde15a80a5019e023c5f48c01143e07dc18e933f028e1f2c3bf87b1038e4fd403385e10d750c8615d8c00863f02940a48eb914cd0bee0a18149014a2f345f2837d1d720d642ac89b082c70cdc0b1814314360bbe0a180a502923ae42ac89b117a22f8c3a2812712b6148c28e88b917c213b425c8bde83e7007c17d416385860dac0b5814902c60c7c53382fb03e6049c0a38321122e0bbc17e870f072a3032177c2c306d61ebc3d482ee85f70b0c1b5816b014a289452381f7063a4cfc3e587c70f621ee419f83430373098c38a925b04360bea0b1c2b505860bcc1b5816b014a0c6c0b18a2503ee06e43228a4712f64cfc2f087c715561ee4586925a83730ad40a480a51cda25ec2f08aab21d1058e16182f306d60524093814703720ad40528149112207cc18d816b14ce17840338aab02c6496c3be8263261506e615a81b8866f0dac0b58337070230940a18be5063a0b0c5248127028e384448b904125ca194400f8d4301be275a0a1c149014a0ccc11286a7028643ec1448a6686b3033c31f83588513033c31f914b044a0a2413690e9123a3462096c2b5014a299c06781490c7e04b499190cb0c1601d45ab8e2f0c9e14640a781da825b0ad48d380a50292299c0968207019e18fc99180bd094a01cc5ab913b0376447452185310d2228c44ad8245188d04b60a48207014a033c31f914b044a1e3c583812c8abf26b4141455997a20aec5f145498bf6129a096c2590291)) (q (ReplayFast.packedGroup 6 0x42646582b501cb332c053c8cb035e029c20c808e814f09a41e680a71a3a11cc07281d1035e00d469e856d0ad21b8c20d81091046213c9018cff07620fac1aa839a814f09a468e83cd04d207440d78d3d0ada15a41c1845b014e088c13288011906106c1d68d65099a47f422e43ad8ada15a42a7854d085509961c183ad083d088e2b690572276088c6c18265197d0eb68c6871f0759107e01a8355035e028c20f8d7888bb072c6c3441f8ada117c2ff40a78ade15ac2b6856908ba119c6518c9308be118465289db0c4a029c653841f159911761c1880088b71f8c3ae882308ee0424072442b99562b3c31280a71952007c4ee43eb98fe11fc642439b873631ea1e6cd3d035e07441348d4f011e202c6ab841b1ab2028c25e8035050d09a60e88269035d0e6e2b5856d0ad2320c23f8c8684d315bc13487ed102a33120e8cd3d093a07441cd84b309ba4f146ac439b9a7a12cc1cd93fb1a210e6e25b8cea84cb477c6b141d1895e34f20e5c56d0ad2231c8fb41af806a34da091c4c50cb900de01b8d3c8213106c2a240e59a3a34b40848d26806f12cc2b6856904c900d60e58037119600d430783831f5a004c34d842b1a92005c86285c5239e15b42b480e5035e195c22f91ed0d5214d44c940e58c1e007c0f583cd216a47b436a8ae6806b072c6658d1d006e34f4047840527fa431424e845d08ee2034403877b0fd60e6c67580351a1609f467f4037839634f422d80370246231446985bf01ca230c30781d111a2170400783eb0f85074601b81d081cb100407287e91a49048e01b86bd024619a42e080370c6a0fae2b685690e92064c35d8cd90266008c9a4895282473444047860f0246100468e41af8bda4632091c1cb199500de0e580371996344404784171a5900de003862b011e072c69e8123118a234c2008037118606bc281865b117d06be2b5856907d6190c33a875318d9048e003862b059215ac2b685690cd219ac2c986690cd6198c00f80230c82008c2b6856903ea319c29881230a121b4c28281ae8b27164c5fc8ca28b27007c0118640835f178c0d7445b9a7a12cc688426584ca490a0e5c45b04fe15b40e588cb1992001c238846b20ca2b044c941cb88b609fc2b488cb01ea164c14a81cb03ea419457341cb919603d42c98295011e02f4140845b04fe028c2b7856b03961c4c2308cc9000e46645918a5d12761aa457d8df51649164e465845b04fe15bc2b585690b261a446148c97056e033459146918ad209fc22d88cb0b260a040fa86a9019a2c0a2c9c0f520ca204c0668ae688b709fc465845b03ea4194052445b919619a42b7856b0ada117c2c9845b1925164e31882811196117c047866b04fe028c2b781cb0e2615b449d91bb0b262b0c6028df51929164e334845a832f1c9c0cb8314835f164c0d746898e924194137915f117a1ae2343cdcb0cf33a4420c8e9e8a23372c6cd80e31d223a4c74f804d0a2108ae2a6814283ff009c64d851e819b009c00f8cc9000e096414080b5017a02ec412822b03d6126c2ec81330b82344c85a85ad047247b402f8687227a033433c875103fe1072343c517197602a2115c01f0bb204cc00385c10f0a250c11586a70b62331c015849916d234043a881c88cf328cc747467780ca029232fc04f1f3d194690a82868c6f1d4c338457f800e0a2a21ac2af0d4239fa1fbc0510ec50d462f3843e865f053c4a8421d856e2a5a078c51d117101c660880f100e1063e5258435158d03c600f82b718c501c60788c11003e2b9459589f9019e1d1401f932314be0d44594857b163e028c0388b2d0a8606645784071807e407c06793230af601c4051832f14be007c595874513f208745788e110656063c1be816b15f90d4658f80cf007e4c8c1978a5f13f207f400f8b2b0e8a114429c929510661f3c1ca832b15e10cbe52f837115e107360e6924a81e32d7c061832f06c603c40ddc36306b22bfa078c0cf040e0e7c05e80f103750cbe5af8651065e0e7c0a483f6865f2d7c3288229019e030c1a88027155618dc19781eb24e60a8a197c027019e0cbc2bf8380865f009c040801f1c223dec7b3832e8c6f009c06792a90d421ba45a6913b0b8d15fe93990d686a32d7c32880cf01860a542fd82530dd2169c1a880cb0afe0e0468990d68aff033c45e857e86a3033c2fd86e90d42094c1138951235a028c040801f06a20d641748bbf0c6e2842329c87d011d19465af8651009204ba328c02718c918fe4a8891d0af504be06790e9025e0a7a31bca7f17822e1c603886f175d188e07e803d008203ea062c36b0189006e06793e700ca43a44cb826b00364e02309cba300d61e4a15ac2b50c45178615a85e081270ad40494123856a048a305c2b5253903f615a80fc852b0ad414a45af856a16ba2f9c2b5130506b615a81ac81f30ad407c4313856a0c4a024c2b50091081615a82048bb70ad42ed45ef856a27c2025c2b5009506be15a81ae8b970ad46104353856a0d4a2e4c2b516b916e615a88e08b5b0ad449741bb856a06ea14ec2b50539067e15a819e8b470ad46ad43cb856a0f2a21bc2b5086d163615a8d4c8b130ad469741a3856a068a2c1c2b5131d15d615a8a0280370ad400d4571856a2b222b3c2b51b55045e15a8116834b0ad40d241cd856a07322acc2b5156d0c4615a83108aaf0ad4309454b856a) (ReplayFast.packedGroup 6 0x24c06581cd01c2138c11c81a512960bcc01b8da31dc20bac19887b70ef21dac000806c810f24cc2bc91a723561a9c00a82d5103a127401688af141a13d44f38e150fb6090c574880f024a021a197c5c30fde005c16789630cd2004c85487490d6607bc29d81ed08ea1b4436785d70bca091c9154311a35a17545a642e58b861fbc00b82cf12c60ecc334801321522d342ec85d5057a14ec065922b05ca11c2167c5c30cd21fbc00b85a10b4e1a84449850100a60b3c4cc91aa843f11c423591ab0ea24194353860482fb05f41a583b8835f3aec59a853d1651036e06d9216833f473c2ca91f282874c740a0c14d11d503962e0826080f746041c740298c8a007c011874f09e2003c2fc8ffd001600a4253807b062100a6278801f0046191435985130a8e003c7fe800b0052479a06cc16b035e1efc1a2402989e219140f78029001e3ff400f91a701b21864832821e81b313c42fa85f9003e008c32281ef0da635b40078ffd0e9e10dc272402989e20cbc2fe8335065e13c42fa85f9003e008c32281ef0da61acc28985471ada003c7fe85fd0e9e0364136802901ca29bc14c858d028202040cf9097028505062fe801f20ae093c0a040d989e2003c06c8ffc865f0c443538e7e862313c42fc85f50bfa19144cf8fe704de3152166c01f0046370a154ca150c4a285a0a9c4e309be054c3b140379d36372c01b8e948043008491242779b16023a121cd9b24523642120ce05011d068e49f8e1c83432754047413d801e0e2a080cf9b0dca3e7206cc00b050d02a60f590b48113006c0fa864f0151018604082070c45014e013801f00a5006e013801f00a6082c2308721003e018405e808927ce029c5a2801b0b0d029e013809380920962048c01f019a4e5a044cd1300c203bc23080bd0416009c00f804906760abc5a28055051a02240e18ffa8113082c03b80710ace1dd203bc49d0ab2093a030c20b08c21c843978027003e326c5a280490d7501564dd926302a60cba029c5d30092344a019c9ad23f20154029400b8066007c0fa800b00bb16bc0b491fa801711ec0058891006607d482485fd003e017412e810125e90176005847b237900ce005847b09ad002e3a7800b08f614ca005c00b08f61d3c00f80230bea17e4854866500c202240f786b3123e1b4c2c4803303ea02441238441222607640f382851376024c2dc805d0ca248c2019c47b215202245a4801f004617d42fc866503de1b4c48f85470d66018424e800b088615e48d3845f246201dc9a885b90b46134c26a89bb0a3a35b405382a90f2600cc57640a781b22e7c12180a681b313cc57640a794fa29a454092b914e9022603086650bf211ec3a7801f0046129c044821f00fe47e411990c70a960684137891f17a5022600f80230bf217d43a784a70b4e199400580a70aed018633285f90bea007c011806100fe022411981ef0d66151c48f86d3066a11ec3a780d9012a039206cc0d90509039688983530279022600f806100fe1994854800b0e9e040486393d724720224072410180b605a48fc40e58cca17d400f80230bf21d3c35387310f6a1aec369858d0602093c30940d98702194484b40618cca17e42fa800b0e9e007c01181f50122036403082650d42029c42c40d9801619940fa85dd012217e42fa874f003e008c11986b304ca11040f3881a814f01842ab8617085a420435382a31b9d01862208adb01b10176264834104ed01661d2808e8017007c02c935100ba007c02c85f50046069c0cd80a7001610c40e1811480bb1d3c00f80590d6e008c3518339014e47e202cc47b0b4a016400f805d234e117c5ba405d88f6169402c874f003e008c16781f5074246f421885f921520d9c02e854703de134c26786d313c2040202ec74f046639fc03187270a95016602c801d08f601749d891bc80bb11ec2d2801f246200743a793b106720f443388e7f029e0cd407280290509016687a847b0e9e007c011805900ba17f42fa85f90cca1d8c40f833902fa09042d181ed0da6125c2ad849f0c2501763a78059276211ec3384059803e1d3c23d806100ba016403191f90346004411990970e9e007c16791bd066a0b3469d831086cf00ec9e343398e4e1a942ed407b80f61cc2188c6a7003e008c28985f50bfa382c45183d1003a168a014c01f004617d42fc874f0e621b4c35381ed0bfa18641a98c4b06823f8445188490051069623f84db034a158216cc1f527190ad6145828706f606dc908865284d30d1c1c0426582fa1b4c2b84243967a2eb45d087f5174d027619c839d0852004400e815303ea02742c08582844710542058ed0817f02fc02342118762194a029c0530621074e1a382d883a30da41e941cb8b7e0eba06fc24306cd030e14680c312b100d601a80de835f00d40e941ad8e9210ea0d0c48f0a9501e61bf837900f24402084c21118e62ac42a08c608203068c2b040e5834206b2053c061003a01040cd81a70b05010e0f389ba806f10140474035814e332c01b8043280a00dc02183b5006e1ffc2608101198a203c3ef8037119600d408483831a3a34dc0728d2c8213072c68b4101806e42a469940e588060f6a01bcd111a7a12cc01b8d2d006a34dc69e85bf082a039441187d90751039620a8544806f00dc6884039803e01c41468ba4806f042407288cb020200dc0198039196d)))) (q (q (q (ReplayFast.packedGroup 6 0xd64548801f15664df499f87c70f72032c3308aa7050a098c8678aaf022e2ad43128eae822f2acc9be933f0f9a20bc14b86cf15622cfc94a851d07c5043e4f3831b064a00dc5444105854e023a07ec1430b5103ee3538c9c81d314740b440e38e924fa442440d983860d6c48e80fa81871b1c161836d068502fe0b59164813b08ec01f9298810f091c05240858102289c70740778d7a1be437983210b821bfc0998d130b59017e5ea8bdd08a22f6a026c525146100be48e80ed022d001600a8fd312ce00147508e910b7e383c083881d146a2da463b9050805b2b042384019803203a46cd4019892a3a42002c01d27ae17ec00e8005093a4f5c2fe8e0f002a0eec9ce811f18ee378a002c01d27ae176411c8967093a00540a480050af603fc065844306c6261c24e8e0f273a12d408f851d18ee289c8bc8a52800b052424e85fd1c1e0054002820b01ee261c9ce84b5089a047c2ae8c770a0610f42254005819e0bc485482448007017c00185fd0031000e0168003174600b47ed80051c1e017c0178ac1009a4f5c0ab85fb002a04641dd939c809b3f6c017830f235500be002800300be3f6c0f381d7042a00bc0aa814d010a01dc21a82550099021602f814d005a000c0f381d7042a12248e6804d844a1b844c0402f9fb60014707800300be079c0eb93d712ce17ec017939d19c626a4238864c805f075c02f81df0a3e259c0168fdb000a383c2ec82150232013468982e1005e415c05f402d80be00b42ec8237029a08540eb81e70a161b848638003005225b2016c5fd0a16000c02f81e703ae077c2ec8215005a0cfc4c0814d0dc100b604285fb000a017c7ed81e703ae089437486a10e6a00b2042c1d70bf617f42858fdb0006079c67189810dd21a848d5800110f23a5a016cfe703d1006601490c6800b017c00290c700523f6c02f810f000a00b42ec801900824e5c041c687011d006610a810f00be00ac7ed8005218e09b404185c100320a1a041d0c712c219243908215094d00b686380451a26258200cc215008200ac08a83e6800b00147ed8ea0800b01bc02f810f02ae3f6c0ef81d704aa17248fe8215000a00ac0208083000600b42ec801913c224dc74c867d205e3a4200ccfdb04aa34640eb81e701f617f411d80030bb2144430f80e50032184440086a504e2122c86b8481235645045d389a917062e3c5798ba8810709547ed81e703ae077c03780830b91001602f81e703ae077c2ec800506b60214037833e810b3f6c0f380839a260a8a037c225014900168fe82550bfa017c7ed81e703ae03ec0028dcb00de36b46d98401081a20946d78db1013e087a037cfdb047609548fe8dcb000a038c7488fdb1b96103420b8fdb0bb2085425984951d2e222404e8e9a800b372c0418d9b1d22038c2df863c8007000c12a805f1fb6079c0eb81df0bb200141858117038a0b5416885c902ae1a141359065259901364a88c9a800b000c12a80050476017c7ed85d918ee043c6cd80851b9639ec750804d1d26476c4f093e709aa149c74c864f094614648ec80450eba3a443ec920a809b3a8473d8c77009a01bc3b3876d10061f749058e910b86048c32e8e99093a39ca042cd9b01c6372a002cfdb18ee043c002402f9222289c15d89fe800b31dc3608fb880073f6c00185d900be08dc1858c768007176401f808700be08dc185814d05e6431c7ed81e7028a366c7dc86c11b96030c15188a504c609f40228e9f01c600bc7508e7b0cfe0b6c682849d1d2219e41cb87d30fba1f5c08288030ee221340018601000a04c4163808501b23a6c0b984c302e23a6206cc18b131a180c06c40c38bb219149cb8906810f176402f8237061605347ed81e703ae00fc04380fd010225fc7508d9b005a01140c48dcb1d223ee407192651d36105c67981ca810f176402f823706163f6c63b406d81860a8a029c19d0352059a01bd2c705110006029866d0cca17f401b80010b861fbc00a80130022473c1db90a9005204f48638287047a2ce439881d3064631dc2904053810e01b43a885c3006e1fbc00b91cf2152129c2d38053024a06941059253171607fa0d2c5c30fde005c01b806d0ea217dc25385a700a60494008846b1fce1aec10f87310672420456d823880a7170c3f7801700a62cc2092c03704e9021e01b85c300da1fbc00b89c1179101b601b85c30fde005c009847103ea02240368a071382132c4928cd9010e0fc2070c74911c9021e1d991cf231a2402036c47103ea034404480370002170c1d987ef002e00448e790a90bee4c8c9319253050e01b41e081ad076224cc8ed92d509fa16c2036c471050e032c8e7926303ea034499183b30fde005c00884c119623f9c1e889252102186c350868d0a0209a201bc0010b861fbc00990a905160a1c01b81ef00a6199421c8304806f1ca459c802908720af2000c001065e0c7a000c5c30fde005c16783110002170c1db8e0f006e19a471087ef002e0b3c4b18015239e227449991ab0d4e0b54706881d05be283201bc5c3076619a41db80010fde005c16789630022473c85485d723b61d8c21885b10d4a12640f6875108e2498c06581cd01c2138c0d2894b1c3500062e187ef002e0b3c4b183b30cd212740168011239e0edc85482e516060c7c44e91b5135608ec40e808723b61d8c21886a520ca46ac23880dd24c6) (ReplayFast.packedGroup 6 0x6cc09981b50336069c020818b037e002405e80b7066a23a40c4819d02cd02de0d981a7036a062c0df8133033602dc1768114816f062c0d08009816e17f41068009251a124205bc20d001201040d981a7036a062c0df928d0266066c19a80b71286059c06a81628013062c94681b3035a0cd40d28135047e002429541a5831606cc09981a4835b06cc02485fd00f23aa405283e505a604420d2c0b70539068609a825c80130b8c00488b2833b02dc4a1418b8082475409f91f5251a07220c4c8bb10d505f62a98c570992133400093fd086502fe1b580be82e71b6447f413b86ee04ea0b8c02708e1026604c803e8193127406441578732173a0a7c1330589051631985ac81f3010407c41218a360c340be411785be0bac70641059c423a3416e8c7681fb14dc99940f58ae6003c33340978886058c337887880e700ec04b86d7004e03b403980f501e60264490825b00560e3407e83b11fb201bc19b814f095503f627380fd12ea0a8a07ec0fd0b3e169c0ea88b113e903f601583ef08b219bc0908550813303cc10c802e80df09ec4aa404b85d2260201ec2810abd00b64ce87251371006615391ed00ad005630a861903dd004e152830702cd003e052802900de00640228007005a02940098333001d004e00c86a700823fe45fa400f814a003c8af8041008a01bc0038ad3003200f400b801500260abc3538b63063205c2007c041005a01140378007014a2fd4569857f001e006400b80150612089448385230ca63b1c02585990f6a0f3c22a898a809708bc1378500801f0114037804b000e18ac164800f0e3a3154052404b808201bc00c804500260a2c08281b7050e0a2c0a28099020a0e0413c81a10dee1bf4025406f807a010407e80ff00de0ae468d811681fb03f408b802d003201049698bf50149045e037803d002208cc2d2811681fb01bc00c803d002e055c2e086690996221c2d480fd03ce101a0abc019121e006435387e7005a00f48cc80190d4e110c03792a90d1d026630d824080df006401e806f04b1006600c80450132001c0a6c0290149026601e8099029a055c3a8804100220a1c1558637005a02040528bf5277e49820a6c01902ae026402280170bfa17ec2fb86b3000e00b4040814d24ee07b20a6c0810032011402080990bfa2b4c2bf80070d66005c1c0826909fa340c6a0868d09861214108401982ae1d4404c823b007a01140208017002a004c008825904c217642fe85fb047200b431f8081029a12745fa84a704de183424d821f0031055e0ab818901320114020801302e617f41298007014a1ddc8af846f04ed05ce0ab8099008a01040b98ad3014a41940fa93f282e7029404c8011007a0aac12e8157008a0104135822903160674003857f0b8e05cc1c0419d802e004c19e91bd0c5e4edc3a781f517f209941ae418b89e200b20c4c099007a01220abc099007a09842fe801104b2176411c804102ae451c1358287031611bc7da8a331d2d055e01e809904c217f400882590bb208e40208189088603fc7da89a920ca055c4944189802a0b4404c803d04c217f400882590bb208e4020818904c60a1c832818b08de39642378e85136a26bc161899c831300f404c82610bfa004412c85d9047201040c4828720ca062c2378e76831703fc04480a88313026401e82610bf6004412c85d9047205cc2fe8041236e055e01e82610bf609640b985fd005a0e0204cc335013200f4008823327ae13c411840998572004405280cf013207ac159829e81330cd4191803d008a0104008809927ae3f248cc85108133033c01e80450082004411e89970a2100b601e809909f600b204cc15701320ccc01e826104b208943538017002600443b7899100f2011402082b512d213bc4ca87510ae9055e03c803d008a01040659263073e0dec15a800708f2331a04cc03d09f60ae2016c2b9002e004c008876f008a01040168099036e055c082409980f200f4022804105160a0c2bf86cc805b01e40208099005a0a2c14186111b3d00b600b801300221dbc0228041036e055c15a8653244a02640088041008a005c009876f02ae0ad414381a9033a00b204cc017002600443b7803d008a0104130857f24ca377c0b48099031225bc27789cc8133026460b4189857628ec2778c7082af0114003827d031100b614c816704a60054008802d02ad062601e82610bf605340c493550ea201041418011007a098412c85d9047217ec0a68017002a0a8c28d81e115761e8c1c04189802200f413082590bb208e48328041050617ec0a6804508de4d54932892d011d053603c814d010105ce137827082e311ac0d0414d893a004401e826104b2176411c823b008a005c2fd86890ec611ac00cca3300323a5a0a4c727196a0f2c18a414584d602920a1c7510a9104f65cb8b9d26de29da098ce551c7e12dc7c64125a2be0292091cdc525b2138c0cf411f8aaa072208bc029046901d608b81bb00e904665f590d8822f2a6c00f8ab3056e296a087c42f021101d60678a9b0636007c559937d267e1f2c3d888c9021e01d413d80bb016a0194151925b0e5e086c1128a89233a465c556407580ea094c128829480eb2a6c08780cf0636007c559937d267e1f1c3dc915f053e098c135827d1522433c557804900ea0e04874872106aa23945538acb03ea0ed4702410f821e)) (q (ReplayFast.packedGroup 6 0x9ac1b040f98ffa094c4594063a10a3f4c7fc4053808a02742f880f100a601141f383f880a7178c0318045013a17c407883c5042a06cc0d4817508da35ac0298fdb01622582078c2150102487c09f8b6701e20bf408f85e323ea40cc23640f1836e1612018c0291d6a47f435e80311e0a17c477e84a30be23bf433e80071e0647f478083c51dfe371c32c8898813b47f435e40319dae17c4767867d09464ff476a80310b6a17348fe92690bd60f144228ed110a2371a018d1fd1da500a675a8029013a47ac11f8031013a1ad411d85f1042a170c0038b7f116a1222018c24b23d6266a014c0f10bbe08ec4cd8031047e38646d08ed702ba03e42f08029112903e6179830101f103c675a823b1c3203c476991eb133608fc6d0803120de3b5c179830102ba03e61098e8481e3179c1a892991556092a06cc2210f4103269cc827f0b820a8423d84ca815f2a840938b98815b288c50692e513cd027e01386bd003e02c455582bd0149025640083330811020e10b802b01b20bc4127407f8b1236fa03ecab312f20aec54d4019800e098200ac26b19b9004e143801505160df403c808f0032004c908886b0c5203fc0b483e7000212ea009c019011e1acc1458287262e09b400982b9201a000443e80890a45004e01089750bb2004c0f6406b855228c202ed2f3025204ac541405b801e071a02bcc19089e26e2009c0a5000b007400182530026170c2e0859720ca0a1c2fc800503ea015c0f7901709fe23c404740058b820d54001800504a6004c00e82870bf2019418485c30b32015c0f78b0b24ee4994064898a80af13ac15c401d8006001418480130536148c2fc80030b8617041bc801d0102003c09c848308a9007612984b109a6262a002c00304a60cd2001c0130b8617042cb805d000617f400e8225000a09ec0479065202e0304287805b011242d2002c5c10b8601740414003829a017400985c10e920074002827b00061bdc68987310bd1000e8328749000640e458590b50bd2015c2378fb5029211944b640058e92170400290850d7500160358013003a0a343a4805d0b86166437b807d057205dc04480cf0456148c398807100c21a94002864680fb3f247a1873080d7004c00e805d0b8617042cc83550bba2b042bd80570aa601f4249926504860914035407d803a17742bd896c80bb4b4c2fd832280b71bf437b805b08d6419430240138bf6017403f85c105161c2414283791cae165c03e921705320a348a18beb0bb208547ed809f046e0254056923100261604725847080272fac00981870d9e330a056c5c10516170c07b895105e2159c1278070812b03e49a8405d80fa0de404a85c117d6170c2cb8cc30d9e2bfc02e808e813f0e1c2f0805a812b165c03e85c105160a1490b80950d02170c047809f11361f04191850e813f0c541948002812b01f491a807f8b821a048d6407d8b8201de1be88a8803b16642ec87490bf6431c8378a8f003a0b5c368837d0ea90176086901501e1015e84291aa804b05ac19581f706e2051c1618917072a1c343878025017d005e8c080a4800f005c31580070bfa0b3200bc2d3000e02bc024401182960b2a003c47b05a60b2400f80070fde005c02e8661002205dc00f81f5000202c449289271139004602b82c9003e001c3f780170022431402e81eb06360194503927b16ee3fe40b38443026e10fc57140578592007c00387ef002e004402e8661007e4f642e580b10152249c4d591ed046a015c1e892631961015e400892500ae22ca02ec20b279a007c2e5859a80af058c16c404b89a612c4038403d88a6007c9d340338e9212b47f14019803200cc013805c806700cc00c802723d6142c01e915f004e01fc145820d0f3e008c0be89810286169c5b18104807b11ac0c6808e806700640ce82570b82009c01180330c5a1d342534033833a09543e18777014900660138019006609fc02591f90079012e02b825704aa00cc00c802700f21f0c05687770502012a02bc19d006700cc2fd803e8067142c00c802700ae00cc1424057803200ec013805700fa21ac974897280af009c00c8095007605c40d0808f23d6095c07d8057062e0624010820e80af009c2d74019811e05c48f5803f04aa17ec2fb80191c0a0a9c143809f184e420425e8f19068e066a00cc019007e095c12a80a50eee01dc3e14019807e17ec0b88257011e009c01191eb0032015c3a4860f094d06768f58007033906860138878833b27041e387c2826f081c05e8175007e494c99181bd026e257a0cdc6a10d1906364ea8286831749cc054418983a2023a0bec79f22d217cc27c4169803e063444b8127055905860b0897c82cf007c44989ab0b8a22743f78389252d04d600f8a2d1546049c5cd41178e0601dc382410598ee045c0824115977629fc5de8bc10d8a1cfc0fc40f1988611a47b083f51ead03a6078807901e2045407481ae822b045458e8537163104568d380f194b603542a18b1c81ab147408a8a5b0a7e03545308b29161203c44c2813505762cca09ac63101c103c636788e701c218cc31683e319b20a0401f925325be128206ac0f114b614fc5898a5b0a3a14b458b80230d9e03841f1817d01aa12143518b4c822b14e452d40d58dea14ea05bc1f50c161592020d0651855002e1268da680134d4405e8009001606d40b484708013) (ReplayFast.packedGroup 6 0x16c00980190002000c2218e11003a011428e894b09a2061408e8058808b03bc05e80f700b6384405d8133016a027c2f089430a2e0594024831b00062794051801300320004221801f008a04d402388d50afa20a48118fa7154e2a943128ebd1ed9011e0578a2a808b03bc05e80f700b6384400189e50146110c00f917919ce4cfc3e68787032a0adc531401d82120072020c5a70b2e03bc020864b008a03bc05e80f700b6004c00c828504e610740b48e10808b010404f80928083167c07780bd01ee016c05a80bb002600640008003050a2204137861b083a07540478ebd074900760229179144d004e009831b25a6004c18d87490326000c2b1401380320004001809f0886004c00e804100f202040238363009e1784353874900ba2c2c36783d722f2023c5138e4f1c7a121c20c807e80bb148c32780a4808f01e40208019000602ca020c019025a006403b80470026110c00f805d153630345f38c1915fe103c29c804080bb2e3c023c01d00ba0064023801f06c61c242a6874900ee00cc0c98b4115bd011e00c809f003e012403b804680bb004c000844322f2147426988dd001e04e2027c08522f214745f84047843a2be2020c7431ad1004e0098003189900e60a881408027004c03c800307b9004e00980790032000401c8e0f07ce06447de88f50a9a0fb4214808680730064009809f01c2012403c8003003e2b9c01c837d023100e6001801f15ce2a5402e803914562fb45508c3d02d614b48b787810f72206486790f104c6010201cc04f15b230240f18cad211e1e043dc8819219e43c413190651931004e03c80190002000c04f801f008e020402280490e9237741be80390262004c02ecb99009e2f1a009c00300f201140408e2100721a5400c809f008e1d246ee837d06c6012400f805d1612018413d80130345018603c8003008a027c023804900321d246ee836306fa00e40408e210d2a017455089e517da36043c087f3003e30fc32a8ae70bc20004221925b20ca0c04615806107fe384a030c421077a1ed4597405d8006007c573828d0dbe110c0278a5115b2302429f810b018a05ac38687110f021ee43f9834504c6181c83286271932212c3cd826710aa022c211404f8e8a0adc53180d51451012e327817a808f0204707804580ba063a00cc061000e027c97180190b82022402581eb0002000c00f80cd014e032c2fb9253009e05141c091ed1a060d840228b6901ea048402387350e3e00ac8ab82d480c3006404480a9003e4e5c04f80070a2a4e5200cc0070006027c2218019017a09841f48529013e001c13083288033006419481eb013e018c345806080c7012c24e80070002027c06e80de80c300640038003009e01844fb8b192502383c276800f0ae6366458a8feb0461018600383e88033027c00c404b800e1af403185f70bce020c0548007013e4b8c30f80010006110c00f8091028a498c92981f50d2e02dc068860b03e20184084804b0962318c31d882d1749020e003800a80c7001c0f58003013e07d4068906500c24c8c19481691c1d015632790d880a7081c0018696809f081c001809f0d2d011644680a08063218c304847c803b000c0fa400b811249ca000c01d000e0c6c00181f50002027c02480b1277e0cd466186a7008a10fc005830708c6013c0ed81e503ba00c43af404f9fc24c1c0878938808b007404f8049066a000c0fa80d1116605541e488ed039a000c00e809f0092007c18d8b008063000c221801f0c4a0f64638400b80163b8a00ec0010d79006e29384df1fc2138435681df067d000e05280030416027c64d40038036000c2cd801c8037000c05d80b5017a007c17a801d000e03bc1058461013e006c35a89c1055e00042c381ef0d6600c402a804f0a2e14342528045050a08142918b8c809f007c001801d016a02ec17a8d54808b0d5c04d86dd21d2001445e4031867627041fb818327ce20ec0a98437057a0d3c018401d803a000c105801f008a172c9e64045811e000c1f480e9003e2c6c05e80a3160a296c4fb874503322bba00ec0030652000c05e801d0bce064470783e925010076022800301de007c04780bd009e006c0008053014a435c15e90b5099609ec00e841d1e4d014e00f8003003602ec05a82f50ea203bc10580531286065c398405380060c8a027c08f009e3d3c4878322808b0294230924f09d1000e04f8049000500c604d82848007027c1308031019a118400d809f17124b8c077820b008a000c1428053241e0292029c0bb016a485c1468519044e159c04180708007176405e820b070209ec44288b90dee40b430e80030a010116077820b006203342ec84610036027c05d80b521b207540c2902d02e64b8c0a14031813e0962004c0311d6a00a404e8009000e4f1424e84c7098a3aa48fe804500a63c147818f011dfa16ec33e85b710b621743ad884d0cb2163a029c007278a131c24e84c51d5201148fe87090ce6014c7d08fa30cb231d2029c0451da617342da8ecf24d219f42c585ea808b1b9c080400980124f1426387fd098a014a004c09d000e2aac0248009051500c675a8029008a00c2029ca4d1165011604e85f1008a0f1418180f100a61ff403181b3035205d425c88011166025445d80a480c701149fe809d078a17c40298063060608541f383a3040603e49df8381014a))) (q (q (ReplayFast.packedGroup 6 0x378c052915f1c421a4c6ef8769182613b460b91a7234200e40ec826b053d007600c8011003a28cc0ad8e0e803b02943bb802305723504008915f002a01e400b8c1b17ce1cf43638de3002a0044607863900322f3c0028a331c1e1c6c0958c130ed2377a00cc2b9014a008c11287770081005e135915526e5005660c8011800a378c0088019057202e400b826b111e00b401a89d1238e1f343c387cb0f6226bc00e82c103e6005403e813b13950076032915d05f2272410d8043053d005e0088019139e378c15c823b01720a344da8365002e419444789c5135e00b431c82c3267e00943e587cd0f8e1ec43fc87b925ee401c002814705f2245c2e881cf003900660fe8004802f00446f182630032005c00240259bc60b0c1b28011139e00ec99f89d10f8e01e43dc8d7300f9005e4d789b503fa005c01d802a803302e413782b900460112008cde3057202e401182010576004400c802504c609bc0148045844a0106199914d0a92097a014cbdd063a00ec0148c7480770b0c18e83650786471a012cde3002200641b282bb04020ae411d80b9051a41944478c5b17ba031c18e82c3004a2acc03c8c750d8e471c8e187cb0f9a1f1c82f87b10ff21ee438c90072562001417c85d1084e109422483e080230aec6f182b9017209ac008888f006a0dcc63a403580260df4368910b022d00a603c802880630d8c1b280e717ed004615c82bb040202e41358065111e2f740088c6f030a00547308de3038a0b0463a831d0e820e543e587b122ba20046344011806201f40b682bb00220df46f18c750a5e3e54002401189ee00c403e82bb0172451c62d826b0402034c01a835f03c20a8c9028010806b09ac3688c750e8236e2018c2bb0172451c62d837b26e648f406986d907e631bc008c08f08d6004495a402b93a201e44bc401380f2001c00980a526e20c6c014c07d004b006c002401d884a109c22383e08037005c00c8009028e06ac5e7401997ce0aec5fb4017935e26e401289b480270bec0524009824e0dac01a4005944628ec15d896e80070004001806701fe000404780b50006019c00f800521ce09ec009929924d22c6c0058008802700040018067000a439c13d808f016a42a4004c8f1077e0292002c001011e02d405e80bb02663aa400490a91d6a029400982851daa23c4135826f04463f6425e8acb00f6036c20e800509b1004e06680c88013000475480bd0006019c94c8001227a02940dd8008801b00047b381eb0ced002e85482948013029457c8e611cf9000e047800100163ad40048003274244ec00684c11baa3b5420d8ed0801b000475a93a123d63b4c76a8ed71d9e00340918ebe8007000c004c001001636840008eb51fbe16742d9859521ea127485480b5199200a400480f3007e03b404c891d2542041c1788ed324d23b5470c8ed70b223b3c00680310c423afc27b85cd033e4934148801b1cc9002e1d3800b011e004c01d80f3007e03b40bf80bd016a006400b821504a200ac1788072802f0e9c2ef80130032005c05a80990002009c06e922500de3b4c732828f1cee3b5406c82be8033005c00088f0802f02d404c80bd02fe00ec00081eb0502053c57f8ea880270e9c000803f0026001c12881250319004e00083a70026006400b818c8033009c0c580a48027004c9bd801900020e9c283401981520292009c001074e0fea005c0011b41000e07f8001802600040018443003e002c00c80a3017a0644267824f18c601c41588c31153e28d461a87071729002e005871f013e0074359832c803b002c3978019017603bc07b82f1003a146435286830ab202f402d8001013e1a9435384a90b910076005801901ee03bc35380bd00b60cd41918e0f02d2006405e800b0e5e004c86c8381083a3a3a00cc0130032027c052839f17e9002e04f800b00a6007201cc381083a384200ec0a50032002c0098bf48017012401c85a701ee03bc023811b002602f4001801d070209ec2cb806d0b561b641c28951008201144a5805b003200042218c0b009e002c0b9404f87aa134c25881148093013c023c013017a00741c080390b5602d405d89430a2e0d2402384448083004c1c08003013e15842de81850626046c028931c8073007413d8013017a0e0407780f700b60004001809f008215842b285bd030a23bc28b80390e6a046a020c01d04f6004c05e8381013e007c0228041009e011c02482f4809f027c2f04047802602f400e838101de03dc05a80bb128617bc28b8af5030208b40524045813e06144778cdd0a2e00e4149404181de02f407b805b0032000480a808f090e03040af84d3096228d200ec04101de02f407b805b016a004c00c80010006110c02280471c22023c027801d1ae23c9a027c09f00b20584027405984923672027c2e9017a004c0018443003e27cc5098a0b142e01ac4f18a1505620dbc50083591411011e02280ef017a03dc02d8013003200040018443003e4ecc1ba88d5009e158480a8047090d013e05e8013083a027c0c2923b0756145c7dd8259047a39f2023c375276627942b0894b202a15f4060882705ce0e4c40c8a27257e04f2022c13301de02f407b805b016a02ec00980190002000c04f80490bc2250c28b804506ea10740c28561202a121c0b4839101cd011605d8133016a027c2f089430a2e0c6c07780bd01ee) (ReplayFast.packedGroup 5 0x400a4011819e00048af829f001e09ec8d94007800a007c49880a500120d8c003801117562bbc5c78b83115a00dc0b58a3316f64cfc00b821b025d005e506814700020bbc13180159976004e832800e802300141b180a5000e007c49880090002432c0088a1d1476288c4fb8745006e28cc50c80ad05861f2c3e387b10f7235cc0dc80be8023001405280012196007c498800907020d8c0038003019e049c008820b069a46cc17b805b011e43d414080b5106e3acc70f4011800a029400090cb003e24c40048381001e41948c0827b07be038c8af400f82c6000a004c003019e436402a826b24b6058c000820b23664db46ff8950800f000c00090cb003e2a6c5598a5b13ce29e49be8745006e0cac1ca8a890f961ec40038a9100aa2aa2003c9e70002007c16182f9043632ec8af8830800b05340088019179e24244dc82b9014a005400b821b001e2f9c004831b000e094c6f180050586004c17c8c1b07ca1ecc3d7873d0d8e1dcc3fc87bb2562030c131808d039e05bc8328287181e028c02b86390d5640fc075808f08d61c6c1ea806902ae197a004c011001e2f9c00c8bcf137200140a3801b00fa378c51980088037004403c8c1b0036305c8d38ddf0032005c0078be7011e14f41048751000a2f3c6f183e514660704161812b11163c740db8e0e803700440078be700f2306c36389b9000a07ec00a8457011e471407e400f8572029400b822900320044011826b0036094c2fd8d0326e628cc0ad8e0f001e04e408983268037029413582b9002e089c11480190022006c0039353146600740ad8e0f001e45a409c811301ca0c9a00ec26b06f605e488484bf0361006e00d80a5228e006400a8a3308d63b1200dc2b9014a378c0089147181e015c1358019002604441438c1b00fa056c20980a3250e305c00d80b121ad006e05291470821005e15c80a5002e0074003801b04d60a7c143825d01ae26b200dc01500220ae400c80171bc600740098c1b0e7a0014003831b014a457c607863900ae2f3c5f3801b05861b1c54d871b18261bac01291a708de3c84791402580320ae4052915f0022007418d8be7002a378c0098c1b0e7a2f3c60786390d8e1c6c60986eb0586377c3498e8c803b0ae412d8017814a1ddc01182b91a8217ec008915f00322f3c6f18017001e02ac5f39041058600745198011181e015c2358f1a803b004400c8bcf05860054607863905720c6c0098e8d18361a4c39e86c71bbe1c6c3b48c12802f378c052877700460ae46a080150022457c607863900322f3c00e831b0026001460d873d004a103c09580171bbe2f9c3b486c70e36304a012c0111836)) (q (ReplayFast.packedGroup 3 0x1c09980a50012000c06780012196007c047800b063601d4009821b05362aac081901f03e2003c0269385007a025c02582530376017c006867b028e0bfc5fb401380060004865801f22be008458881bb1795002e00280a50006007c005915f025e2c42005c005000e029404780bb002207ac136826f0266002400180012196007c009800f009a4e1401e843d095600dc11384591282017c1fe83250016391c019841c802700440028007014a07ac13681330012000400f820b203e0564013802f006e49a451d8bab17ee3064018888b17b9004600a8004800f001400080a50022001c55580ff203e09ec0094015814a) (q (ReplayFast.packedGroup 1 0x1c11d803f25b605dc05d80b50006407c0b1915f20ca10f48c084ab113609bc80a8b470d6212342714007800a001c00881eb0516001400881eb04c6) (ReplayFast.packedGroup 0 0x5280050002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29167 : (runProg 6 (evenMask 217) (s29167,get4 s29167 0) p29167).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2985 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6185 := (m.poolC false [17, 27] [30] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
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
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  intro h18 h24 h36 h44 h76 h82 h86 h88 h90 h96 h100 h102 h108 h122 h124
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s29167 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3694,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u15 Z766 15),(R (R Z4952 u76 76) u90 90),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1931,(R Z5677 u102 102),Z1931,Z1931⟩,⟨Z2700,Z7014,Z2700,Z2700⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3886,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R u86 Z1122 86),(R Z5110 u90 90),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2112,(R Z5802 u102 102),Z2112,Z2112⟩,⟨(R u49 Z2932 49),(R (R Z7218 u18 18) u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z403 u88 88),Z4458,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1369,Z5255,Z1369,Z1369⟩,⟨Z2319,(R (R Z6182 u18 18) u82 82),Z2319,Z2319⟩,⟨(R Z3224 u122 122),Z7380,(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4773 u96 96),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1549 u90 90) u96 96),(R (R Z5521 u90 90) u96 96),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨Z2495,Z6659,Z2495,Z2495⟩,⟨Z3451,Z7752,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3741,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z940,(R Z4999 u76 76),Z940,Z940⟩,⟨Z1998,(R (R Z5721 u96 96) u102 102),Z1998,Z1998⟩,⟨Z2755,(R (R (R Z7052 u18 18) u82 82) u122 122),Z2755,Z2755⟩⟩,⟨⟨Z244,Z4030,Z244,Z244⟩,⟨(R Z1177 u88 88),(R Z5144 u96 96),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u44 Z2138 44),Z5851,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u127 (R u124 Z3045 124) 127),(R (R (R Z7237 u18 18) u82 82) u122 122),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨Z455,(R (R Z4561 u36 36) u100 100),Z455,Z455⟩,⟨Z1397,(R Z5281 u102 102),Z1397,Z1397⟩,⟨Z2350,(R (R Z6206 u18 18) u82 82),Z2350,Z2350⟩,⟨(R u127 Z3250 127),Z7615,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z705,(R Z4818 u90 90),Z705,Z705⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5543 u36 36) u90 90) u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2531 113),(R (R Z6757 u18 18) u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3545,(R Z7831 u122 122),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3794,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 Z977 24),(R (R Z5023 u76 76) u102 102),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2029,(R Z5749 u96 96),Z2029,Z2029⟩,⟨(R u127 Z2837 127),(R Z7136 u122 122),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4134 u90 90),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1235,(R Z5164 u102 102),Z1235,Z1235⟩,⟨Z2167,Z6015,Z2167,Z2167⟩,⟨(R u124 (R (R Z3123 u108 108) u122 122) 124),(R (R Z7262 u18 18) u82 82),(R u124 (R (R Z3123 u108 108) u122 122) 124),(R u124 (R (R Z3123 u108 108) u122 122) 124)⟩⟩,⟨⟨(R Z510 u90 90),(R Z4598 u102 102),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1469,(R Z5424 u90 90),Z1469,Z1469⟩,⟨Z2367,Z6339,Z2367,Z2367⟩,⟨(R u63 Z3268 63),Z7669,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z721,(R Z4856 u96 96),Z721,Z721⟩,⟨(R Z1787 u36 36),(R Z5571 u90 90),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2568 113),Z6899,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3848,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1022 u82 82) u88 88),Z5068,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2065,(R (R Z5770 u36 36) u100 100),Z2065,Z2065⟩,⟨Z2886,(R (R Z7179 u18 18) u82 82),Z2886,Z2886⟩⟩,⟨⟨(R u24 Z359 24),(R (R Z4214 u36 36) u100 100),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1294,(R Z5211 u96 96),Z1294,Z1294⟩,⟨(R Z2237 u108 108),Z6091,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3182,(R (R (R Z7289 u18 18) u82 82) u122 122),Z3182,Z3182⟩⟩,⟨⟨(R u44 Z585 44),Z4718,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1499,(R (R Z5468 u36 36) u100 100),Z1499,Z1499⟩,⟨(R Z2398 u102 102),Z6571,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3326,Z7710,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z748 79),Z4898,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1896,(R Z5621 u102 102),Z1896,Z1896⟩,⟨(R u113 Z2635 113),Z6974,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3703,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u79 Z788 79),(R (R Z4967 u76 76) u90 90),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1935,Z5702,Z1935,Z1935⟩,⟨(R u49 Z2719 49),Z7032,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3982,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R u86 Z1126 86) u88 88),(R (R Z5117 u36 36) u100 100),(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2119,(R Z5808 u102 102),Z2119,Z2119⟩,⟨(R u113 Z2956 113),(R (R Z7224 u18 18) u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4513 u36 36) u96 96) u100 100),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1376,(R Z5264 u96 96),Z1376,Z1376⟩,⟨Z2329,(R (R Z6190 u18 18) u82 82),Z2329,Z2329⟩,⟨(R Z3228 u122 122),Z7416,(R Z3228 u122 122),(R Z3228 u122 122)⟩⟩,⟨⟨Z671,(R Z4799 u90 90),Z671,Z671⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5528 u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2504,Z6695,Z2504,Z2504⟩,⟨Z3458,Z7764,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3759,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z950,(R (R Z5006 u76 76) u96 96),Z950,Z950⟩,⟨Z2004,(R Z5727 u96 96),Z2004,Z2004⟩,⟨(R Z2778 u22 22),Z7108,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨Z265,(R Z4070 u76 76),Z265,Z265⟩,⟨(R u24 Z1187 24),(R (R Z5149 u36 36) u100 100),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2145,Z5857,Z2145,Z2145⟩,⟨(R u127 Z3056 127),(R (R Z7241 u18 18) u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z472,(R (R Z4570 u36 36) u100 100),Z472,Z472⟩,⟨Z1405,Z5294,Z1405,Z1405⟩,⟨Z2355,(R (R Z6212 u18 18) u82 82),Z2355,Z2355⟩,⟨(R u127 Z3254 127),Z7636,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z709,(R Z4822 u90 90),Z709,Z709⟩,⟨(R Z1733 u36 36),(R (R (R Z5547 u36 36) u90 90) u100 100),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2535 113),(R (R (R Z6763 u18 18) u82 82) u122 122),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3564⟩⟩,⟨⟨⟨Z88,Z3800,Z88,Z88⟩,⟨(R u24 Z987 24),(R (R Z5028 u76 76) u102 102),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2034,(R (R (R Z5755 u36 36) u100 100) u102 102),Z2034,Z2034⟩,⟨(R u127 Z2847 127),Z7155,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4150 u36 36) u100 100),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1273,Z5175,Z1273,Z1273⟩,⟨(R (R Z2183 u108 108) u122 122),(R (R Z6034 u18 18) u82 82),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R u63 Z3140 63),(R (R Z7269 u18 18) u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4638,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1479,(R Z5432 u96 96),Z1479,Z1479⟩,⟨Z2377,Z6487,Z2377,Z2377⟩,⟨(R u127 (R u124 Z3291 124) 127),(R Z7677 u122 122),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4862 u36 36) u100 100),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1809,(R Z5583 u90 90),Z1809,Z1809⟩,⟨Z2594,(R (R Z6904 u18 18) u82 82),Z2594,Z2594⟩,Z3615⟩⟩,⟨⟨⟨Z152,Z3866,Z152,Z152⟩,⟨(R Z1048 u22 22),(R Z5088 u90 90),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R (R Z2078 u100 100) u102 102),(R (R Z5776 u36 36) u100 100),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨Z2897,(R (R Z7185 u18 18) u82 82),Z2897,Z2897⟩⟩,⟨⟨(R u24 Z372 24),Z4242,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1301,Z5219,Z1301,Z1301⟩,⟨(R u44 Z2243 44),(R (R Z6102 u18 18) u82 82),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3197,Z7321,Z3197,Z3197⟩⟩,⟨⟨(R u15 Z620 15),(R Z4736 u76 76),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1504,(R Z5474 u102 102),Z1504,Z1504⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6595,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3352,Z7716,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4912 u76 76) u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1913,(R (R Z5654 u96 96) u102 102),Z1913,Z1913⟩,⟨(R (R Z2668 u36 36) u60 60),Z6985,(R (R Z2668 u36 36) u60 60),(R (R Z2668 u36 36) u60 60)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3726,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4972 u76 76) u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1939,(R (R (R Z5710 u36 36) u96 96) u100 100),Z1939,Z1939⟩,⟨(R u113 Z2733 113),(R (R Z7042 u18 18) u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4006 u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1133 24),(R (R Z5128 u36 36) u100 100),(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨Z2128,(R Z5815 u102 102),Z2128,Z2128⟩,⟨Z2983,(R (R Z7228 u18 18) u82 82),Z2983,Z2983⟩⟩,⟨⟨(R u65 Z437 65),(R Z4522 u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1388,(R (R Z5269 u36 36) u100 100),Z1388,Z1388⟩,⟨Z2339,(R (R Z6195 u18 18) u82 82),Z2339,Z2339⟩,⟨(R u63 Z3234 63),Z7434,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z693,Z4806,Z693,Z693⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z5533 u90 90) u96 96) u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2515 49),(R (R Z6731 u18 18) u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3465,Z7799,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3763,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z964,(R (R (R (R Z5012 u36 36) u76 76) u100 100) u102 102),Z964,Z964⟩,⟨Z2010,(R Z5734 u96 96),Z2010,Z2010⟩,⟨(R u86 Z2794 86),(R Z7117 u122 122),(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨(R Z273 u22 22),(R (R (R Z4084 u36 36) u76 76) u100 100),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R u24 Z1191 24),(R (R Z5153 u36 36) u100 100),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R u44 Z2149 44),(R (R Z5887 u18 18) u82 82),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u127 Z3063 127),(R (R (R Z7247 u18 18) u82 82) u122 122),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z483,(R (R Z4578 u36 36) u100 100),Z483,Z483⟩,⟨(R Z1418 u60 60),Z5303,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2359,(R (R Z6222 u18 18) u82 82),Z2359,Z2359⟩,⟨(R u127 Z3258 127),Z7646,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z713,(R Z4829 u102 102),Z713,Z713⟩,⟨Z1758,(R (R Z5553 u90 90) u102 102),Z1758,Z1758⟩,⟨(R u113 Z2540 113),Z6822,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3823,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1004,(R Z5051 u76 76),Z1004,Z1004⟩,⟨Z2044,(R (R (R Z5760 u36 36) u100 100) u102 102),Z2044,Z2044⟩,⟨Z2855,(R Z7169 u122 122),Z2855,Z2855⟩⟩,⟨⟨(R u79 Z335 79),Z4170,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1282 u90 90),Z5182,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2187 u122 122),Z6064,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u127 Z3154 127),(R (R Z7274 u18 18) u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4662,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1490,Z5451,Z1490,Z1490⟩,⟨Z2384,Z6540,Z2384,Z2384⟩,⟨(R u127 (R u124 Z3296 124) 127),Z7689,(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4867 u36 36) u100 100),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1815 u100 100),(R (R Z5599 u96 96) u102 102),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2610 49),(R (R Z6908 u18 18) u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3620⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3876,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u86 Z1057 86),Z5098,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R (R Z2082 u100 100) u102 102),(R (R Z5783 u36 36) u100 100),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R Z2907 u88 88),(R (R Z7191 u18 18) u82 82),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z386,(R Z4374 u90 90),Z386,Z386⟩,⟨Z1311,(R Z5228 u90 90),Z1311,Z1311⟩,⟨(R (R u44 (R Z2263 u36 36) 44) u60 60),Z6147,(R (R u44 (R Z2263 u36 36) 44) u60 60),(R (R u44 (R Z2263 u36 36) 44) u60 60)⟩,⟨Z3203,Z7341,Z3203,Z3203⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z4742 u76 76) u102 102),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1512,Z5491,Z1512,Z1512⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6615,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3380,Z7730,Z3380,Z3380⟩⟩,⟨⟨Z758,(R Z4922 u76 76),Z758,Z758⟩,⟨(R Z1922 u102 102),(R (R (R Z5663 u36 36) u100 100) u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2672 u36 36) u60 60),Z6994,(R (R Z2672 u36 36) u60 60),(R (R Z2672 u36 36) u60 60)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3733,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z4981 u36 36) u76 76) u100 100),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1943,(R (R (R Z5714 u36 36) u96 96) u100 100),Z1943,Z1943⟩,⟨(R u113 Z2744 113),(R (R Z7046 u18 18) u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4018,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1167,Z5137,Z1167,Z1167⟩,⟨Z2134,Z5832,Z2134,Z2134⟩,⟨(R Z2989 u60 60),(R (R Z7232 u18 18) u82 82),(R Z2989 u60 60),(R Z2989 u60 60)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4550 u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1393,(R (R Z5273 u36 36) u100 100),Z1393,Z1393⟩,⟨Z2345,(R (R Z6200 u18 18) u82 82),Z2345,Z2345⟩,⟨(R u63 Z3241 63),Z7567,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z697,(R Z4814 u90 90),Z697,Z697⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5538 u90 90) u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2527 113),(R (R Z6751 u18 18) u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3506,Z7813,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3771,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z969,(R (R (R Z5017 u36 36) u76 76) u100 100),Z969,Z969⟩,⟨Z2024,(R Z5740 u96 96),Z2024,Z2024⟩,⟨(R u63 Z2814 63),Z7129,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z284,(R Z4100 u76 76),Z284,Z284⟩,⟨(R u24 Z1201 24),(R Z5159 u102 102),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2153,(R (R Z5962 u18 18) u82 82),Z2153,Z2153⟩,⟨(R u124 (R Z3119 u122 122) 124),(R (R Z7255 u18 18) u82 82),(R u124 (R Z3119 u122 122) 124),(R u124 (R Z3119 u122 122) 124)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4590 u102 102),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1452,(R Z5419 u90 90),Z1452,Z1452⟩,⟨Z2363,(R (R Z6228 u18 18) u82 82),Z2363,Z2363⟩,⟨(R u127 Z3263 127),Z7660,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z717,(R (R (R Z4849 u36 36) u96 96) u100 100),Z717,Z717⟩,⟨(R Z1762 u100 100),(R (R Z5558 u90 90) u102 102),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2544 49),(R (R Z6884 u18 18) u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3842,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z5062 u96 96),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R Z2051 u36 36),(R (R Z5764 u36 36) u100 100),(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨(R u24 Z2872 24),(R (R Z7175 u18 18) u82 82),(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u79 Z344 79),Z4194,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1287,Z5187,Z1287,Z1287⟩,⟨Z2229,Z6075,Z2229,Z2229⟩,⟨(R u127 Z3165 127),(R (R Z7280 u18 18) u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z568,Z4690,Z568,Z568⟩,⟨Z1494,(R Z5460 u96 96),Z1494,Z1494⟩,⟨Z2393,Z6555,Z2393,Z2393⟩,⟨Z3319,(R Z7696 u122 122),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z744 79),Z4886,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1886,(R (R Z5611 u36 36) u100 100),Z1886,Z1886⟩,⟨(R u113 Z2624 113),(R (R Z6914 u18 18) u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3637⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3880,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1075,(R (R (R Z5105 u36 36) u90 90) u100 100),Z1075,Z1075⟩,⟨Z2105,(R Z5797 u102 102),Z2105,Z2105⟩,⟨(R Z2911 u88 88),(R (R (R Z7201 u18 18) u82 82) u122 122),(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨Z397,(R Z4410 u90 90),Z397,Z397⟩,⟨Z1362,(R (R Z5248 u36 36) u100 100),Z1362,Z1362⟩,⟨Z2300,(R (R Z6170 u18 18) u82 82),Z2300,Z2300⟩,⟨Z3217,Z7351,Z3217,Z3217⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4758 u36 36) u100 100),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1526 u22 22),Z5505,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2454,Z6624,Z2454,Z2454⟩,⟨Z3418,Z7744,Z3418,Z3418⟩⟩,⟨⟨(R u15 Z762 15),(R Z4930 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1927,(R (R Z5671 u36 36) u100 100),Z1927,Z1927⟩,⟨(R u124 Z2684 124),Z7001,(R u124 Z2684 124),(R u124 Z2684 124)⟩,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3697,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u15 Z767 15),(R (R Z4955 u76 76) u96 96),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1932,(R Z5679 u102 102),Z1932,Z1932⟩,⟨(R u49 Z2705 49),Z7018,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨Z194,(R Z3931 u96 96),Z194,Z194⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R Z5111 u90 90),(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2113,(R Z5803 u102 102),Z2113,Z2113⟩,⟨(R u113 Z2952 113),(R (R Z7219 u18 18) u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z404 u88 88),(R Z4470 u96 96),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1370,Z5257,Z1370,Z1370⟩,⟨Z2326,(R (R Z6184 u18 18) u82 82),Z2326,Z2326⟩,⟨(R Z3225 u122 122),Z7381,(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4774 u36 36) u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1553,(R (R (R Z5522 u36 36) u90 90) u100 100),Z1553,Z1553⟩,⟨(R Z2501 u108 108),Z6663,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3452,(R Z7753 u122 122),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3746,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z941,(R (R (R (R Z5002 u36 36) u76 76) u96 96) u100 100),Z941,Z941⟩,⟨Z2001,(R (R Z5722 u96 96) u102 102),Z2001,Z2001⟩,⟨Z2756,Z7057,Z2756,Z2756⟩⟩,⟨⟨Z247,Z4034,Z247,Z247⟩,⟨(R Z1179 u88 88),(R Z5145 u96 96),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u44 Z2139 44),Z5853,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u127 (R u124 Z3049 124) 127),(R (R Z7238 u18 18) u82 82),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨Z459,(R (R Z4562 u36 36) u100 100),Z459,Z459⟩,⟨Z1399,Z5287,Z1399,Z1399⟩,⟨Z2351,(R (R Z6207 u18 18) u82 82),Z2351,Z2351⟩,⟨(R u127 Z3251 127),Z7616,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z706,(R Z4819 u90 90),Z706,Z706⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5544 u36 36) u90 90) u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2532 113),(R (R Z6760 u18 18) u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3551,(R Z7832 u122 122),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3795,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z978,(R (R Z5024 u76 76) u102 102),Z978,Z978⟩,⟨Z2030,(R Z5751 u96 96),Z2030,Z2030⟩,⟨(R u127 Z2840 127),Z7146,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z300,Z4138,Z300,Z300⟩,⟨Z1236,Z5166,Z1236,Z1236⟩,⟨Z2169,Z6019,Z2169,Z2169⟩,⟨Z3124,(R (R Z7263 u18 18) u82 82),Z3124,Z3124⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4602 u102 102),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1470,(R Z5427 u90 90),Z1470,Z1470⟩,⟨Z2368,Z6407,Z2368,Z2368⟩,⟨(R u63 Z3272 63),Z7670,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z722,(R (R (R Z4859 u36 36) u100 100) u102 102),Z722,Z722⟩,⟨(R Z1788 u36 36),(R Z5573 u90 90),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2570 113),(R Z6900 u122 122),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3604⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3849,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1023,Z5069,Z1023,Z1023⟩,⟨Z2066,(R (R Z5771 u36 36) u100 100),Z2066,Z2066⟩,⟨Z2888,(R (R Z7180 u18 18) u82 82),Z2888,Z2888⟩⟩,⟨⟨(R u24 Z365 24),(R Z4218 u102 102),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1295,(R (R Z5212 u36 36) u100 100),Z1295,Z1295⟩,⟨(R Z2238 u108 108),Z6094,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3194,(R (R Z7290 u18 18) u82 82),Z3194,Z3194⟩⟩,⟨⟨Z586,Z4726,Z586,Z586⟩,⟨Z1500,(R (R Z5469 u36 36) u100 100),Z1500,Z1500⟩,⟨(R Z2399 u102 102),Z6579,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3327,Z7712,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4907 u76 76) u90 90),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1897,(R Z5622 u102 102),Z1897,Z1897⟩,⟨(R u113 Z2636 113),Z6978,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3704,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u79 Z793 79),(R (R (R Z4968 u76 76) u90 90) u96 96),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1936,Z5706,Z1936,Z1936⟩,⟨(R u113 Z2727 113),(R (R Z7038 u18 18) u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u1 Z206 1),(R Z3994 u90 90),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R u86 (R Z1128 u82 82) 86) u88 88),(R Z5118 u102 102),(R (R u86 (R Z1128 u82 82) 86) u88 88),(R (R u86 (R Z1128 u82 82) 86) u88 88)⟩,⟨Z2121,(R Z5810 u102 102),Z2121,Z2121⟩,⟨(R u113 Z2958 113),(R (R Z7225 u18 18) u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z415 1),(R (R (R Z4514 u36 36) u96 96) u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1381,(R Z5265 u96 96),Z1381,Z1381⟩,⟨Z2330,(R (R Z6191 u18 18) u82 82),Z2330,Z2330⟩,⟨(R Z3229 u122 122),Z7424,(R Z3229 u122 122),(R Z3229 u122 122)⟩⟩,⟨⟨Z686,Z4800,Z686,Z686⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5529 u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2505 u108 108),Z6703,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3460,(R Z7765 u122 122),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3760,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z951,(R (R Z5008 u76 76) u96 96),Z951,Z951⟩,⟨Z2006,(R Z5728 u96 96),Z2006,Z2006⟩,⟨(R u86 Z2783 86),Z7111,(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z4078 u76 76) u96 96),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u24 Z1188 24),(R (R Z5150 u36 36) u100 100),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2146,Z5859,Z2146,Z2146⟩,⟨(R u127 Z3057 127),(R (R Z7244 u18 18) u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z475,(R (R Z4572 u36 36) u100 100),Z475,Z475⟩,⟨Z1406,Z5295,Z1406,Z1406⟩,⟨Z2356,(R (R Z6218 u18 18) u82 82),Z2356,Z2356⟩,⟨(R u127 Z3255 127),Z7641,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z710,(R Z4823 u90 90),Z710,Z710⟩,⟨(R Z1735 u36 36),(R (R (R Z5548 u36 36) u90 90) u100 100),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2536 113),Z6818,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3810,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 Z988 24),(R Z5038 u76 76),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2038,(R (R (R Z5756 u36 36) u100 100) u102 102),Z2038,Z2038⟩,⟨(R u127 Z2849 127),Z7156,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4152 u36 36) u100 100),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1274,Z5177,Z1274,Z1274⟩,⟨(R Z2184 u108 108),(R (R Z6035 u18 18) u82 82),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u127 Z3151 127),(R (R Z7270 u18 18) u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4652,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1480,(R Z5434 u102 102),Z1480,Z1480⟩,⟨Z2378,Z6504,Z2378,Z2378⟩,⟨(R u127 Z3292 127),Z7683,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4863 u36 36) u100 100),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1812 u100 100),(R Z5585 u90 90),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2597 49),(R (R Z6905 u18 18) u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3616⟩⟩,⟨⟨⟨Z158,Z3868,Z158,Z158⟩,⟨(R u86 Z1051 86),(R Z5091 u96 96),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R (R Z2079 u100 100) u102 102),(R (R Z5778 u36 36) u100 100),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨Z2899,(R (R Z7186 u18 18) u82 82),Z2899,Z2899⟩⟩,⟨⟨Z375,Z4250,Z375,Z375⟩,⟨Z1304,Z5221,Z1304,Z1304⟩,⟨(R u44 Z2246 44),(R (R Z6103 u18 18) u82 82),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3199,Z7332,Z3199,Z3199⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4737 u76 76) u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1506,(R Z5476 u102 102),Z1506,Z1506⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6603,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3357,(R Z7717 u122 122),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z754 79),(R Z4917 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1918 u102 102),(R Z5656 u96 96),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2669 u60 60),Z6988,(R Z2669 u60 60),(R Z2669 u60 60)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3727,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4975 u76 76) u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1940,(R (R (R Z5711 u36 36) u96 96) u100 100),Z1940,Z1940⟩,⟨(R u113 Z2738 113),(R (R Z7043 u18 18) u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4010 u36 36) u100 100),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u24 Z1135 24),(R Z5129 u102 102),(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨Z2130,Z5823,Z2130,Z2130⟩,⟨Z2984,(R (R Z7229 u18 18) u82 82),Z2984,Z2984⟩⟩,⟨⟨(R u65 Z440 65),(R Z4534 u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1389,(R (R Z5270 u36 36) u100 100),Z1389,Z1389⟩,⟨Z2340,(R (R Z6196 u18 18) u82 82),Z2340,Z2340⟩,⟨(R u63 Z3235 63),Z7437,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z694,Z4807,Z694,Z694⟩,⟨(R u24 Z1617 24),(R (R Z5534 u90 90) u96 96),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u49 Z2524 49),Z6737,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3467,Z7801,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3764,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z965,(R (R (R Z5013 u36 36) u76 76) u100 100),Z965,Z965⟩,⟨Z2013,(R Z5735 u96 96),Z2013,Z2013⟩,⟨(R u86 Z2797 86),Z7118,(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨Z275,(R (R Z4086 u76 76) u102 102),Z275,Z275⟩,⟨(R u24 Z1192 24),(R (R Z5154 u36 36) u100 100),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R u44 Z2150 44),Z5943,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u124 Z3106 124),(R (R Z7249 u18 18) u82 82),(R u124 Z3106 124),(R u124 Z3106 124)⟩⟩,⟨⟨Z484,(R (R Z4580 u36 36) u100 100),Z484,Z484⟩,⟨(R u124 Z1429 124),Z5307,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2360,(R (R Z6223 u18 18) u82 82),Z2360,Z2360⟩,⟨(R u127 Z3259 127),Z7648,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z714,Z4835,Z714,Z714⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R Z5554 u90 90) u102 102),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨Z2541,Z6827,Z2541,Z2541⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3829,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1005,(R Z5055 u76 76),Z1005,Z1005⟩,⟨Z2045,(R (R Z5761 u36 36) u100 100),Z2045,Z2045⟩,⟨Z2860,Z7170,Z2860,Z2860⟩⟩,⟨⟨(R u79 Z340 79),Z4174,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1283 u90 90),Z5183,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R (R Z2188 u108 108) u122 122),Z6070,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨(R u127 Z3162 127),(R (R Z7275 u18 18) u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4678,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1491,(R (R (R Z5454 u36 36) u96 96) u100 100),Z1491,Z1491⟩,⟨Z2386,Z6543,Z2386,Z2386⟩,⟨(R u127 Z3298 127),Z7690,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4869 u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1817,(R Z5605 u96 96),Z1817,Z1817⟩,⟨(R u113 Z2621 113),(R (R Z6909 u18 18) u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3632⟩⟩,⟨⟨⟨Z173,Z3877,Z173,Z173⟩,⟨(R u86 Z1058 86),Z5099,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2083,(R (R Z5785 u36 36) u100 100),Z2083,Z2083⟩,⟨(R Z2908 u88 88),(R (R Z7193 u18 18) u82 82),(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨Z390,(R (R Z4378 u90 90) u96 96),Z390,Z390⟩,⟨Z1341,(R Z5232 u90 90),Z1341,Z1341⟩,⟨(R u44 (R Z2264 u36 36) 44),Z6155,(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨Z3211,Z7345,Z3211,Z3211⟩⟩,⟨⟨(R u15 Z634 15),(R Z4744 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1513,Z5493,Z1513,Z1513⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6619,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3397,Z7733,Z3397,Z3397⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4923 u76 76) u90 90),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1923,(R (R Z5665 u36 36) u100 100),Z1923,Z1923⟩,⟨(R (R Z2673 u36 36) u60 60),Z6997,(R (R Z2673 u36 36) u60 60),(R (R Z2673 u36 36) u60 60)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3735,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z917,(R (R Z4982 u76 76) u102 102),Z917,Z917⟩,⟨Z1944,(R (R (R Z5716 u36 36) u96 96) u100 100),Z1944,Z1944⟩,⟨(R u113 Z2745 113),(R (R Z7049 u18 18) u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z237 65),Z4022,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1168,(R (R (R Z5138 u36 36) u96 96) u100 100),Z1168,Z1168⟩,⟨Z2135,Z5840,Z2135,Z2135⟩,⟨Z2990,(R (R Z7234 u18 18) u82 82),Z2990,Z2990⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4554 u36 36) u100 100) u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1394,(R (R Z5274 u36 36) u100 100),Z1394,Z1394⟩,⟨Z2347,(R (R Z6202 u18 18) u82 82),Z2347,Z2347⟩,⟨(R u63 Z3247 63),Z7571,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z702,(R (R Z4815 u90 90) u96 96),Z702,Z702⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5539 u90 90) u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2528 113),(R (R Z6752 u18 18) u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3517,Z7828,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3773,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z970,(R (R (R Z5018 u36 36) u76 76) u100 100),Z970,Z970⟩,⟨Z2025,(R Z5742 u96 96),Z2025,Z2025⟩,⟨(R u63 Z2815 63),Z7131,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u86 Z285 86),(R Z4110 u76 76),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R u24 Z1202 24),(R Z5160 u102 102),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2154,(R (R Z5963 u18 18) u82 82),Z2154,Z2154⟩,⟨(R u124 (R (R Z3120 u108 108) u122 122) 124),(R (R (R Z7256 u18 18) u82 82) u122 122),(R u124 (R (R Z3120 u108 108) u122 122) 124),(R u124 (R (R Z3120 u108 108) u122 122) 124)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4593 u102 102),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1464,(R (R Z5420 u90 90) u96 96),Z1464,Z1464⟩,⟨Z2364,(R (R (R Z6230 u18 18) u82 82) u122 122),Z2364,Z2364⟩,⟨Z3264,Z7663,Z3264,Z3264⟩⟩,⟨⟨Z718,(R Z4852 u96 96),Z718,Z718⟩,⟨(R Z1763 u102 102),(R Z5567 u90 90),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2546 49),Z6891,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3843,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1018 u82 82) u88 88),(R (R Z5063 u36 36) u100 100),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R Z2052 u36 36),(R (R Z5765 u36 36) u100 100),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u24 Z2875 24),(R (R Z7176 u18 18) u82 82),(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u79 Z346 79),Z4202,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1289,Z5191,Z1289,Z1289⟩,⟨Z2230,Z6076,Z2230,Z2230⟩,⟨(R u127 Z3166 127),(R (R (R Z7282 u18 18) u82 82) u122 122),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z579,Z4694,Z579,Z579⟩,⟨Z1495,(R Z5461 u96 96),Z1495,Z1495⟩,⟨(R Z2395 u102 102),Z6559,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3320,Z7698,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z745 79),Z4889,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1892,(R (R Z5613 u36 36) u100 100),Z1892,Z1892⟩,⟨(R u113 Z2632 113),(R (R Z6915 u18 18) u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3639⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3881,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u86 Z1110 86),(R (R Z5106 u90 90) u102 102),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2107,(R Z5798 u102 102),Z2107,Z2107⟩,⟨Z2912,(R (R Z7215 u18 18) u82 82),Z2912,Z2912⟩⟩,⟨⟨(R Z400 u88 88),(R Z4418 u90 90),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1363,Z5250,Z1363,Z1363⟩,⟨Z2303,(R (R Z6172 u18 18) u82 82),Z2303,Z2303⟩,⟨Z3218,Z7373,Z3218,Z3218⟩⟩,⟨⟨(R u79 Z648 79),Z4761,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u86 Z1534 86),(R (R (R Z5511 u36 36) u90 90) u100 100),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u44 Z2465 44),Z6631,(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨Z3420,Z7746,Z3420,Z3420⟩⟩,⟨⟨(R u15 Z763 15),(R Z4931 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1928,(R Z5673 u102 102),Z1928,Z1928⟩,⟨(R u124 Z2688 124),Z7009,(R u124 Z2688 124),(R u124 Z2688 124)⟩,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3699,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u15 Z768 15),(R (R (R Z4956 u36 36) u76 76) u100 100),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1933,Z5681,Z1933,Z1933⟩,⟨(R u49 Z2706 49),Z7020,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u1 Z195 1),(R Z3974 u76 76),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R u86 (R Z1124 u82 82) 86) u88 88),(R Z5112 u90 90),(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R u86 (R Z1124 u82 82) 86) u88 88)⟩,⟨Z2115,(R Z5806 u102 102),Z2115,Z2115⟩,⟨(R u113 Z2953 113),(R (R Z7220 u18 18) u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z405 u88 88),Z4502,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1371,(R (R (R Z5258 u36 36) u96 96) u100 100),Z1371,Z1371⟩,⟨Z2327,(R (R Z6185 u18 18) u82 82),Z2327,Z2327⟩,⟨(R Z3226 u122 122),(R Z7382 u122 122),(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨(R u79 Z660 79),Z4780,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5523 u90 90) u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2502 u108 108),Z6667,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3454,Z7755,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3756,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z948,(R (R (R Z5003 u76 76) u96 96) u102 102),Z948,Z948⟩,⟨Z2002,(R (R Z5724 u96 96) u102 102),Z2002,Z2002⟩,⟨Z2767,Z7071,Z2767,Z2767⟩⟩,⟨⟨Z256,Z4038,Z256,Z256⟩,⟨(R Z1180 u88 88),(R Z5147 u96 96),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u44 Z2140 44),Z5854,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u127 (R u124 Z3050 124) 127),(R (R Z7239 u18 18) u82 82),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨Z465,(R (R Z4564 u36 36) u100 100),Z465,Z465⟩,⟨Z1400,Z5291,Z1400,Z1400⟩,⟨Z2352,(R (R Z6210 u18 18) u82 82),Z2352,Z2352⟩,⟨(R u127 Z3252 127),Z7633,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z707,(R Z4820 u90 90),Z707,Z707⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5545 u36 36) u90 90) u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2533 113),(R (R Z6761 u18 18) u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3553,(R Z7839 u122 122),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3797,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z979,(R (R Z5025 u76 76) u102 102),Z979,Z979⟩,⟨Z2032,(R (R (R Z5753 u36 36) u100 100) u102 102),Z2032,Z2032⟩,⟨(R u127 Z2841 127),Z7148,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4142,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1259,Z5173,Z1259,Z1259⟩,⟨Z2171,Z6023,Z2171,Z2171⟩,⟨(R u63 Z3127 63),(R (R (R Z7264 u18 18) u82 82) u122 122),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z512,(R Z4610 u102 102),Z512,Z512⟩,⟨Z1471,(R Z5428 u90 90),Z1471,Z1471⟩,⟨Z2369,Z6462,Z2369,Z2369⟩,⟨(R u63 Z3273 63),Z7671,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z723,(R (R Z4860 u36 36) u100 100),Z723,Z723⟩,⟨(R Z1789 u36 36),(R Z5574 u90 90),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2573 113),(R (R Z6901 u18 18) u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3613⟩⟩,⟨⟨⟨Z139,Z3854,Z139,Z139⟩,⟨(R Z1045 u22 22),Z5070,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2076,(R (R Z5773 u36 36) u100 100),Z2076,Z2076⟩,⟨Z2891,(R (R Z7181 u18 18) u82 82),Z2891,Z2891⟩⟩,⟨⟨Z366,Z4234,Z366,Z366⟩,⟨Z1298,Z5215,Z1298,Z1298⟩,⟨(R Z2240 u108 108),Z6095,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3195,(R (R (R Z7291 u18 18) u82 82) u122 122),Z3195,Z3195⟩⟩,⟨⟨Z618,(R Z4733 u76 76),Z618,Z618⟩,⟨Z1501,(R (R Z5470 u36 36) u100 100),Z1501,Z1501⟩,⟨(R Z2400 u102 102),Z6587,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3328,Z7714,Z3328,Z3328⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4910 u76 76) u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1911,(R Z5624 u102 102),Z1911,Z1911⟩,⟨Z2645,Z6980,Z2645,Z2645⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3706,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z810 u76 76) u96 96),(R (R (R (R Z4969 u36 36) u76 76) u90 90) u100 100),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1937,(R (R (R (R Z5708 u36 36) u96 96) u100 100) u102 102),Z1937,Z1937⟩,⟨(R u113 Z2731 113),(R (R Z7040 u18 18) u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3998,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1129,Z5124,Z1129,Z1129⟩,⟨Z2122,(R Z5811 u102 102),Z2122,Z2122⟩,⟨(R Z2961 u122 122),(R (R (R Z7226 u18 18) u82 82) u122 122),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4518 u96 96) u102 102),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1382,(R Z5267 u96 96),Z1382,Z1382⟩,⟨Z2331,(R (R Z6192 u18 18) u82 82),Z2331,Z2331⟩,⟨(R u63 Z3232 63),Z7426,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z688,(R Z4802 u96 96),Z688,Z688⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5531 u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2509 49),(R (R Z6714 u18 18) u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3462,(R Z7768 u122 122),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z35,Z3761,Z35,Z35⟩,⟨Z960,(R (R Z5009 u76 76) u96 96),Z960,Z960⟩,⟨Z2007,(R Z5732 u96 96),Z2007,Z2007⟩,⟨(R u86 Z2788 86),Z7112,(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R Z270 u22 22),(R (R (R Z4082 u36 36) u76 76) u100 100),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u24 Z1189 24),(R (R Z5151 u36 36) u100 100),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨(R u44 Z2147 44),Z5863,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u127 Z3061 127),(R (R Z7245 u18 18) u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z476,(R (R Z4574 u36 36) u100 100),Z476,Z476⟩,⟨Z1408,Z5297,Z1408,Z1408⟩,⟨Z2357,(R (R Z6219 u18 18) u82 82),Z2357,Z2357⟩,⟨(R u127 Z3256 127),Z7644,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z711,(R Z4827 u96 96),Z711,Z711⟩,⟨(R Z1736 u36 36),(R (R (R Z5550 u36 36) u90 90) u100 100),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2537 113),Z6819,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3813,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 Z989 24),(R Z5039 u76 76),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2039,(R (R (R Z5757 u36 36) u100 100) u102 102),Z2039,Z2039⟩,⟨(R u127 Z2850 127),Z7159,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4162,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1277,Z5178,Z1277,Z1277⟩,⟨(R (R Z2185 u108 108) u122 122),(R (R Z6036 u18 18) u82 82),(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨(R u127 Z3152 127),(R (R (R Z7271 u18 18) u82 82) u122 122),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4654,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1482,Z5440,Z1482,Z1482⟩,⟨Z2380,Z6512,Z2380,Z2380⟩,⟨(R u127 Z3293 127),(R Z7684 u122 122),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4864 u36 36) u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1813 u100 100),(R Z5589 u102 102),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2598 49),(R (R Z6906 u18 18) u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3618⟩⟩,⟨⟨⟨Z162,Z3874,Z162,Z162⟩,⟨(R u86 Z1052 86),(R (R Z5092 u36 36) u100 100),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R Z2080 u102 102),(R (R Z5779 u36 36) u100 100),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z2902,(R (R Z7189 u18 18) u82 82),Z2902,Z2902⟩⟩,⟨⟨Z380,(R (R Z4330 u36 36) u100 100),Z380,Z380⟩,⟨Z1307,(R (R Z5224 u90 90) u96 96),Z1307,Z1307⟩,⟨(R u44 Z2249 44),(R (R Z6104 u18 18) u82 82),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3200,Z7333,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4740 u76 76) u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1507,(R Z5477 u102 102),Z1507,Z1507⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6604,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3359,Z7728,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z755 79),(R Z4918 u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1919 u102 102),(R Z5659 u96 96),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2670 u36 36),Z6990,(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3729,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4976 u76 76) u90 90),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1941,(R (R (R Z5712 u36 36) u96 96) u100 100),Z1941,Z1941⟩,⟨(R u113 Z2739 113),(R (R Z7044 u18 18) u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4012 u36 36) u100 100),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1141,Z5134,Z1141,Z1141⟩,⟨Z2131,Z5827,Z2131,Z2131⟩,⟨Z2985,(R (R Z7230 u18 18) u82 82),Z2985,Z2985⟩⟩,⟨⟨(R u65 Z441 65),(R Z4538 u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1390,(R (R Z5271 u36 36) u100 100),Z1390,Z1390⟩,⟨Z2343,(R (R Z6198 u18 18) u82 82),Z2343,Z2343⟩,⟨(R u63 Z3237 63),Z7440,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z695,Z4809,Z695,Z695⟩,⟨Z1629,(R (R Z5535 u90 90) u96 96),Z1629,Z1629⟩,⟨(R u113 Z2525 113),(R (R Z6748 u18 18) u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3498,Z7806,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3765,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z966,(R (R (R Z5014 u36 36) u76 76) u100 100),Z966,Z966⟩,⟨Z2015,(R Z5737 u96 96),Z2015,Z2015⟩,⟨(R Z2800 u102 102),Z7126,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u86 Z276 86),(R (R Z4088 u76 76) u102 102),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R u24 Z1199 24),(R (R Z5156 u36 36) u100 100),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨(R u44 Z2151 44),Z5955,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u124 Z3115 124),(R (R Z7250 u18 18) u82 82),(R u124 Z3115 124),(R u124 Z3115 124)⟩⟩,⟨⟨Z492,(R (R Z4586 u36 36) u100 100),Z492,Z492⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),Z5309,(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨Z2361,(R (R Z6226 u18 18) u82 82),Z2361,Z2361⟩,⟨(R u127 Z3260 127),Z7650,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z715,(R (R Z4839 u36 36) u100 100),Z715,Z715⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z5555 u90 90) u102 102),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u49 Z2542 49),Z6832,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3830,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1006,Z5058,Z1006,Z1006⟩,⟨Z2046,(R (R Z5762 u36 36) u100 100),Z2046,Z2046⟩,⟨(R u24 Z2863 24),(R Z7172 u122 122),(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R u79 Z341 79),Z4178,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1285 u90 90),Z5184,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2189,Z6071,Z2189,Z2189⟩,⟨(R u127 Z3163 127),(R (R Z7276 u18 18) u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4680,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1492,(R Z5457 u96 96),Z1492,Z1492⟩,⟨Z2387,Z6544,Z2387,Z2387⟩,⟨Z3317,Z7693,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z742 79),(R Z4872 u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1871,(R (R (R Z5608 u36 36) u100 100) u102 102),Z1871,Z1871⟩,⟨(R u113 Z2622 113),(R (R Z6910 u18 18) u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3633⟩⟩,⟨⟨⟨Z179,Z3878,Z179,Z179⟩,⟨(R u86 Z1059 86),(R Z5103 u90 90),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2084,(R (R Z5787 u36 36) u100 100),Z2084,Z2084⟩,⟨(R Z2909 u88 88),(R (R Z7194 u18 18) u82 82),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨Z392,(R (R (R Z4382 u36 36) u90 90) u100 100),Z392,Z392⟩,⟨Z1355,(R (R Z5237 u36 36) u100 100),Z1355,Z1355⟩,⟨(R (R u44 (R Z2268 u36 36) 44) u60 60),Z6159,(R (R u44 (R Z2268 u36 36) 44) u60 60),(R (R u44 (R Z2268 u36 36) 44) u60 60)⟩,⟨Z3212,Z7346,Z3212,Z3212⟩⟩,⟨⟨(R u79 Z645 79),(R Z4748 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1516,Z5496,Z1516,Z1516⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6622,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3412,Z7741,Z3412,Z3412⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4926 u76 76) u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1925,(R (R Z5668 u36 36) u100 100),Z1925,Z1925⟩,⟨(R u124 Z2678 124),Z6999,(R u124 Z2678 124),(R u124 Z2678 124)⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3738,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z922,(R (R (R Z4992 u36 36) u76 76) u100 100),Z922,Z922⟩,⟨Z1945,(R (R Z5718 u96 96) u102 102),Z1945,Z1945⟩,⟨Z2750,(R (R Z7050 u18 18) u82 82),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z238 65),Z4024,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1174,(R (R Z5139 u96 96) u102 102),Z1174,Z1174⟩,⟨Z2136,Z5843,Z2136,Z2136⟩,⟨Z3018,(R (R Z7235 u18 18) u82 82),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R Z4556 u36 36) u100 100) u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1395,(R (R Z5276 u36 36) u100 100),Z1395,Z1395⟩,⟨Z2348,(R (R Z6203 u18 18) u82 82),Z2348,Z2348⟩,⟨(R u127 Z3248 127),Z7574,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z703,(R (R (R Z4816 u36 36) u90 90) u100 100),Z703,Z703⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5541 u90 90) u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2529 113),(R (R Z6753 u18 18) u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3524,(R Z7829 u122 122),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3774,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 Z975 24),(R (R (R Z5020 u36 36) u76 76) u100 100),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z2027,(R Z5743 u96 96),Z2027,Z2027⟩,⟨(R u63 Z2826 63),Z7133,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u86 Z287 86),(R Z4118 u76 76),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u24 (R Z1203 u22 22) 24),(R Z5161 u102 102),(R u24 (R Z1203 u22 22) 24),(R u24 (R Z1203 u22 22) 24)⟩,⟨Z2155,(R (R Z5964 u18 18) u82 82),Z2155,Z2155⟩,⟨(R u124 (R (R Z3121 u108 108) u122 122) 124),(R (R Z7257 u18 18) u82 82),(R u124 (R (R Z3121 u108 108) u122 122) 124),(R u124 (R (R Z3121 u108 108) u122 122) 124)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4594 u102 102),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1465,(R (R (R Z5421 u36 36) u90 90) u100 100),Z1465,Z1465⟩,⟨Z2365,(R (R (R Z6231 u18 18) u82 82) u122 122),Z2365,Z2365⟩,⟨(R u63 Z3266 63),Z7665,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z719,(R Z4853 u96 96),Z719,Z719⟩,⟨Z1765,(R Z5568 u90 90),Z1765,Z1765⟩,⟨(R u49 Z2547 49),Z6893,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3845,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1019 u82 82) u88 88),Z5065,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R Z2055 u36 36),(R (R Z5768 u36 36) u100 100),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u24 Z2878 24),(R (R Z7177 u18 18) u82 82),(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨Z353,Z4206,Z353,Z353⟩,⟨Z1291,(R Z5208 u90 90),Z1291,Z1291⟩,⟨Z2235,Z6079,Z2235,Z2235⟩,⟨Z3175,(R (R Z7287 u18 18) u82 82),Z3175,Z3175⟩⟩,⟨⟨(R u44 Z580 44),Z4698,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1496,(R (R (R Z5464 u36 36) u100 100) u102 102),Z1496,Z1496⟩,⟨(R Z2396 u102 102),Z6563,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3324,Z7705,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z746 79),Z4890,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1893,(R (R Z5614 u36 36) u100 100),Z1893,Z1893⟩,⟨(R u113 Z2633 113),(R (R (R Z6916 u18 18) u82 82) u122 122),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3641⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3882,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u86 Z1111 86),(R Z5107 u90 90),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2108,(R Z5799 u102 102),Z2108,Z2108⟩,⟨(R u49 Z2920 49),(R (R Z7216 u18 18) u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z401,(R Z4426 u96 96),Z401,Z401⟩,⟨Z1364,Z5251,Z1364,Z1364⟩,⟨Z2304,(R (R Z6174 u18 18) u82 82),Z2304,Z2304⟩,⟨Z3219,Z7377,Z3219,Z3219⟩⟩,⟨⟨(R u79 Z656 79),Z4769,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u86 Z1535 86),(R (R Z5512 u90 90) u102 102),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2478,Z6643,Z2478,Z2478⟩,⟨Z3432,(R Z7747 u122 122),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z764 15),(R Z4933 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1929,(R Z5675 u102 102),Z1929,Z1929⟩,⟨(R u124 Z2691 124),Z7010,(R u124 Z2691 124),(R u124 Z2691 124)⟩,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3701,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u79 Z786 79),(R Z4963 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1934,Z5699,Z1934,Z1934⟩,⟨(R u49 Z2707 49),(R Z7026 u122 122),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3978,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),(R Z5114 u90 90),(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨Z2116,(R Z5807 u102 102),Z2116,Z2116⟩,⟨(R u113 Z2955 113),(R (R Z7223 u18 18) u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z406,Z4510,Z406,Z406⟩,⟨Z1375,(R Z5261 u96 96),Z1375,Z1375⟩,⟨Z2328,(R (R Z6186 u18 18) u82 82),Z2328,Z2328⟩,⟨Z3227,Z7412,Z3227,Z3227⟩⟩,⟨⟨Z669,Z4781,Z669,Z669⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5525 u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2503 u108 108),Z6691,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3456,(R Z7758 u122 122),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3758,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z949,(R (R Z5005 u76 76) u96 96),Z949,Z949⟩,⟨Z2003,(R Z5725 u96 96),Z2003,Z2003⟩,⟨(R Z2775 u22 22),Z7107,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨Z262,Z4046,Z262,Z262⟩,⟨Z1181,(R (R (R Z5148 u36 36) u100 100) u102 102),Z1181,Z1181⟩,⟨Z2144,Z5856,Z2144,Z2144⟩,⟨(R u127 (R u124 Z3051 124) 127),(R (R Z7240 u18 18) u82 82),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨Z471,(R (R Z4568 u36 36) u100 100),Z471,Z471⟩,⟨Z1402,Z5292,Z1402,Z1402⟩,⟨Z2353,(R (R Z6211 u18 18) u82 82),Z2353,Z2353⟩,⟨(R u127 Z3253 127),Z7635,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z708,(R Z4821 u90 90),Z708,Z708⟩,⟨Z1712,(R (R (R Z5546 u36 36) u90 90) u100 100),Z1712,Z1712⟩,⟨(R u113 Z2534 113),(R (R Z6762 u18 18) u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3561⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3799,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z980,(R (R Z5026 u76 76) u102 102),Z980,Z980⟩,⟨Z2033,(R (R (R Z5754 u36 36) u100 100) u102 102),Z2033,Z2033⟩,⟨(R u127 Z2846 127),Z7150,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4146 u96 96),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1261,Z5174,Z1261,Z1261⟩,⟨Z2180,Z6031,Z2180,Z2180⟩,⟨(R u63 Z3128 63),(R (R Z7265 u18 18) u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4634,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1478,(R Z5430 u90 90),Z1478,Z1478⟩,⟨Z2375,Z6486,Z2375,Z2375⟩,⟨(R u63 Z3274 63),(R Z7672 u122 122),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4861 u36 36) u100 100),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1808,(R Z5581 u90 90),Z1808,Z1808⟩,⟨(R (R Z2593 u82 82) u122 122),(R (R Z6902 u18 18) u82 82),(R (R Z2593 u82 82) u122 122),(R (R Z2593 u82 82) u122 122)⟩,Z3614⟩⟩,⟨⟨⟨Z141,Z3861,Z141,Z141⟩,⟨(R Z1046 u22 22),Z5072,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R (R Z2077 u100 100) u102 102),(R (R Z5775 u36 36) u100 100),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨Z2896,(R (R Z7184 u18 18) u82 82),Z2896,Z2896⟩⟩,⟨⟨(R u24 Z369 24),Z4238,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1300,Z5218,Z1300,Z1300⟩,⟨Z2241,Z6096,Z2241,Z2241⟩,⟨Z3196,(R (R (R Z7292 u18 18) u82 82) u122 122),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z619 15),(R Z4734 u76 76),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1503,(R (R Z5472 u36 36) u100 100),Z1503,Z1503⟩,⟨Z2401,Z6591,Z2401,Z2401⟩,⟨Z3351,Z7715,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R Z4911 u36 36) u76 76) u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1912,(R (R (R Z5653 u36 36) u96 96) u100 100),Z1912,Z1912⟩,⟨Z2647,Z6982,Z2647,Z2647⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3725,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z4970 u76 76) u90 90) u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1938,(R (R (R Z5709 u36 36) u96 96) u100 100),Z1938,Z1938⟩,⟨(R u113 Z2732 113),(R (R Z7041 u18 18) u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u1 Z213 1),Z4002,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u24 Z1130 24),(R Z5127 u96 96),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2125,(R Z5813 u102 102),Z2125,Z2125⟩,⟨Z2972,(R (R Z7227 u18 18) u82 82),Z2972,Z2972⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4520 u96 96) u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1387,(R (R (R Z5268 u36 36) u100 100) u102 102),Z1387,Z1387⟩,⟨Z2338,(R (R Z6194 u18 18) u82 82),Z2338,Z2338⟩,⟨(R u63 Z3233 63),Z7427,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z692,(R (R Z4803 u36 36) u100 100),Z692,Z692⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R (R Z5532 u36 36) u90 90) u96 96) u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2514 49),Z6720,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3463,Z7774,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3762,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z961,(R (R Z5011 u76 76) u96 96),Z961,Z961⟩,⟨Z2009,(R Z5733 u96 96),Z2009,Z2009⟩,⟨(R u86 Z2792 86),Z7114,(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨(R Z271 u22 22),(R (R (R Z4083 u36 36) u76 76) u100 100),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R u24 Z1190 24),(R (R Z5152 u36 36) u100 100),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R u44 Z2148 44),Z5870,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u127 Z3062 127),(R (R Z7246 u18 18) u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z478,(R (R Z4576 u36 36) u100 100),Z478,Z478⟩,⟨Z1411,Z5299,Z1411,Z1411⟩,⟨Z2358,(R (R Z6220 u18 18) u82 82),Z2358,Z2358⟩,⟨(R u127 Z3257 127),Z7645,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z712,(R (R Z4828 u36 36) u100 100),Z712,Z712⟩,⟨Z1737,(R (R Z5552 u90 90) u102 102),Z1737,Z1737⟩,⟨(R u113 Z2538 113),Z6821,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3814,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z990,(R Z5044 u76 76),Z990,Z990⟩,⟨Z2040,(R (R (R Z5758 u36 36) u100 100) u102 102),Z2040,Z2040⟩,⟨(R u127 Z2852 127),Z7168,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z334 79),Z4168,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1280,Z5179,Z1280,Z1280⟩,⟨(R (R Z2186 u108 108) u122 122),Z6054,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R u127 Z3153 127),(R (R Z7272 u18 18) u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4658,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1483,(R Z5445 u102 102),Z1483,Z1483⟩,⟨Z2381,Z6539,Z2381,Z2381⟩,⟨(R u127 (R u124 Z3295 124) 127),Z7685,(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4865 u36 36) u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1814 u100 100),(R (R (R Z5598 u36 36) u96 96) u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2608 49),(R (R Z6907 u18 18) u82 82),(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3619⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3875,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u86 Z1053 86),(R Z5093 u102 102),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R Z2081 u100 100),(R (R Z5780 u36 36) u100 100),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2906,(R (R Z7190 u18 18) u82 82),Z2906,Z2906⟩⟩,⟨⟨Z383,(R (R Z4332 u36 36) u100 100),Z383,Z383⟩,⟨(R Z1309 u18 18),(R (R (R Z5225 u36 36) u90 90) u100 100),(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨(R u44 Z2255 44),Z6139,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3201,Z7336,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z630 15),(R (R (R Z4741 u36 36) u76 76) u100 100),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1510,Z5490,Z1510,Z1510⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6607,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3378,(R Z7729 u122 122),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z757 79),(R Z4920 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1920 u102 102),(R Z5660 u96 96),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2671 u36 36) u60 60),Z6993,(R (R Z2671 u36 36) u60 60),(R (R Z2671 u36 36) u60 60)⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3730,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4978 u76 76) u90 90),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1942,(R (R (R Z5713 u36 36) u96 96) u100 100),Z1942,Z1942⟩,⟨(R u113 Z2743 113),(R (R Z7045 u18 18) u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4014 u102 102),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1142,Z5135,Z1142,Z1142⟩,⟨Z2133,Z5829,Z2133,Z2133⟩,⟨(R Z2986 u60 60),(R (R Z7231 u18 18) u82 82),(R Z2986 u60 60),(R Z2986 u60 60)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4542 u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1392,(R (R Z5272 u36 36) u100 100),Z1392,Z1392⟩,⟨Z2344,(R (R Z6199 u18 18) u82 82),Z2344,Z2344⟩,⟨(R u63 Z3239 63),(R Z7443 u122 122),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z696,Z4810,Z696,Z696⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5537 u90 90) u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2526 113),(R (R Z6749 u18 18) u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3505,(R Z7807 u122 122),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3767,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z967,(R (R (R Z5015 u36 36) u76 76) u100 100),Z967,Z967⟩,⟨Z2016,(R Z5739 u96 96),Z2016,Z2016⟩,⟨Z2806,(R Z7127 u122 122),Z2806,Z2806⟩⟩,⟨⟨(R u86 Z281 86),(R Z4098 u76 76),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R u24 Z1200 24),(R Z5158 u102 102),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨(R u44 Z2152 44),Z5959,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u124 (R (R Z3118 u108 108) u122 122) 124),(R (R Z7254 u18 18) u82 82),(R u124 (R (R Z3118 u108 108) u122 122) 124),(R u124 (R (R Z3118 u108 108) u122 122) 124)⟩⟩,⟨⟨Z503,(R (R Z4588 u36 36) u100 100),Z503,Z503⟩,⟨Z1447,Z5311,Z1447,Z1447⟩,⟨Z2362,(R (R Z6227 u18 18) u82 82),Z2362,Z2362⟩,⟨(R u127 Z3261 127),(R Z7651 u122 122),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z716,(R Z4840 u102 102),Z716,Z716⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z5556 u90 90) u102 102),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u49 Z2543 49),Z6865,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3586⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3831,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1016,(R Z5059 u90 90),Z1016,Z1016⟩,⟨Z2050,(R (R Z5763 u36 36) u100 100),Z2050,Z2050⟩,⟨Z2871,(R (R Z7173 u18 18) u82 82),Z2871,Z2871⟩⟩,⟨⟨(R u79 Z343 79),Z4186,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1286 u90 90),Z5186,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u44 Z2191 44),Z6072,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3164 127),(R (R (R Z7277 u18 18) u82 82) u122 122),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4682,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1493,(R Z5458 u96 96),Z1493,Z1493⟩,⟨Z2390,Z6547,Z2390,Z2390⟩,⟨Z3318,Z7695,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z743 79),(R Z4875 u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1873,(R (R Z5610 u36 36) u100 100),Z1873,Z1873⟩,⟨(R u113 Z2623 113),(R (R Z6913 u18 18) u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3635⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3879,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1063,(R (R Z5104 u90 90) u96 96),Z1063,Z1063⟩,⟨Z2104,(R Z5792 u102 102),Z2104,Z2104⟩,⟨(R Z2910 u88 88),(R (R Z7195 u18 18) u82 82),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨Z394,(R Z4402 u90 90),Z394,Z394⟩,⟨Z1356,(R Z5247 u96 96),Z1356,Z1356⟩,⟨Z2295,Z6163,Z2295,Z2295⟩,⟨Z3213,Z7349,Z3213,Z3213⟩⟩,⟨⟨(R u79 Z646 79),(R Z4754 u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1519,Z5503,Z1519,Z1519⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6623,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3413,Z7742,Z3413,Z3413⟩⟩,⟨⟨(R u15 Z761 15),(R (R (R Z4927 u36 36) u76 76) u100 100),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1926,(R (R Z5669 u36 36) u100 100),Z1926,Z1926⟩,⟨(R u124 Z2682 124),(R Z7000 u122 122),(R u124 Z2682 124),(R u124 Z2682 124)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3739,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z935,(R (R Z4993 u76 76) u102 102),Z935,Z935⟩,⟨Z1977,(R (R Z5720 u96 96) u102 102),Z1977,Z1977⟩,⟨Z2753,(R (R Z7051 u18 18) u82 82),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z239 65),Z4026,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1176 u88 88),(R Z5141 u96 96),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u44 Z2137 44),Z5847,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u63 Z3037 63),(R (R Z7236 u18 18) u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4560 u36 36) u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1396,(R Z5278 u102 102),Z1396,Z1396⟩,⟨Z2349,(R (R Z6204 u18 18) u82 82),Z2349,Z2349⟩,⟨(R u127 Z3249 127),Z7581,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z704,(R (R Z4817 u90 90) u102 102),Z704,Z704⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R (R Z5542 u36 36) u90 90) u100 100) u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2530 113),(R (R Z6756 u18 18) u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3525,Z7830,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3793,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 Z976 24),(R (R Z5022 u76 76) u102 102),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2028,(R Z5747 u96 96),Z2028,Z2028⟩,⟨(R u127 Z2834 127),Z7135,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u86 Z290 86),Z4122,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u24 (R Z1205 u22 22) 24),(R Z5162 u102 102),(R u24 (R Z1205 u22 22) 24),(R u24 (R Z1205 u22 22) 24)⟩,⟨Z2156,Z6007,Z2156,Z2156⟩,⟨(R u124 (R Z3122 u108 108) 124),(R (R Z7258 u18 18) u82 82),(R u124 (R Z3122 u108 108) 124),(R u124 (R Z3122 u108 108) 124)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4596 u102 102),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1468,(R (R Z5422 u90 90) u102 102),Z1468,Z1468⟩,⟨Z2366,(R (R (R Z6232 u18 18) u82 82) u122 122),Z2366,Z2366⟩,⟨(R u63 Z3267 63),Z7667,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z720,(R Z4855 u96 96),Z720,Z720⟩,⟨(R Z1786 u36 36),(R Z5569 u90 90),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2549 49),Z6897,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3847,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1021 u88 88),Z5066,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2064,(R (R Z5769 u36 36) u100 100),Z2064,Z2064⟩,⟨Z2880,(R (R Z7178 u18 18) u82 82),Z2880,Z2880⟩⟩,⟨⟨(R u24 Z356 24),(R Z4210 u96 96),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1292,Z5210,Z1292,Z1292⟩,⟨(R Z2236 u108 108),Z6087,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3177,(R (R Z7288 u18 18) u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u44 Z581 44),Z4710,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1497,(R (R Z5466 u36 36) u100 100),Z1497,Z1497⟩,⟨Z2397,Z6564,Z2397,Z2397⟩,⟨Z3325,Z7708,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z747 79),Z4891,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1894,(R Z5619 u102 102),Z1894,Z1894⟩,⟨(R u113 Z2634 113),Z6972,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3642⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z3885,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u86 Z1112 86),(R Z5108 u90 90),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2110,(R Z5801 u102 102),Z2110,Z2110⟩,⟨(R u49 Z2921 49),(R (R Z7217 u18 18) u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z4430 u36 36) u100 100),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1366,Z5254,Z1366,Z1366⟩,⟨Z2318,(R (R Z6175 u18 18) u82 82),Z2318,Z2318⟩,⟨Z3223,Z7379,Z3223,Z3223⟩⟩,⟨⟨(R u79 Z657 79),(R Z4770 u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u86 Z1546 86),(R Z5520 u90 90),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2494,Z6648,Z2494,Z2494⟩,⟨Z3434,Z7750,Z3434,Z3434⟩⟩,⟨⟨(R u15 Z765 15),(R Z4934 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1930,(R Z5676 u102 102),Z1930,Z1930⟩,⟨(R Z2696 u100 100),Z7012,(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3691⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29167 ok29167)
