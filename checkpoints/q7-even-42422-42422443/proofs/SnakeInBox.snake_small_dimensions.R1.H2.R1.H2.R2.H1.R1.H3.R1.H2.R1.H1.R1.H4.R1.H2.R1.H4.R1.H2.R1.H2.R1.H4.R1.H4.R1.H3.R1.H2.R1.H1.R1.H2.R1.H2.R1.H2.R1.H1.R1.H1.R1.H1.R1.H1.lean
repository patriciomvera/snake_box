import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s33466 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506497) (lf 990902974870536240) (lf 57349)) (node (lf 4362346513) (lf 8043744270026546003992) (lf 4362346513) (lf 4362346513)) (node (lf 120410416439435) (lf 9150566962934502342742) (lf 120410416439435) (lf 120410416439435)) (node (lf 8255266859) (lf 1044909887320457224) (lf 8255266859) (lf 8255266859))) (node (node (lf 84122371432581) (lf 3342697) (lf 655420) (lf 84122371432581)) (node (lf 10994520702000933650442) (lf 15033171996) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 118211795902611) (lf 945837291984273428) (lf 118211795902611) (lf 118211795902611)) (node (lf 136905641205973) (lf 111060070252556) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 82209907356971112272592904) (lf 1008919579315667022) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 31339772796951) (lf 105558217064502) (lf 31339772796951) (lf 31339772796951)) (node (lf 9224371956933029675162) (lf 12819251250) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672121417788) (lf 11408850980) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 88520954912905) (lf 8043708236831480463376) (lf 88520954912905) (lf 88520954912905)) (node (lf 70922862534705) (lf 8265105220901695832128) (lf 70922862534705) (lf 70922862534705)) (node (lf 1925349) (lf 14967079004) (lf 1925349) (lf 1925349)) (node (lf 3293449) (lf 1062940778772791334) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597579) (lf 3244363) (lf 1062977062656868400) (lf 1597579)) (node (lf 10773348921001831055364) (lf 1008898681950502940) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 59928551710733) (lf 105015306608690) (lf 59928551710733) (lf 59928551710733)) (node (lf 1639378441399517260) (lf 115457848393736) (lf 1639378441399517260) (lf 1639378441399517260))) (node (node (lf 5033517067) (lf 3539321) (lf 990899676335702084) (lf 5033517067)) (node (lf 15839084684) (lf 837761894768394280) (lf 15839084684) (lf 15839084684)) (node (lf 51132995624981) (lf 111063492804644) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712130775) (lf 9932406804) (lf 16712130775) (lf 16712130775))) (node (node (lf 3422773267) (lf 684626313297985552) (lf 3422773267) (lf 3422773267)) (node (lf 66524279136281) (lf 1117009263874179126) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725987057741) (lf 891820491177246788) (lf 68725987057741) (lf 68725987057741)) (node (lf 1056863) (lf 101160438923300) (lf 1056863) (lf 1056863))) (node (node (lf 14698111123) (lf 138548129792016) (lf 14698111123) (lf 14698111123)) (node (lf 1630403) (lf 13825065036) (lf 1630403) (lf 1630403)) (node (lf 7315693637) (lf 6789032397843495747592) (lf 7315693637) (lf 7315693637)) (node (lf 3522841) (lf 115459861659686) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13221568645) (lf 3293523) (lf 882806687403638840) (lf 13221568645)) (node (lf 126455515504774) (lf 12482723868) (lf 126455515504774) (lf 126455515504774)) (node (lf 44535523139655) (lf 9127583752) (lf 44535523139655) (lf 44535523139655)) (node (lf 7852679251) (lf 9395535884) (lf 7852679251) (lf 7852679251))) (node (node (lf 9887797105876965343236) (lf 107212584697880) (lf 13556645962) (lf 9887797105876965343236)) (node (lf 8781505959233624260750) (lf 1116985074618302504) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121510330671253) (lf 134153237332004) (lf 121510330671253) (lf 121510330671253)) (node (lf 136905775456441) (lf 990873288056471572) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10182981044251920580612) (lf 1134986279256293392) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1116998273120665752) (lf 12482871354) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 138553297944788) (lf 1098986074036666436) (lf 138553297944788) (lf 138553297944788)) (node (lf 2023647) (lf 1062957271447273508) (lf 2023647) (lf 2023647))) (node (node (lf 85837127663781805736230924) (lf 9297915701458217795608) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12027736546106338197510) (lf 15033172044) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 6912794663) (lf 9127100424) (lf 6912794663) (lf 6912794663)) (node (lf 3162407) (lf 120957688315946) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13355901063) (lf 3408225) (lf 127555697705016) (lf 13355901063)) (node (lf 57728185999397) (lf 138546787221532) (lf 57728185999397) (lf 57728185999397)) (node (lf 53331750412305) (lf 909804096918732812) (lf 53331750412305) (lf 53331750412305)) (node (lf 68727597867109) (lf 7453313345080875483148) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 11745222795) (lf 1116999922454822970) (lf 16375513168) (lf 11745222795)) (node (lf 11289920815357025861650) (lf 11677384750) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1108007568553951382) (lf 122609103093808) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980599019) (lf 115458653700116) (lf 16980599019) (lf 16980599019))) (node (node (lf 14429659287) (lf 102264245534736) (lf 14429659287) (lf 14429659287)) (node (lf 68723839311931) (lf 954868679756578880) (lf 68723839311931) (lf 68723839311931)) (node (lf 12987084341976450596896) (lf 14966931530) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 17249018049) (lf 16375513124) (lf 17249018049) (lf 17249018049))) (node (node (lf 1269911) (lf 105563317338136) (lf 1269911) (lf 1269911)) (node (lf 127556637982856) (lf 123159127523406) (lf 127556637982856) (lf 127556637982856)) (node (lf 13282196222757368004648) (lf 909801896485978120) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3359031) (lf 120952453562416) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 90119) (lf 3195205) (lf 655408) (lf 90119)) (node (lf 12953329817) (lf 9298122867041077215256) (lf 12953329817) (lf 12953329817)) (node (lf 1053955576127045770) (lf 9298167937122211463254) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 15906726091) (lf 7748515291257270468616) (lf 15906726091) (lf 15906726091))) (node (node (lf 11342520453) (lf 3342701) (lf 990907372917112892) (lf 11342520453)) (node (lf 12550791339) (lf 16912449564) (lf 12550791339) (lf 12550791339)) (node (lf 133605361377491) (lf 1044940126843371540) (lf 133605361377491) (lf 133605361377491)) (node (lf 16980549861) (lf 990868890010124300) (lf 16980549861) (lf 16980549861))) (node (node (lf 82209907429036952849055752) (lf 14227767363) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 30239992635415) (lf 1008911876090232886) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332555817045) (lf 105015709139000) (lf 53332555817045) (lf 53332555817045)) (node (lf 139105067180253) (lf 107756703318052) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 720660063086346376) (lf 8265096187314162008080) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 96718788228421268288176160) (lf 119859653066816) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1990887) (lf 15839256684) (lf 1990887) (lf 1990887)) (node (lf 3293453) (lf 7748515307749944885286) (lf 3293453) (lf 3293453)))) (node (node (node (lf 872488965) (lf 3359055) (lf 945853783786258482) (lf 872488965)) (node (lf 30239724216359) (lf 837765192095219740) (lf 30239724216359) (lf 30239724216359)) (node (lf 59929625501773) (lf 860264503768612872) (lf 59929625501773) (lf 59929625501773)) (node (lf 16980484325) (lf 129751499767816) (lf 16980484325) (lf 16980484325))) (node (node (lf 13624254603) (lf 3391869) (lf 115461874925636) (lf 13624254603)) (node (lf 26941189349415) (lf 864783492532666408) (lf 26941189349415) (lf 26941189349415)) (node (lf 64327672045637) (lf 115455096930340) (lf 64327672045637) (lf 64327672045637)) (node (lf 2039929) (lf 765693305882492948) (lf 2039929) (lf 2039929))) (node (node (lf 12013707411) (lf 9150269686876188377104) (lf 12013707411) (lf 12013707411)) (node (lf 66524279021593) (lf 15033172022) (lf 66524279021593) (lf 66524279021593)) (node (lf 51132995575837) (lf 909834883244310596) (lf 51132995575837) (lf 51132995575837)) (node (lf 974943) (lf 107756703416356) (lf 974943) (lf 974943))) (node (node (lf 981886983751221386) (lf 864774695634042904) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 11953940565911115702338) (lf 981901273039798348) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 6778560549) (lf 666607514057605128) (lf 6778560549) (lf 6778560549)) (node (lf 3473693) (lf 129753513033766) (lf 3473693) (lf 3473693)))) (node (node (node (lf 882786900221427845) (lf 3424599) (lf 108863999754296) (lf 882786900221427845)) (node (lf 22542605918217) (lf 981890277923356700) (lf 22542605918217) (lf 22542605918217)) (node (lf 100949364644899552838074382) (lf 1062954524547579912) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16577896691) (lf 747674509326467084) (lf 16577896691) (lf 16577896691))) (node (node (lf 9731940491) (lf 1597468) (lf 1098989367538090058) (lf 9731940491)) (node (lf 35737416572945) (lf 116559507521576) (lf 35737416572945) (lf 35737416572945)) (node (lf 990909030104334484) (lf 14966636582) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 141303956185273) (lf 107762072190996) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14295408787) (lf 7084333429808762830864) (lf 14295408787) (lf 14295408787)) (node (lf 67624059232307) (lf 116560715481146) (lf 67624059232307) (lf 67624059232307)) (node (lf 778331) (lf 945864786217418822) (lf 778331) (lf 778331)) (node (lf 9445859000902036996286) (lf 13556596772) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 778273) (lf 927825091356966936) (lf 778273) (lf 778273)) (node (lf 13893165191) (lf 16912449612) (lf 13893165191) (lf 13893165191)) (node (lf 15638257831) (lf 747672308961034248) (lf 15638257831) (lf 15638257831)) (node (lf 3260715) (lf 101159096746032) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13745036271623) (lf 3514795) (lf 9003002001051137835064) (lf 13745036271623)) (node (lf 57727649128457) (lf 981901273039798300) (lf 57727649128457) (lf 57727649128457)) (node (lf 1513254010252525584) (lf 1044940126306500620) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 13724918087124272316500) (lf 882782497342455820) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 13892968591) (lf 12885426211) (lf 134154512400466) (lf 13892968591)) (node (lf 133603213598867) (lf 9298023799943902789678) (lf 133603213598867) (lf 133603213598867)) (node (lf 51133398278219) (lf 1564720) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846315707) (lf 134150351650836) (lf 16846315707) (lf 16846315707))) (node (node (lf 1253401) (lf 7822284257551779889168) (lf 1253401) (lf 1253401)) (node (lf 1423205656064114716) (lf 12885524544) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 1153045214564941984) (lf 1062960569982378058) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3187075) (lf 91263492030502) (lf 3187075) (lf 3187075))) (node (node (lf 1564823) (lf 963853888912982040) (lf 1564823) (lf 1564823)) (node (lf 1663051) (lf 8265105231896812109908) (lf 1663051) (lf 1663051)) (node (lf 15638257833) (lf 1044909887320358920) (lf 15638257833) (lf 15638257833)) (node (lf 3326265) (lf 909834881834975280) (lf 3326265) (lf 3326265))))) (node (node (node (node (lf 1106053) (lf 3342661) (lf 134148203872304) (lf 1106053)) (node (lf 15101075617) (lf 136349643374616) (lf 15101075617) (lf 15101075617)) (node (lf 51132727140427) (lf 123159932829786) (lf 51132727140427) (lf 51132727140427)) (node (lf 16846250187) (lf 9002893888271801679880) (lf 16846250187) (lf 16846250187))) (node (node (lf 11342651529) (lf 3277173) (lf 16375513148) (lf 11342651529)) (node (lf 15772115115) (lf 92364077449256) (lf 15772115115) (lf 15772115115)) (node (lf 8929206034056162730178) (lf 12818186276) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 2023543) (lf 120955675049996) (lf 2023543) (lf 2023543))) (node (node (lf 720655664502898824) (lf 14631329882) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 93696104730989123407855638) (lf 123151745384502) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51133398294605) (lf 1062954527768805432) (lf 51133398294605) (lf 51133398294605)) (node (lf 139104664527069) (lf 393252) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 828750302635262088) (lf 8265105194513416765456) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1153027620231119008) (lf 9298167925027583557696) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1990851) (lf 16375513183) (lf 1990851) (lf 1990851)) (node (lf 3178773) (lf 9002893904764476096550) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1409392645) (lf 3211601) (lf 101160438956088) (lf 1409392645)) (node (lf 88859811120682653817520134) (lf 5100716060) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 51132458639373) (lf 105012487651336) (lf 51132458639373) (lf 51132458639373)) (node (lf 7449731119) (lf 666609713080860684) (lf 7449731119) (lf 7449731119))) (node (node (lf 13624369291) (lf 3383707) (lf 127556503011396) (lf 13624369291)) (node (lf 91277957943850287122169870) (lf 9150449844055423057960) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12544308434414017740820) (lf 778276) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 70926621024313) (lf 81369229557780) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 12013756563) (lf 837748699420655632) (lf 12013756563) (lf 12013756563)) (node (lf 16711688377) (lf 864793388137316410) (lf 16711688377) (lf 16711688377)) (node (lf 123709890978005) (lf 13154902084) (lf 123709890978005) (lf 123709890978005)) (node (lf 2105583) (lf 120952453562404) (lf 2105583) (lf 2105583))) (node (node (lf 51129237020685) (lf 10200776728) (lf 51129237020685) (lf 51129237020685)) (node (lf 15369674949) (lf 981902372551442508) (lf 15369674949) (lf 15369674949)) (node (lf 16443613413) (lf 81372987424776) (lf 16443613413) (lf 16443613413)) (node (lf 3440927) (lf 1098971775351783466) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4765048839) (lf 3391835) (lf 8707773031077955321912) (lf 4765048839)) (node (lf 57727649128487) (lf 1135012667535654940) (lf 57727649128487) (lf 57727649128487)) (node (lf 131405532684431) (lf 105012755988492) (lf 131405532684431) (lf 131405532684431)) (node (lf 16577880275) (lf 76969840869388) (lf 16577880275) (lf 16577880275))) (node (node (lf 1140973575) (lf 11274616867) (lf 134153975529546) (lf 1140973575)) (node (lf 1369129474381381648) (lf 8265123222106065813544) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 1098999269653250196) (lf 12819185706) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1121531563521933496) (lf 9002893894868871446548) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 14295408773) (lf 9297942718657935556624) (lf 14295408773) (lf 14295408773)) (node (lf 94905178124558541550600218) (lf 119859250413626) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827035) (lf 990900782491205702) (lf 1827035) (lf 1827035)) (node (lf 8658067521) (lf 120952453726244) (lf 8658067521) (lf 8658067521))) (node (node (lf 188431) (lf 1134990677303017496) (lf 188431) (lf 188431)) (node (lf 127008023109831) (lf 116562057658446) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577781927) (lf 91268592222216) (lf 16577781927) (lf 16577781927)) (node (lf 3211569) (lf 12348489776) (lf 3211569) (lf 3211569)))) (node (node (node (lf 79790579942186610048679940) (lf 3260771) (lf 13153894460) (lf 79790579942186610048679940)) (node (lf 128104447402121) (lf 1135023662652096540) (lf 128104447402121) (lf 128104447402121)) (node (lf 50033618231379) (lf 860280997248581652) (lf 50033618231379) (lf 50033618231379)) (node (lf 136905641320661) (lf 1062926485121630220) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 26939175854089) (lf 113262784528460) (lf 134155183489116) (lf 26939175854089)) (node (lf 16443138197) (lf 117659421818926) (lf 16443138197) (lf 16443138197)) (node (lf 121510733439179) (lf 127556167467056) (lf 121510733439179) (lf 121510733439179)) (node (lf 2072701) (lf 882796790993436708) (lf 2072701) (lf 2072701))) (node (node (lf 84626873552489231146975240) (lf 9298023783451228373008) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 516155) (lf 8043708263219759530048) (lf 516155) (lf 516155)) (node (lf 876645) (lf 14094426194) (lf 876645) (lf 876645)) (node (lf 3260675) (lf 990883183661023270) (lf 3260675) (lf 3260675))) (node (node (lf 1318945) (lf 1116976278525280280) (lf 1318945) (lf 1318945)) (node (lf 58829979623499) (lf 9150566961834990714964) (lf 58829979623499) (lf 58829979623499)) (node (lf 16712016041) (lf 828737103596027912) (lf 16712016041) (lf 16712016041)) (node (lf 3522875) (lf 990899676335603760) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1138823) (lf 3260743) (lf 15838576688) (lf 1138823)) (node (lf 352291) (lf 864783491727163420) (lf 352291) (lf 352291)) (node (lf 59928551710789) (lf 138553498501216) (lf 59928551710789) (lf 59928551710789)) (node (lf 1941613) (lf 990866690986868744) (lf 1941613) (lf 1941613))) (node (node (lf 1812045835) (lf 3375481) (lf 8560199085085080240196) (lf 1812045835)) (node (lf 15906201741) (lf 11274731560) (lf 15906201741) (lf 15906201741)) (node (lf 8929206034056095482002) (lf 12818284580) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7986798647) (lf 8707854071681992327180) (lf 7986798647) (lf 7986798647))) (node (node (lf 87970662154376) (lf 16913031292) (lf 87970662154376) (lf 87970662154376)) (node (lf 35737953558553) (lf 963883575726948406) (lf 35737953558553) (lf 35737953558553)) (node (lf 68725718605853) (lf 12818448444) (lf 68725718605853) (lf 68725718605853)) (node (lf 1153060609606910172) (lf 134148203610148) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 3959660571) (lf 119856431841296) (lf 3959660571) (lf 3959660571)) (node (lf 581699) (lf 954876376337989708) (lf 581699) (lf 581699)) (node (lf 7852597349) (lf 1062977062656868447) (lf 7852597349) (lf 7852597349)) (node (lf 3375385) (lf 990883183661285414) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4630683653) (lf 3162451) (lf 1044936275599523896) (lf 4630683653)) (node (lf 95668787273862) (lf 864793387331960860) (lf 95668787273862) (lf 95668787273862)) (node (lf 100344237589254090412032012) (lf 891817738707189768) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040911023) (lf 76969035464716) (lf 16040911023) (lf 16040911023))) (node (node (lf 15944059559947) (lf 878294295977984016) (lf 9003002007648207601732) (lf 15944059559947)) (node (lf 855780147877691534) (lf 963862685006004264) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 134704470319301) (lf 122610311200804) (lf 134704470319301) (lf 134704470319301)) (node (lf 13872528070710259417144) (lf 801722102901522452) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1220629) (lf 963849490866077712) (lf 1220629) (lf 1220629)) (node (lf 106115288604825) (lf 9150449853951027707962) (lf 106115288604825) (lf 106115288604825)) (node (lf 1135030266232520916) (lf 1044942872669356095) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 2056431) (lf 909834881834975268) (lf 2056431) (lf 2056431))) (node (node (lf 85837127537679366701088780) (lf 7084306412609045069848) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 47834057990151) (lf 1008926169741606988) (lf 47834057990151) (lf 47834057990151)) (node (lf 1892455) (lf 828737101985251336) (lf 1892455) (lf 1892455)) (node (lf 3227941) (lf 107763548586026) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13355786375) (lf 3539291) (lf 1044936275599687736) (lf 13355786375)) (node (lf 31339370061861) (lf 119852807847964) (lf 31339370061861) (lf 31339370061861)) (node (lf 1071978770998018190) (lf 882810539720867852) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16309182643) (lf 990868890009862156) (lf 16309182643) (lf 16309182643))) (node (node (lf 9731956875) (lf 107215269134390) (lf 1062964968028782672) (lf 9731956875)) (node (lf 63225878437907) (lf 9298167911833444024360) (lf 63225878437907) (lf 63225878437907)) (node (lf 135804116164807) (lf 105015708942384) (lf 135804116164807) (lf 135804116164807)) (node (lf 8389615707) (lf 9932767252) (lf 8389615707) (lf 8389615707))) (node (node (lf 5838675991) (lf 1116971880478588944) (lf 5838675991) (lf 5838675991)) (node (lf 1126004372998078618) (lf 136351925076026) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 12987084341976450695248) (lf 945866978798223434) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 17249050873) (lf 14093533220) (lf 17249050873) (lf 17249050873))) (node (node (lf 1319063) (lf 864774696439644184) (lf 1319063) (lf 1319063)) (node (lf 15637995657) (lf 9298122896727891165262) (lf 15637995657) (lf 15637995657)) (node (lf 66527500754985) (lf 93467615510536) (lf 66527500754985) (lf 66527500754985)) (node (lf 3162419) (lf 107756703416368) (lf 3162419) (lf 3162419)))) (node (node (node (lf 92918464454791) (lf 3211625) (lf 13288128572) (lf 92918464454791)) (node (lf 127554691580040) (lf 1117010363385823260) (lf 127554691580040) (lf 127554691580040)) (node (lf 102158438020455122562727954) (lf 882786897200971796) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16443662549) (lf 8117450174931155845132) (lf 16443662549) (lf 16443662549))) (node (node (lf 44533509398541) (lf 1597516) (lf 44533509398541) (lf 44533509398541)) (node (lf 134152768077972) (lf 136351119769646) (lf 134152768077972) (lf 134152768077972)) (node (lf 138003407855819) (lf 860288695843356722) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727329235005) (lf 1044926379994693668) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10330428900450345598984) (lf 981863889644388368) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1564859) (lf 116561118134336) (lf 1564859) (lf 1564859)) (node (lf 942187) (lf 1062964973599031378) (lf 942187) (lf 942187)) (node (lf 3326211) (lf 882796790993616934) (lf 3326211) (lf 3326211))) (node (node (lf 6509830173) (lf 113259898847256) (lf 6509830173) (lf 6509830173)) (node (lf 99740291179273090748661770) (lf 136353669906516) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315742795) (lf 882780298319200264) (lf 7315742795) (lf 7315742795)) (node (lf 3375425) (lf 108857020432432) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 90117) (lf 3522881) (lf 1062960569982206000) (lf 90117)) (node (lf 6509830161) (lf 8265105198911463276568) (lf 6509830161) (lf 6509830161)) (node (lf 129206509461643) (lf 9298140915524447191126) (lf 129206509461643) (lf 129206509461643)) (node (lf 7181262891) (lf 1062924286098374664) (lf 7181262891) (lf 7181262891))) (node (node (lf 92918464454789) (lf 3178861) (lf 120952453726268) (lf 92918464454789)) (node (lf 10994736881380318601250) (lf 1117015860944044060) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 133605361361107) (lf 12819005460) (lf 133605361361107) (lf 133605361361107)) (node (lf 16712114405) (lf 8117477196528920117260) (lf 16712114405) (lf 16712114405))) (node (node (lf 82209907429028706310520840) (lf 13826023502) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 65424767508531) (lf 927847081589604406) (lf 65424767508531) (lf 65424767508531)) (node (lf 9224371956933029609626) (lf 1044940128856637490) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114852675792886373586534460) (lf 97859890708516) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 101715094446217) (lf 113259361976336) (lf 101715094446217) (lf 101715094446217)) (node (lf 96716463925156082222497824) (lf 117660629778496) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1990885) (lf 15570821224) (lf 1990885) (lf 1990885)) (node (lf 3326217) (lf 1098969576328626214) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597587) (lf 3391821) (lf 101167015591986) (lf 1597587)) (node (lf 10773348921001831055364) (lf 11274616860) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 51132727140421) (lf 12818571324) (lf 51132727140421) (lf 51132727140421)) (node (lf 13429788191944845590604) (lf 9002956938666584981512) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 9597722763) (lf 3187075) (lf 1044942872669454404) (lf 9597722763)) (node (lf 15839084684) (lf 8264979106917989695528) (lf 15839084684) (lf 15839084684)) (node (lf 64327135158341) (lf 111057050353700) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880279) (lf 7231871355800711905300) (lf 16577880279) (lf 16577880279))) (node (node (lf 5570453523) (lf 7895891089861657165840) (lf 5570453523) (lf 5570453523)) (node (lf 35737953443865) (lf 1008923970718318646) (lf 35737953443865) (lf 35737953443865)) (node (lf 53332555702301) (lf 891820484734795844) (lf 53332555702301) (lf 53332555702301)) (node (lf 1007735) (lf 12348489764) (lf 1007735) (lf 1007735))) (node (node (lf 12550627467) (lf 9298275985030361579536) (lf 12550627467) (lf 12550627467)) (node (lf 1663171) (lf 1117005965339246668) (lf 1663171) (lf 1663171)) (node (lf 7315693605) (lf 630578718649188360) (lf 7315693605) (lf 7315693605)) (node (lf 3375389) (lf 9002956955159259398182) (lf 3375389) (lf 3375389)))) (node (node (node (lf 10000375941) (lf 3342675) (lf 107764488110136) (lf 10000375941)) (node (lf 1384489) (lf 1116994970222805020) (lf 1384489) (lf 1384489)) (node (lf 44535523139599) (lf 14966390792) (lf 44535523139599) (lf 44535523139599)) (node (lf 7852679219) (lf 990868890009763852) (lf 7852679219) (lf 7852679219))) (node (node (lf 9887797112474236461066) (lf 878307490654584856) (lf 990902974870585418) (lf 9887797112474236461066)) (node (lf 35737416622121) (lf 1134999473396219944) (lf 35737416622121) (lf 35737416622121)) (node (lf 134705007206549) (lf 1004410480183771174) (lf 134705007206549) (lf 134705007206549)) (node (lf 141303956283625) (lf 7453367392674450538516) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10182981046450943836164) (lf 7084306408210998558736) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1531963) (lf 1116994970222952506) (lf 1531963) (lf 1531963)) (node (lf 138553499295956) (lf 1099000917779185732) (lf 138553499295956) (lf 138553499295956)) (node (lf 2023615) (lf 1098986069003108388) (lf 2023615) (lf 2023615))) (node (node (lf 270363) (lf 95667712540696) (lf 270363) (lf 270363)) (node (lf 12027736550504384708614) (lf 1117015860944044108) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040927463) (lf 990866690986508296) (lf 16040927463) (lf 16040927463)) (node (lf 3309863) (lf 134151828045866) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13356032135) (lf 3440993) (lf 129754720993336) (lf 13356032135)) (node (lf 57727112224777) (lf 963883575726948380) (lf 57727112224777) (lf 57727112224777)) (node (lf 53331750395921) (lf 12818939916) (lf 53331750395921) (lf 53331750395921)) (node (lf 68727597867093) (lf 828739302619283468) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 13892706443) (lf 1135009369000796218) (lf 1062970465587003472) (lf 13892706443)) (node (lf 12550824083) (lf 102266258800686) (lf 12550824083) (lf 12550824083)) (node (lf 1108007568553853078) (lf 12818448432) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980599003) (lf 8117513229723985657876) (lf 16980599003) (lf 16980599003))) (node (node (lf 14429642899) (lf 9150422809263519252496) (lf 14429642899) (lf 14429642899)) (node (lf 68723570860061) (lf 963875879145537600) (lf 68723570860061) (lf 68723570860061)) (node (lf 141302345474209) (lf 990902975072010314) (lf 141302345474209) (lf 141302345474209)) (node (lf 17248821441) (lf 1062977062656868388) (lf 17248821441) (lf 17248821441))) (node (node (lf 1269903) (lf 9150449835259330035736) (lf 1269903) (lf 1269903)) (node (lf 127556637982856) (lf 9150593980134220103758) (lf 127556637982856) (lf 127556637982856)) (node (lf 1621361843598295080) (lf 74772159791112) (lf 1621361843598295080) (lf 1621361843598295080)) (node (lf 3424567) (lf 127550328635440) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 155655) (lf 3227973) (lf 120952453726256) (lf 155655)) (node (lf 15100813465) (lf 8265123213309972791320) (lf 15100813465) (lf 15100813465)) (node (lf 1053962173196812426) (lf 136353804124246) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 15906726059) (lf 107761266884616) (lf 15906726059) (lf 15906726059))) (node (node (lf 92919001391241) (lf 3285391) (lf 14764703804) (lf 92919001391241)) (node (lf 11745452171) (lf 1135043453861691420) (lf 11745452171) (lf 11745452171)) (node (lf 120410953375891) (lf 1062954525352886292) (lf 120410953375891) (lf 120410953375891)) (node (lf 16980549845) (lf 1062926485121794060) (lf 16980549845) (lf 16980549845))) (node (node (lf 79724190736521) (lf 1117009268907638868) (lf 79724190736521) (lf 79724190736521)) (node (lf 65424633258023) (lf 12885426230) (lf 65424633258023) (lf 65424633258023)) (node (lf 53332555817037) (lf 12348547128) (lf 53332555817037) (lf 53332555817037)) (node (lf 141304224719085) (lf 108856349163556) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 828750302635278484) (lf 116557896908816) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 96718788228421268019740704) (lf 9298140903429819285568) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1892547) (lf 15838576735) (lf 1892547) (lf 1892547)) (node (lf 3326221) (lf 107763280150566) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1409359877) (lf 3457359) (lf 11946033202) (lf 1409359877)) (node (lf 56628540153895) (lf 11677319196) (lf 56628540153895) (lf 56628540153895)) (node (lf 51132727140365) (lf 860268901815189512) (lf 51132727140365) (lf 51132727140365)) (node (lf 138554371817700) (lf 134149546344456) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 11476787339) (lf 3416479) (lf 8117513256112264724548) (lf 11476787339)) (node (lf 26941189349391) (lf 7822284270745919422504) (lf 26941189349391) (lf 26941189349391)) (node (lf 51132995510293) (lf 122609640030244) (lf 51132995510293) (lf 51132995510293)) (node (lf 66528440295481) (lf 828743699055116308) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 14161191059) (lf 756683904920027152) (lf 14161191059) (lf 14161191059)) (node (lf 11511056563710617518104) (lf 1117015860944044086) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 68725718556701) (lf 1004413780731969604) (lf 68725718556701) (lf 68725718556701)) (node (lf 115457138689183988937637950) (lf 111055640952868) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 33537319477261) (lf 83567984214040) (lf 33537319477261) (lf 33537319477261)) (node (lf 11953940561512599404548) (lf 1008922871206674508) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15906709733) (lf 666607514862911496) (lf 15906709733) (lf 15906709733)) (node (lf 3490077) (lf 134151559610406) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1105927) (lf 3490135) (lf 909828285167910968) (lf 1105927)) (node (lf 57727112241189) (lf 1008911876090232860) (lf 57727112241189) (lf 57727112241189)) (node (lf 131405532717255) (lf 1098983321566609416) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846332147) (lf 91268860657676) (lf 16846332147) (lf 16846332147))) (node (node (lf 9731940485) (lf 136352529055772) (lf 115462277578826) (lf 9731940485)) (node (lf 11215908654132681310224) (lf 9150539916047970631720) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1098999269653364884) (lf 882810541734133802) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1153058410315284712) (lf 8117450179329202356244) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10268876933) (lf 8264925050528321617936) (lf 10268876933) (lf 10268876933)) (node (lf 33539064422427) (lf 9150539925943575281722) (lf 33539064422427) (lf 33539064422427)) (node (lf 778327) (lf 13289119814) (lf 778327) (lf 778327)) (node (lf 2105473) (lf 1062960569982205988) (lf 2105473) (lf 2105473))) (node (node (lf 221207) (lf 1008889885857595416) (lf 221207) (lf 221207)) (node (lf 15503909063) (lf 1135043453861691468) (lf 15503909063) (lf 15503909063)) (node (lf 16040911047) (lf 7231871349203642138632) (lf 16040911047) (lf 16040911047)) (node (lf 3326251) (lf 882806686598234160) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13745036271621) (lf 3539297) (lf 9003074058645175894072) (lf 13745036271621)) (node (lf 57728185999369) (lf 1008922871206674460) (lf 57728185999369) (lf 57728185999369)) (node (lf 1513262256791076880) (lf 1062926485121916940) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 13724936101522781798484) (lf 909804095509331980) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 7600842263877932630150) (lf 12885450816) (lf 9003002015344788996178) (lf 7600842263877932630150)) (node (lf 133053390676114) (lf 11677564974) (lf 133053390676114) (lf 133053390676114)) (node (lf 67626206978131) (lf 778288) (lf 67626206978131) (lf 67626206978131)) (node (lf 16846250203) (lf 9003001981259928535060) (lf 16846250203) (lf 16846250203))) (node (node (lf 31337759301653) (lf 7896071233846752313360) (lf 31337759301653) (lf 31337759301653)) (node (lf 1423205656265465884) (lf 1116998268757835840) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 1153045214564941984) (lf 1564752) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3195139) (lf 882796790993518630) (lf 3195139) (lf 3195139))) (node (node (lf 1564815) (lf 981868287690899480) (lf 1564815) (lf 1564815)) (node (lf 50033081294923) (lf 117661971955796) (lf 50033081294923) (lf 50033081294923)) (node (lf 16712016101) (lf 1062924286098276360) (lf 16712016101) (lf 16712016101)) (node (lf 3359035) (lf 107757508788272) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1138821) (lf 3162439) (lf 14093533232) (lf 1138821)) (node (lf 1008911880453030032) (lf 138548666662936) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 59928820162635) (lf 9150593986731289870426) (lf 59928820162635) (lf 59928820162635)) (node (lf 16846250155) (lf 909801896888844296) (lf 16846250155) (lf 16846250155))) (node (node (lf 6198790635083801870468) (lf 3309941) (lf 108864805060676) (lf 6198790635083801870468)) (node (lf 102816082649227) (lf 954855485616865320) (lf 102816082649227) (lf 102816082649227)) (node (lf 8043744303020015894674) (lf 105015306240036) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121147479) (lf 127552744914956) (lf 8121147479) (lf 8121147479))) (node (node (lf 79724123619464) (lf 1117012567442522202) (lf 79724123619464) (lf 79724123619464)) (node (lf 93696104730989123407757334) (lf 622646) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 51133398294557) (lf 1098983324787834936) (lf 51133398294557) (lf 51133398294557)) (node (lf 9445872513900345131228) (lf 120952453464100) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1269787) (lf 117657408552976) (lf 1269787) (lf 1269787)) (node (lf 140750441922720) (lf 136352327729216) (lf 140750441922720) (lf 140750441922720)) (node (lf 1089999768121016514) (lf 16376389748) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3277077) (lf 909818389563260966) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2483134469) (lf 3244369) (lf 945857082320977976) (lf 2483134469)) (node (lf 96218610196615) (lf 113254932594716) (lf 96218610196615) (lf 96218610196615)) (node (lf 59928551661581) (lf 860285394489851912) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943823) (lf 666609713886167052) (lf 16040943823) (lf 16040943823))) (node (node (lf 13624500363) (lf 3441023) (lf 129755526299716) (lf 13624500363)) (node (lf 91277957943850287122137102) (lf 9298023796645367906344) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 121510330785989) (lf 1826852) (lf 121510330785989) (lf 121510330785989)) (node (lf 113643749955258445950943288) (lf 9932505108) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14161240211) (lf 864770297587531792) (lf 14161240211) (lf 14161240211)) (node (lf 12416524441) (lf 7822284280641524072506) (lf 12416524441) (lf 12416524441)) (node (lf 139103322218715) (lf 13154115652) (lf 139103322218715) (lf 139103322218715)) (node (lf 2105567) (lf 127550328635428) (lf 2105567) (lf 2105567))) (node (node (lf 51131384569877) (lf 1116976278524887064) (lf 51131384569877) (lf 51131384569877)) (node (lf 14295801989) (lf 1008923970718318668) (lf 14295801989) (lf 14295801989)) (node (lf 15906676933) (lf 9002677715489687502856) (lf 15906676933) (lf 15906676933)) (node (lf 3490079) (lf 101166478721066) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9597689991) (lf 3440987) (lf 945857082321141816) (lf 9597689991)) (node (lf 31338833174537) (lf 113254932774940) (lf 31338833174537) (lf 31338833174537)) (node (lf 1071978770998051014) (lf 76972189581324) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16577880243) (lf 882782497342357516) (lf 16577880243) (lf 16577880243))) (node (node (lf 3154255887) (lf 11274838056) (lf 8707908148962381332554) (lf 3154255887)) (node (lf 1466419) (lf 119858042454056) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 11409285162) (lf 1761367) (lf 1761367)) (node (lf 1153058410315186360) (lf 909808493958610964) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 954846693886673028) (lf 864770297587744784) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 102816351084699) (lf 123157785346106) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827031) (lf 1062958376529264710) (lf 1827031) (lf 1827031)) (node (lf 8658034785) (lf 127550328799268) (lf 8658034785) (lf 8658034785))) (node (node (lf 778263) (lf 7084387477402337886232) (lf 778263) (lf 778263)) (node (lf 8486466157489704943750) (lf 8265105228598277226574) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15503777959) (lf 8117315064743311228936) (lf 15503777959) (lf 15503777959)) (node (lf 3244337) (lf 990893079265738800) (lf 3244337) (lf 3244337)))) (node (node (node (lf 9740061023700435124228) (lf 3309923) (lf 990899676335603772) (lf 9740061023700435124228)) (node (lf 128105521160329) (lf 981902372551442460) (lf 128105521160329) (lf 128105521160329)) (node (lf 50033618214931) (lf 105013292957716) (lf 50033618214931) (lf 50033618214931)) (node (lf 16712114419) (lf 7453367388276404027404) (lf 16712114419) (lf 16712114419))) (node (node (lf 44533509398543) (lf 116561319460940) (lf 129757942218856) (lf 44533509398543)) (node (lf 16443187349) (lf 8265123225404600696878) (lf 16443187349) (lf 16443187349)) (node (lf 138003542139091) (lf 129749620613168) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727732084829) (lf 91264834125860) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 10330320810210796666888) (lf 927820693310636048) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 516151) (lf 113262583201856) (lf 516151) (lf 516151)) (node (lf 942181) (lf 14093639762) (lf 942181) (lf 942181)) (node (lf 3285391) (lf 1044926379994775590) (lf 3285391) (lf 3285391))) (node (node (lf 2214830105) (lf 1134990677303197720) (lf 2214830105) (lf 2214830105)) (node (lf 58829040082955) (lf 123159530176596) (lf 58829040082955) (lf 58829040082955)) (node (lf 1117020816129425576) (lf 101164197019656) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3178813) (lf 1044942872669356080) (lf 3178813) (lf 3178813))))) (node (node (node (node (lf 1204359) (lf 3293511) (lf 16375513136) (lf 1204359)) (node (lf 417827) (lf 92364077334556) (lf 417827) (lf 417827)) (node (lf 42336231399437) (lf 9298276029010826690656) (lf 42336231399437) (lf 42336231399437)) (node (lf 68726792478797) (lf 1044909887320621064) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 2885787659) (lf 3424633) (lf 8707773037675025088580) (lf 2885787659)) (node (lf 1392780) (lf 1116985074618122280) (lf 1392780) (lf 1392780)) (node (lf 1744981) (lf 107764957872164) (lf 1744981) (lf 1744981)) (node (lf 7986667575) (lf 9003001976861882023948) (lf 7986667575) (lf 7986667575))) (node (node (lf 1204243) (lf 684626310076760080) (lf 1204243) (lf 1204243)) (node (lf 66524816023607) (lf 1117005965339246646) (lf 66524816023607) (lf 66524816023607)) (node (lf 53332555767885) (lf 1564732) (lf 53332555767885) (lf 53332555767885)) (node (lf 1139548161054703836) (lf 97861903990820) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 6107144219) (lf 123154966773776) (lf 6107144219) (lf 6107144219)) (node (lf 614467) (lf 963883575726948428) (lf 614467) (lf 614467)) (node (lf 7047258181) (lf 1099005865245966440) (lf 7047258181) (lf 7047258181)) (node (lf 3408153) (lf 1044926379995037734) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4630814725) (lf 3195219) (lf 1062950674377441336) (lf 4630814725)) (node (lf 126455515512999) (lf 102259682131996) (lf 126455515512999) (lf 126455515512999)) (node (lf 100344827885064449117683724) (lf 909832137216704520) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040714415) (lf 882782497342259212) (lf 16040714415) (lf 16040714415))) (node (node (lf 42333143932939) (lf 878297594512916496) (lf 8707908145663846449220) (lf 42333143932939)) (node (lf 1071961176664260774) (lf 981877083783921704) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 117112149942421) (lf 127556167467044) (lf 117112149942421) (lf 117112149942421)) (node (lf 13872528070710125199416) (lf 101165002326036) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 15944596496403) (lf 1008885487810871312) (lf 15944596496403) (lf 15944596496403)) (node (lf 136902151184553) (lf 9298023806540972556346) (lf 136902151184553) (lf 136902151184553)) (node (lf 123160135155924) (lf 1044942878508122180) (lf 123160135155924) (lf 123160135155924)) (node (lf 2056415) (lf 107757508788260) (lf 2056415) (lf 2056415))) (node (node (lf 85837127663781805736280084) (lf 756688305382555672) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 56630687883271) (lf 14630469708) (lf 56630687883271) (lf 56630687883271)) (node (lf 7449944167) (lf 74770817515528) (lf 7449944167) (lf 7449944167)) (node (lf 3260709) (lf 8560172049193664806954) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11208351879) (lf 3244381) (lf 1062950674377605176) (lf 11208351879)) (node (lf 26940786647049) (lf 123151745384476) (lf 26940786647049) (lf 26940786647049)) (node (lf 8781650092016033906830) (lf 882782499154460684) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9224480056519836713138) (lf 1062926485121531916) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9731956871) (lf 136352529055798) (lf 14764703824) (lf 9731956871)) (node (lf 11289668611578869858322) (lf 136350717116456) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 118211661586583) (lf 12818284592) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389615675) (lf 990873288056635412) (lf 8389615675) (lf 8389615675))) (node (node (lf 5838921751) (lf 7084387473004291375120) (lf 5838921751) (lf 5838921751)) (node (lf 1126004372998013082) (lf 138550948364346) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 12986944728738600452128) (lf 1004418179181199434) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 17249050849) (lf 14764703780) (lf 17249050849) (lf 17249050849))) (node (node (lf 1319055) (lf 7600923333064909127704) (lf 1319055) (lf 1319055)) (node (lf 15637979273) (lf 119860592590926) (lf 15637979273) (lf 15637979273)) (node (lf 66527500738601) (lf 828737101985349640) (lf 66527500738601) (lf 66527500738601)) (node (lf 3227955) (lf 5369200688) (lf 3227955) (lf 3227955)))) (node (node (node (lf 9731907719) (lf 3228009) (lf 111056043720764) (lf 9731907719)) (node (lf 1044936279962468488) (lf 1135024762163740700) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 102158438020456222074355730) (lf 891817739512496148) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 139104933028069) (lf 8560172032700990390284) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 44533509398537) (lf 136347495530563) (lf 44533509398537) (lf 44533509398537)) (node (lf 16376021140) (lf 138550143057966) (lf 16376021140) (lf 16376021140)) (node (lf 120410684874907) (lf 882810542271004722) (lf 120410684874907) (lf 120410684874907)) (node (lf 68726792364093) (lf 93461709930532) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10330428900450345582600) (lf 9664299024) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1564847) (lf 9150539929242110165056) (lf 1564847) (lf 1564847)) (node (lf 942147) (lf 1098993770618060882) (lf 942147) (lf 942147)) (node (lf 3350935) (lf 11140562982) (lf 3350935) (lf 3350935))) (node (node (lf 2214797329) (lf 9150512885654113337368) (lf 2214797329) (lf 2214797329)) (node (lf 99740291233316286277107722) (lf 138552693194836) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7315742763) (lf 74772159889416) (lf 7315742763) (lf 7315742763)) (node (lf 3408193) (lf 13288128560) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 155653) (lf 3547567) (lf 1098989367538040880) (lf 155653)) (node (lf 6510092321) (lf 117657945423896) (lf 6510092321) (lf 6510092321)) (node (lf 1053962173398212802) (lf 123159664394326) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040960235) (lf 1098953083654209544) (lf 16040960235) (lf 16040960235))) (node (node (lf 9731907717) (lf 3195245) (lf 129749620490300) (lf 9731907717)) (node (lf 10994736874783047434250) (lf 1135030259721961500) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 120410819158163) (lf 9932890132) (lf 120410819158163) (lf 120410819158163)) (node (lf 16712114389) (lf 8707773006888699510796) (lf 16712114389) (lf 16712114389))) (node (node (lf 82209907429036952849072140) (lf 1117005970372755534) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 31339772698647) (lf 954868679756480566) (lf 31339772698647) (lf 31339772698647)) (node (lf 9224371956382669815962) (lf 101161445589048) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139105067245805) (lf 101158828245028) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 101715631349897) (lf 9150512881256066826256) (lf 101715631349897) (lf 101715631349897)) (node (lf 96718788228421268288241712) (lf 9150548936441364922432) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1876163) (lf 15570108511) (lf 1876163) (lf 1876163)) (node (lf 3178765) (lf 7453367402570055188518) (lf 3178765) (lf 3178765)))) (node (node (node (lf 873778601320824964) (lf 3457357) (lf 882803388868755506) (lf 873778601320824964)) (node (lf 1315106069256880132) (lf 1116985074618007580) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 59928820162629) (lf 115461539487826) (lf 59928820162629) (lf 59928820162629)) (node (lf 1639378441399468108) (lf 120955406614536) (lf 1639378441399468108) (lf 1639378441399468108))) (node (node (lf 10403029131) (lf 3219847) (lf 1062957271447371844) (lf 10403029131)) (node (lf 1933452) (lf 102265856147496) (lf 1933452) (lf 1933452)) (node (lf 46734814781461) (lf 122609103093796) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577781975) (lf 7748380189865518874644) (lf 16577781975) (lf 16577781975))) (node (node (lf 10134659219) (lf 8264825971336519286800) (lf 10134659219) (lf 10134659219)) (node (lf 66524816023593) (lf 14362001462) (lf 66524816023593) (lf 66524816023593)) (node (lf 68725987057693) (lf 1004411581708681284) (lf 68725987057693) (lf 68725987057693)) (node (lf 1007711) (lf 990893079265738788) (lf 1007711) (lf 1007711))) (node (node (lf 14698111115) (lf 83566507819032) (lf 14698111115) (lf 14698111115)) (node (lf 1728707) (lf 1135020364117164108) (lf 1728707) (lf 1728707)) (node (lf 7852564549) (lf 7231754255613330292744) (lf 7852564549) (lf 7852564549)) (node (lf 3391773) (lf 120957419880486) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221601413) (lf 3375445) (lf 8117450199120411656248) (lf 13221601413)) (node (lf 26940786663461) (lf 105558217064476) (lf 26940786663461) (lf 26940786663461)) (node (lf 100949364644900102929465358) (lf 990896930509520904) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8255332435) (lf 1044912086343516172) (lf 8255332435) (lf 8255332435))) (node (node (lf 9887797112474035109892) (lf 1116999920173121560) (lf 1044946171204337738) (lf 9887797112474035109892)) (node (lf 26941189333009) (lf 113260972589096) (lf 26941189333009) (lf 26941189333009)) (node (lf 134704470204565) (lf 12819152934) (lf 134704470204565) (lf 134704470204565)) (node (lf 141303956283577) (lf 882786896194338836) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10268876947) (lf 8264898028930557345808) (lf 10268876947) (lf 10268876947)) (node (lf 33539064487979) (lf 7896134307331279798330) (lf 33539064487979) (lf 33539064487979)) (node (lf 1826911) (lf 909835989198389318) (lf 1826911) (lf 1826911)) (node (lf 1958111) (lf 13288128548) (lf 1958111) (lf 1958111))) (node (node (lf 270359) (lf 864774695634255896) (lf 270359) (lf 270359)) (node (lf 14430101703) (lf 1135030259721961548) (lf 14430101703) (lf 14430101703)) (node (lf 16577798375) (lf 1044909887320260616) (lf 16577798375) (lf 16577798375)) (node (lf 3162411) (lf 882803388063301680) (lf 3162411) (lf 3162411)))) (node (node (node (lf 7305658333200028598407) (lf 3473761) (lf 134152767569976) (lf 7305658333200028598407)) (node (lf 31339370061833) (lf 981897974504865820) (lf 31339370061833) (lf 31339370061833)) (node (lf 1513262256791076940) (lf 9396019212) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 13724936103172250681444) (lf 101164465455116) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 11745222791) (lf 107215269232704) (lf 1062977062656868432) (lf 11745222791)) (node (lf 16308986035) (lf 9297996778346138517550) (lf 16308986035) (lf 16308986035)) (node (lf 9076798001593970114710) (lf 115461539381296) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980598971) (lf 9002956945263654748180) (lf 16980598971) (lf 16980598971))) (node (node (lf 14429642887) (lf 9297996761853464100880) (lf 14429642887) (lf 14429642887)) (node (lf 68723839311901) (lf 981890277923455040) (lf 68723839311901) (lf 68723839311901)) (node (lf 140752589668572) (lf 1004423676739420234) (lf 140752589668572) (lf 140752589668572)) (node (lf 1157563659344150720) (lf 1099008059235991588) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 1564827) (lf 9298023787849274884120) (lf 1564827) (lf 1564827)) (node (lf 15570878600) (lf 136353267253326) (lf 15570878600) (lf 15570878600)) (node (lf 16712016103) (lf 9127198728) (lf 16712016103) (lf 16712016103)) (node (lf 3506487) (lf 134148203708464) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 155659) (lf 3260741) (lf 127550328799280) (lf 155659)) (node (lf 12953329809) (lf 123155503644696) (lf 12953329809) (lf 12953329809)) (node (lf 8634058124478159274122) (lf 138552827412566) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943819) (lf 8560172030501967134728) (lf 16040943819) (lf 16040943819))) (node (node (lf 10268844169) (lf 3482023) (lf 15570108476) (lf 10268844169)) (node (lf 15772016811) (lf 95668786282536) (lf 15772016811) (lf 15772016811)) (node (lf 133605092909203) (lf 1062930883168428052) (lf 133605092909203) (lf 133605092909203)) (node (lf 16443547861) (lf 1098955282677628940) (lf 16443547861) (lf 16443547861))) (node (node (lf 88520417976457) (lf 1008923977362178134) (lf 88520417976457) (lf 88520417976457)) (node (lf 93694038668630720082395158) (lf 1116998268757737526) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 68725987057755) (lf 12819300408) (lf 68725987057755) (lf 68725987057755)) (node (lf 141304224719069) (lf 111055640854564) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 828746454143238280) (lf 9150539902853831098384) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106115624272032) (lf 123158187999296) (lf 106115624272032) (lf 106115624272032)) (node (lf 1990891) (lf 15839518828) (lf 1990891) (lf 1990891)) (node (lf 3457297) (lf 8560172046994641551398) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2483101701) (lf 3490127) (lf 990889780731052082) (lf 2483101701)) (node (lf 56628540203047) (lf 102258474139676) (lf 56628540203047) (lf 56628540203047)) (node (lf 59928820162573) (lf 105012487553032) (lf 59928820162573) (lf 59928820162573)) (node (lf 1957999) (lf 8560280116893024223240) (lf 1957999) (lf 1957999))) (node (node (lf 13624270987) (lf 3539325) (lf 9002956971651933814852) (lf 13624270987)) (node (lf 61026184060967) (lf 8265006128515753967656) (lf 61026184060967) (lf 61026184060967)) (node (lf 64327672045589) (lf 516132) (lf 64327672045589) (lf 64327672045589)) (node (lf 70926621122665) (lf 81367887380500) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 12013723795) (lf 783705503086903312) (lf 12013723795) (lf 12013723795)) (node (lf 12953526441) (lf 16643981366) (lf 12953526441) (lf 12953526441)) (node (lf 68725718491165) (lf 1004418178778546244) (lf 68725718491165) (lf 68725718491165)) (node (lf 2105595) (lf 5369200676) (lf 2105595) (lf 2105595))) (node (node (lf 51129505521677) (lf 963853888912588824) (lf 51129505521677) (lf 51129505521677)) (node (lf 11953940565910645915652) (lf 14227767372) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16443580645) (lf 7231790284410349322248) (lf 16443580645) (lf 16443580645)) (node (lf 3522845) (lf 882798990016774186) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2617319431) (lf 3539287) (lf 111063023042616) (lf 2617319431)) (node (lf 31339370061863) (lf 12885426204) (lf 31339370061863) (lf 31339370061863)) (node (lf 113813078204559) (lf 860268902083624972) (lf 113813078204559) (lf 113813078204559)) (node (lf 16443662547) (lf 8560036924712169029644) (lf 16443662547) (lf 16443662547))) (node (node (lf 79174300680324) (lf 878297596123529256) (lf 120959835799626) (lf 79174300680324)) (node (lf 1369129474381430824) (lf 8265105207707556298792) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1098995421161226388) (lf 891817740988891178) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9445854497302812360888) (lf 8560172037099036901396) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 117108257235077) (lf 95667175669776) (lf 117108257235077) (lf 117108257235077)) (node (lf 67624059232299) (lf 9298113878533520130106) (lf 67624059232299) (lf 67624059232299)) (node (lf 778319) (lf 13288333382) (lf 778319) (lf 778319)) (node (lf 8658067577) (lf 115454224498724) (lf 8658067577) (lf 8658067577))) (node (node (lf 221199) (lf 10200989720) (lf 221199) (lf 221199)) (node (lf 14430036103) (lf 7896161339924160348238) (lf 14430036103) (lf 14430036103)) (node (lf 16040911015) (lf 7453232278088559411208) (lf 16040911015) (lf 16040911015)) (node (lf 3359023) (lf 101160438923312) (lf 3359023) (lf 3359023)))) (node (node (node (lf 22541129293829) (lf 3162467) (lf 909834881834975292) (lf 22541129293829)) (node (lf 101716168335497) (lf 14227767324) (lf 101716168335497) (lf 101716168335497)) (node (lf 1513262256791060496) (lf 105013292859412) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 13724936103172250566740) (lf 76971183144972) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 1187857) (lf 13087801408) (lf 127558113624156) (lf 1187857)) (node (lf 12416606357) (lf 113261375242286) (lf 12416606357) (lf 12416606357)) (node (lf 104576584825608357357961242) (lf 1826864) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846250171) (lf 91262686642212) (lf 16846250171) (lf 16846250171))) (node (node (lf 18143619751945) (lf 105562780467216) (lf 18143619751945) (lf 18143619751945)) (node (lf 1564735) (lf 1135012667535753280) (lf 1564735) (lf 1564735)) (node (lf 140752589668512) (lf 778320) (lf 140752589668512) (lf 140752589668512)) (node (lf 3219847) (lf 891803990382477350) (lf 3219847) (lf 3219847))) (node (node (lf 1826959) (lf 1008889885857775640) (lf 1826959) (lf 1826959)) (node (lf 58829174317131) (lf 8265123246295321624660) (lf 58829174317131) (lf 58829174317131)) (node (lf 136904835899561) (lf 1098953083654111240) (lf 136904835899561) (lf 136904835899561)) (node (lf 3440955) (lf 945863679390810160) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1204357) (lf 3211591) (lf 14764703792) (lf 1204357)) (node (lf 303139) (lf 92362600939548) (lf 303139) (lf 303139)) (node (lf 44535388921869) (lf 9298167939321234718810) (lf 44535388921869) (lf 44535388921869)) (node (lf 15772246187) (lf 111059801817096) (lf 15772246187) (lf 15772246187))) (node (node (lf 1138699) (lf 3342709) (lf 909834882237677636) (lf 1138699)) (node (lf 129204361715851) (lf 963862685005824040) (lf 129204361715851) (lf 129204361715851)) (node (lf 8929188018558074372242) (lf 122607492284452) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8121147447) (lf 129751768203276) (lf 8121147447) (lf 8121147447))) (node (node (lf 87970662170764) (lf 15033983072) (lf 87970662170764) (lf 87970662170764)) (node (lf 1515577) (lf 136347495530550) (lf 1515577) (lf 1515577)) (node (lf 68725718605901) (lf 107764957872188) (lf 68725718605901) (lf 68725718605901)) (node (lf 1153060609606975724) (lf 127550328537124) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1946378259) (lf 9150548910053085855760) (lf 1946378259) (lf 1946378259)) (node (lf 1153027620231119008) (lf 138551351017536) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1876069) (lf 1062970471157170268) (lf 1876069) (lf 1876069)) (node (lf 3293461) (lf 8707773021182350671910) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4630618117) (lf 3293521) (lf 12348522552) (lf 4630618117)) (node (lf 127005338443943) (lf 442396) (lf 127005338443943) (lf 127005338443943)) (node (lf 59929625468941) (lf 860288693024784392) (lf 59929625468941) (lf 59929625468941)) (node (lf 16040943791) (lf 666609716033650700) (lf 16040943791) (lf 16040943791))) (node (node (lf 7453250302387237781643) (lf 3506559) (lf 134153572876356) (lf 7453250302387237781643)) (node (lf 96218744414351) (lf 927833887450169384) (lf 96218744414351) (lf 96218744414351)) (node (lf 134705007206611) (lf 120959097602084) (lf 134705007206611) (lf 134705007206611)) (node (lf 13872528070710259515448) (lf 990873288056373268) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14161436819) (lf 79169937702928) (lf 14161436819) (lf 14161436819)) (node (lf 16711622825) (lf 7896071256936496496698) (lf 16711622825) (lf 16711622825)) (node (lf 139103053766869) (lf 14966882372) (lf 139103053766869) (lf 139103053766869)) (node (lf 2105535) (lf 129749620326436) (lf 2105535) (lf 2105535))) (node (node (lf 51131384569869) (lf 1134990677302804504) (lf 51131384569869) (lf 51131384569869)) (node (lf 1026937276495052932) (lf 14362001484) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16443547845) (lf 747672307484622856) (lf 16443547845) (lf 16443547845)) (node (lf 3178789) (lf 882798990016872490) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10134560903) (lf 3473755) (lf 12348686392) (lf 10134560903)) (node (lf 57728185999399) (lf 116553870311452) (lf 57728185999399) (lf 57728185999399)) (node (lf 999912930287337614) (lf 860280996711710732) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16846315731) (lf 76971183046668) (lf 16846315731) (lf 16846315731))) (node (node (lf 5301739535) (lf 13087604776) (lf 14093533264) (lf 5301739535)) (node (lf 63225878470707) (lf 123156577386536) (lf 63225878470707) (lf 63225878470707)) (node (lf 12618104422856248672278) (lf 14966669354) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1153058410180968632) (lf 111060607123476) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1237015) (lf 1008885487811084304) (lf 1237015) (lf 1237015)) (node (lf 855786745484361882) (lf 9150593969139103825978) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1827023) (lf 1098987173548294214) (lf 1827023) (lf 1827023)) (node (lf 8658034753) (lf 129749620490276) (lf 8658034753) (lf 8658034753))) (node (node (lf 86441664369572614215221262) (lf 102264782405656) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 15637995717) (lf 117661569302606) (lf 15637995717) (lf 15637995717)) (node (lf 9076870068535266164902) (lf 8560036922513145774088) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3309873) (lf 1044936275599491120) (lf 3309873) (lf 3309873)))) (node (node (node (lf 9740061028098481635332) (lf 3342691) (lf 1062957271447273532) (lf 9740061028098481635332)) (node (lf 101166412513416) (lf 1008923970718318620) (lf 101166412513416) (lf 101166412513416)) (node (lf 102158438020456222141603906) (lf 81370236190740) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 139104664576213) (lf 882782498147827724) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 26939175837705) (lf 123158389325900) (lf 26939175837705) (lf 26939175837705)) (node (lf 12349489300) (lf 119858445107246) (lf 12349489300) (lf 12349489300)) (node (lf 138003542139083) (lf 129757338239024) (lf 138003542139083) (lf 138003542139083)) (node (lf 68727329366109) (lf 11140382756) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10330428900450345598996) (lf 954842291477512208) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 516143) (lf 9150512907644345892928) (lf 516143) (lf 516143)) (node (lf 876647) (lf 14966997074) (lf 876647) (lf 876647)) (node (lf 3293443) (lf 101166210285606) (lf 3293443) (lf 3293443))) (node (node (lf 2214830097) (lf 7896134288639582126104) (lf 2214830097) (lf 2214830097)) (node (lf 99740291233317385855918146) (lf 9150593983432754987092) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1925227) (lf 8117396129536604045320) (lf 1925227) (lf 1925227)) (node (lf 3277117) (lf 1062957271447273520) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 1597575) (lf 3162443) (lf 1044956066809086000) (lf 1597575)) (node (lf 1315073083908046852) (lf 954855485616750620) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 59929625469003) (lf 138555109113976) (lf 59929625469003) (lf 59929625469003)) (node (lf 1639378441399517284) (lf 1062924286098538504) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 5033271307) (lf 3449251) (lf 945863679390908484) (lf 5033271307)) (node (lf 1933482) (lf 1134999473396039720) (lf 1933482) (lf 1933482)) (node (lf 51132995625029) (lf 122608700391460) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712130803) (lf 81367081975828) (lf 16712130803) (lf 16712130803))) (node (node (lf 3422724115) (lf 684626311821590544) (lf 3422724115) (lf 3422724115)) (node (lf 31339772715033) (lf 1135020364117164086) (lf 31339772715033) (lf 31339772715033)) (node (lf 68725987057749) (lf 778300) (lf 68725987057749) (lf 68725987057749)) (node (lf 1153060609204256988) (lf 11945787428) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 6107389979) (lf 9150593946049359642640) (lf 6107389979) (lf 6107389979)) (node (lf 680003) (lf 981897974504865868) (lf 680003) (lf 680003)) (node (lf 7047258149) (lf 5460866824533992112136) (lf 7047258149) (lf 7047258149)) (node (lf 3424537) (lf 1062940778772955174) (lf 3424537) (lf 3424537)))) (node (node (node (lf 9463472261) (lf 3227987) (lf 1098979471933276216) (lf 9463472261)) (node (lf 1035923583082487942) (lf 954865381221548060) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 100344827939109294114947084) (lf 945860934235734024) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1076488969238724782) (lf 909804095509135372) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 15944059559941) (lf 954870333050617872) (lf 9003074065242245660740) (lf 15944059559941)) (node (lf 1071961176664260750) (lf 1008898681950797864) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 134704470319253) (lf 129755190755364) (lf 134704470319253) (lf 134704470319253)) (node (lf 136905775554793) (lf 81369229656084) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 15944596496389) (lf 9663905808) (lf 15944596496389) (lf 15944596496389)) (node (lf 136902151184537) (lf 954865381221695546) (lf 136902151184537) (lf 136902151184537)) (node (lf 1135030266232520916) (lf 1044942872669577284) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 2056383) (lf 13153894436) (lf 2056383) (lf 2056383))) (node (node (lf 85837127663781805736280076) (lf 92369177608216) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12027736550504854511682) (lf 1117012562409111628) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7047274567) (lf 882780298319003656) (lf 7047274567) (lf 7047274567)) (node (lf 3309861) (lf 11409162282) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13355835527) (lf 3318163) (lf 115461069619256) (lf 13355835527)) (node (lf 57727649128485) (lf 622620) (lf 57727649128485) (lf 57727649128485)) (node (lf 53331750412365) (lf 891817738975625228) (lf 53331750412365) (lf 53331750412365)) (node (lf 2007157) (lf 1098955282677366796) (lf 2007157) (lf 2007157))) (node (node (lf 11745239183) (lf 107214866579514) (lf 15570108496) (lf 11745239183)) (node (lf 11289920815357227327522) (lf 138549740404776) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1108007568553951430) (lf 107764957872176) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8255135803) (lf 1062930883168305172) (lf 8255135803) (lf 8255135803))) (node (node (lf 10268893331) (lf 837748700628860944) (lf 10268893331) (lf 10268893331)) (node (lf 9224227823600260169882) (lf 9298276008120105762874) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12987084341976450695200) (lf 13557555274) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17249050817) (lf 15570108452) (lf 17249050817) (lf 17249050817))) (node (node (lf 1564833) (lf 7896071238244798824472) (lf 1564833) (lf 1564833)) (node (lf 15570878660) (lf 9150566958536455831630) (lf 15570878660) (lf 15570878660)) (node (lf 13282196222757368004648) (lf 74770817613832) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3277107) (lf 115454224334896) (lf 3277107) (lf 3277107)))) (node (node (node (lf 10268778631) (lf 3260777) (lf 13556596796) (lf 10268778631)) (node (lf 127555698237576) (lf 1008926169741606940) (lf 127555698237576) (lf 127555698237576)) (node (lf 120410953392339) (lf 909832138022010900) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104933028053) (lf 8707745985290935238668) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 44533509529617) (lf 136352529055820) (lf 44533509529617) (lf 44533509529617)) (node (lf 16376070292) (lf 102259682132022) (lf 16376070292) (lf 16376070292)) (node (lf 9224371956933029675210) (lf 891817741525762098) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852675792889672658419772) (lf 882798990016725028) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 84122774184073) (lf 1134986279256686608) (lf 84122774184073) (lf 84122774184073)) (node (lf 1581121) (lf 9298113881832055013440) (lf 1581121) (lf 1581121)) (node (lf 106994141370981130044981282) (lf 14765514844) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178761) (lf 990883183661121574) (lf 3178761) (lf 3178761))) (node (node (lf 4362346521) (lf 116558433779736) (lf 4362346521) (lf 4362346521)) (node (lf 99740291233317385788735498) (lf 8265123247394833252438) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449960523) (lf 9127297032) (lf 7449960523) (lf 7449960523)) (node (lf 3440961) (lf 111056043720752) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 286725) (lf 3178821) (lf 115454224498736) (lf 286725)) (node (lf 10805780625) (lf 9150548914451132366872) (lf 10805780625) (lf 10805780625)) (node (lf 981897982089117834) (lf 9150593984532266614870) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16846266603) (lf 882780299124572168) (lf 16846266603) (lf 16846266603))) (node (node (lf 10268778629) (lf 3244397) (lf 14093533244) (lf 10268778629)) (node (lf 10994736881380117200906) (lf 16643981340) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 133604958691475) (lf 14966489108) (lf 133604958691475) (lf 133604958691475)) (node (lf 139104664461525) (lf 9395896332) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 82209907429036952849072136) (lf 14227767331) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 65424767508519) (lf 963875879145439286) (lf 65424767508519) (lf 65424767508519)) (node (lf 1810525) (lf 882810542673657912) (lf 1810525) (lf 1810525)) (node (lf 139105067245789) (lf 4026925092) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 6789122479188201341064) (lf 7896161305839299887120) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 96718788228421268288241696) (lf 9298122889031309770816) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1925351) (lf 15571083368) (lf 1925351) (lf 1925351)) (node (lf 3244301) (lf 882796791798988838) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1089541) (lf 3490125) (lf 107764085456946) (lf 1089541)) (node (lf 1368103) (lf 1134999473395925020) (lf 1368103) (lf 1368103)) (node (lf 44535388872717) (lf 1564767) (lf 44535388872717) (lf 44535388872717)) (node (lf 16980484331) (lf 127552476479496) (lf 16980484331) (lf 16980484331))) (node (node (lf 11476770955) (lf 3375485) (lf 1098986069003206724) (lf 11476770955)) (node (lf 1433647) (lf 9297996775047603634216) (lf 1433647) (lf 1433647)) (node (lf 64327135158293) (lf 115461539381284) (lf 64327135158293) (lf 64327135158293)) (node (lf 1117028513516142806) (lf 9002758786880050085908) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 10403094675) (lf 83572547584016) (lf 10403094675) (lf 10403094675)) (node (lf 66524816023577) (lf 1008926169741606966) (lf 66524816023577) (lf 66524816023577)) (node (lf 68725718556749) (lf 909834889686761540) (lf 68725718556749) (lf 68725718556749)) (node (lf 974959) (lf 1044936275599491108) (lf 974959) (lf 974959))) (node (node (lf 14698373275) (lf 837753097467166744) (lf 14698373275) (lf 14698373275)) (node (lf 1613893) (lf 963886874261880908) (lf 1613893) (lf 1613893)) (node (lf 7852564517) (lf 76974940848136) (lf 7852564517) (lf 7852564517)) (node (lf 3440925) (lf 127554489745446) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13221666949) (lf 3359063) (lf 8707746009480191049784) (lf 13221666949)) (node (lf 31338833174565) (lf 954868679756480540) (lf 31338833174565) (lf 31338833174565)) (node (lf 100949364644900102929432590) (lf 1044940126038065160) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7718199347) (lf 7231871351402665394188) (lf 7718199347) (lf 7718199347))) (node (node (lf 9887797112474236461060) (lf 13086851100) (lf 1062960569982255178) (lf 9887797112474236461060)) (node (lf 35737416622097) (lf 8043735271623384268840) (lf 35737416622097) (lf 35737416622097)) (node (lf 1098999269653364932) (lf 11140849702) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 136905641238713) (lf 7748515297854340235284) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 117108257235091) (lf 92368640737296) (lf 117108257235091) (lf 117108257235091)) (node (lf 33539064487963) (lf 8265096210403906191418) (lf 33539064487963) (lf 33539064487963)) (node (lf 794719) (lf 909835982755938374) (lf 794719) (lf 794719)) (node (lf 1958079) (lf 111056043720740) (lf 1958079) (lf 1958079))) (node (node (lf 270351) (lf 83567984427032) (lf 270351) (lf 270351)) (node (lf 15503843527) (lf 16643981388) (lf 15503843527) (lf 15503843527)) (node (lf 15638257863) (lf 1062924286098178056) (lf 15638257863) (lf 15638257863)) (node (lf 3244331) (lf 11945787440) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1122313) (lf 3490145) (lf 8707854095871248138296) (lf 1122313)) (node (lf 57728186064937) (lf 13825064988) (lf 57728186064937) (lf 57728186064937)) (node (lf 12396644407632502292496) (lf 14966423564) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 13724936103172250681428) (lf 8117396131735627300876) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 13892706439) (lf 963877535526600768) (lf 120960372670546) (lf 13892706439)) (node (lf 16308920467) (lf 105564793733166) (lf 16308920467) (lf 16308920467)) (node (lf 1794139) (lf 115455096930352) (lf 1794139) (lf 1794139)) (node (lf 16846315739) (lf 120956211920916) (lf 16846315739) (lf 16846315739))) (node (node (lf 963853893275631750) (lf 864770298393133072) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1423205656265465914) (lf 1008911876090331200) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 123709958095008) (lf 1062960575552520266) (lf 123709958095008) (lf 123709958095008)) (node (lf 3162371) (lf 828753594659766310) (lf 3162371) (lf 3162371))) (node (node (lf 1237135) (lf 927825091357147160) (lf 1237135) (lf 1237135)) (node (lf 15570862216) (lf 138552290541646) (lf 15570862216) (lf 15570862216)) (node (lf 136904835915945) (lf 990866690986606600) (lf 136904835915945) (lf 136904835915945)) (node (lf 3522871) (lf 891820483057057840) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293509) (lf 129749620490288) (lf 77978150488493595035746308)) (node (lf 15100813457) (lf 9150593950447406153752) (lf 15100813457) (lf 15100813457)) (node (lf 44535388921925) (lf 9298276023513268551766) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040943787) (lf 8707745983091911983112) (lf 16040943787) (lf 16040943787))) (node (node (lf 11342585993) (lf 3178869) (lf 15838576700) (lf 11342585993)) (node (lf 12550758539) (lf 864783491727278120) (lf 12550758539) (lf 12550758539)) (node (lf 133605361344659) (lf 105014769303588) (lf 133605361344659) (lf 133605361344659)) (node (lf 9298276040563618513108) (lf 8117513225325939146764) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 720655664502898824) (lf 1008926176385433690) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 93696104730989123407855654) (lf 1135012667535654966) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332555816989) (lf 14966784056) (lf 53332555816989) (lf 53332555816989)) (node (lf 141304224653533) (lf 5369102372) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 828750302635278472) (lf 8043744265628499492880) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 140750441922744) (lf 9150593972437638709312) (lf 140750441922744) (lf 140750441922744)) (node (lf 1925315) (lf 16376127604) (lf 1925315) (lf 1925315)) (node (lf 3490065) (lf 8707745999584586399782) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4630585349) (lf 3178833) (lf 882806686598266936) (lf 4630585349)) (node (lf 88859811084653856798556166) (lf 105557411676188) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 59929625468997) (lf 860280996443275272) (lf 59929625468997) (lf 59929625468997)) (node (lf 7449927727) (lf 8707908112678497615880) (lf 7449927727) (lf 7449927727))) (node (node (lf 11476885643) (lf 3359103) (lf 120959433146436) (lf 11476885643)) (node (lf 25841409253391) (lf 105564391079976) (lf 25841409253391) (lf 25841409253391)) (node (lf 64327135043605) (lf 1564708) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528306077753) (lf 882786895388868628) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14161207443) (lf 79168461307920) (lf 14161207443) (lf 14161207443)) (node (lf 12953526425) (lf 16912449590) (lf 12953526425) (lf 12953526425)) (node (lf 105181121531399715726983244) (lf 13153894463) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 2105591) (lf 491556) (lf 2105591) (lf 2105591))) (node (node (lf 33537050976269) (lf 1008889885857382424) (lf 33537050976269) (lf 33537050976269)) (node (lf 97926681115943859833552900) (lf 1135023662652096588) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638241477) (lf 7748299118475156291592) (lf 15638241477) (lf 15638241477)) (node (lf 3359007) (lf 11408900138) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4764803079) (lf 3359067) (lf 8117477220718175928376) (lf 4764803079)) (node (lf 26940786663433) (lf 1116998268757737500) (lf 26940786663433) (lf 26940786663433)) (node (lf 131405532717199) (lf 666609717040283660) (lf 131405532717199) (lf 131405532717199)) (node (lf 16443662515) (lf 828739301008605196) (lf 16443662515) (lf 16443662515))) (node (node (lf 1171471) (lf 927848736896958504) (lf 129755928952906) (lf 1171471)) (node (lf 1369121227842846736) (lf 117659019165736) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 9003002017000365523092) (lf 909832139498405930) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1153058410315284664) (lf 8707745989688981749780) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14295441557) (lf 9150368766067990708240) (lf 14295441557) (lf 14295441557)) (node (lf 94905178124558541550665754) (lf 8265105217603160948794) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1843423) (lf 14966898758) (lf 1843423) (lf 1843423)) (node (lf 8658067553) (lf 655396) (lf 8658067553) (lf 8658067553))) (node (node (lf 778267) (lf 1116976278525100056) (lf 778267) (lf 778267)) (node (lf 15503777927) (lf 8043735292514105196622) (lf 15503777927) (lf 15503777927)) (node (lf 16577781959) (lf 747672310303211528) (lf 16577781959) (lf 16577781959)) (node (lf 3178801) (lf 945857082320945200) (lf 3178801) (lf 3178801)))) (node (node (node (lf 22541666230281) (lf 3195235) (lf 107757508788284) (lf 22541666230281)) (node (lf 128105521160359) (lf 1117009263874179100) (lf 128105521160359) (lf 128105521160359)) (node (lf 1728595) (lf 81370236092436) (lf 1728595) (lf 1728595)) (node (lf 139104933028083) (lf 9395732492) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 26939175854093) (lf 1116999922857476160) (lf 129757136912476) (lf 26939175854093)) (node (lf 16443187379) (lf 116559910174766) (lf 16443187379) (lf 16443187379)) (node (lf 104576584825608357357895706) (lf 120959097602096) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846119099) (lf 91263491948580) (lf 16846119099) (lf 16846119099))) (node (node (lf 31337759285257) (lf 9150449830861283524624) (lf 31337759285257) (lf 31337759285257)) (node (lf 532543) (lf 7896134310629814681664) (lf 532543) (lf 532543)) (node (lf 843877) (lf 1826896) (lf 843877) (lf 843877)) (node (lf 3252619) (lf 11140464678) (lf 3252619) (lf 3252619))) (node (node (lf 8191210140627507527822) (lf 10201169944) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 43435877294091) (lf 119860995244116) (lf 43435877294091) (lf 43435877294091)) (node (lf 15638241449) (lf 828737102253850632) (lf 15638241449) (lf 15638241449)) (node (lf 3506491) (lf 13153894448) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1597573) (lf 3227975) (lf 15570108464) (lf 1597573)) (node (lf 319523) (lf 837761893560287260) (lf 319523) (lf 319523)) (node (lf 51132458688581) (lf 136354475212896) (lf 51132458688581) (lf 51132458688581)) (node (lf 9224444023324234301610) (lf 9127460872) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1006739467) (lf 3252619) (lf 111063828348996) (lf 1006739467)) (node (lf 1053944579064422538) (lf 1008898681950617640) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 8929206032956583854226) (lf 105015708942372) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 7986896951) (lf 134149814779916) (lf 7986896951) (lf 7986896951))) (node (node (lf 87970662170760) (lf 1117015865977405536) (lf 87970662170760) (lf 87970662170760)) (node (lf 35737953558569) (lf 138546787221558) (lf 35737953558569) (lf 35737953558569)) (node (lf 51133398229021) (lf 108864469516348) (lf 51133398229021) (lf 51133398229021)) (node (lf 1153060609606975708) (lf 129749620228132) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1946378251) (lf 9298122862643030704144) (lf 1946378251) (lf 1946378251)) (node (lf 565315) (lf 9298276011418640646208) (lf 565315) (lf 565315)) (node (lf 7315726437) (lf 1062970465587028060) (lf 7315726437) (lf 7315726437)) (node (lf 3326229) (lf 11140726822) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2483200005) (lf 3342673) (lf 990893079265771576) (lf 2483200005)) (node (lf 127004935774343) (lf 136347495350300) (lf 127004935774343) (lf 127004935774343)) (node (lf 100344827939109294114947140) (lf 882810539452432392) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040911055) (lf 747674506507878412) (lf 16040911055) (lf 16040911055))) (node (node (lf 1155085) (lf 3539327) (lf 8707854102468317904964) (lf 1155085)) (node (lf 131403384971431) (lf 954855485617045544) (lf 131403384971431) (lf 131403384971431)) (node (lf 121510330785941) (lf 120952655151140) (lf 121510330785941) (lf 121510330785941)) (node (lf 13872496543863466164280) (lf 1098959680723877908) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 7748434236364146507923) (lf 954842291477118992) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16711622809) (lf 105565599039546) (lf 16711622809) (lf 16711622809)) (node (lf 139103322218709) (lf 990899676537126980) (lf 139103322218709) (lf 139103322218709)) (node (lf 2056439) (lf 134148203708452) (lf 2056439) (lf 2056439))) (node (node (lf 85835946946058649289785356) (lf 756688303906160664) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1630279) (lf 1135024762163740748) (lf 1630279) (lf 1630279)) (node (lf 1099008067021611204) (lf 74770012209160) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3195173) (lf 882798990822244394) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11208302727) (lf 3490139) (lf 990893079265935416) (lf 11208302727)) (node (lf 57727112241161) (lf 117653516156956) (lf 57727112241161) (lf 57727112241161)) (node (lf 1071978770998050958) (lf 860285394758287372) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16846315699) (lf 9395634188) (lf 16846315699) (lf 16846315699))) (node (node (lf 5301985295) (lf 13087653934) (lf 990907372917112912) (lf 5301985295)) (node (lf 63225610002451) (lf 9150593959243499175976) (lf 63225610002451) (lf 63225610002451)) (node (lf 12618104422856248573974) (lf 105015306240048) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8389615723) (lf 945837291111841812) (lf 8389615723) (lf 8389615723))) (node (node (lf 3691192343) (lf 9664118800) (lf 3691192343) (lf 3691192343)) (node (lf 1126004372998078634) (lf 9298167921729048674362) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1843297) (lf 111063492853834) (lf 1843297) (lf 1843297)) (node (lf 8657838145) (lf 134148203872292) (lf 8657838145) (lf 8657838145))) (node (node (lf 1319067) (lf 9297996766251510611992) (lf 1319067) (lf 1319067)) (node (lf 13356277897) (lf 9150548944137946316878) (lf 13356277897) (lf 13356277897)) (node (lf 1908841) (lf 765686706665242632) (lf 1908841) (lf 1908841)) (node (lf 3326257) (lf 1098979471933243440) (lf 3326257) (lf 3326257)))) (node (node (node (lf 84122371432583) (lf 3178857) (lf 1098986069003108412) (lf 84122371432583)) (node (lf 127555698237606) (lf 14362001436) (lf 127555698237606) (lf 127555698237606)) (node (lf 102158438002440724053245970) (lf 882810540257738772) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16980549875) (lf 107761535320076) (lf 16980549875) (lf 16980549875))) (node (node (lf 44531361882121) (lf 622659) (lf 44531361882121) (lf 44531361882121)) (node (lf 16376070322) (lf 123156980039726) (lf 16376070322) (lf 16376070322)) (node (lf 121510733373595) (lf 134153237332016) (lf 121510733373595) (lf 121510733373595)) (node (lf 68727329366077) (lf 990883183660941348) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10330428896601853558792) (lf 963849490866470928) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1581247) (lf 8265096213702441074752) (lf 1581247) (lf 1581247)) (node (lf 942183) (lf 1044950575089516626) (lf 942183) (lf 942183)) (node (lf 3318163) (lf 8560118003799113007142) (lf 3318163) (lf 3318163))) (node (node (lf 4362346525) (lf 8043708241229526974488) (lf 4362346525) (lf 4362346525)) (node (lf 99739700883462732043010058) (lf 9298167936022699835476) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8255283307) (lf 8560117987306438590472) (lf 8255283307) (lf 8255283307)) (node (lf 3350935) (lf 1098986069003108400) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204363) (lf 3195211) (lf 1098999263142838320) (lf 1204363)) (node (lf 1315106069458231330) (lf 981877083783626780) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 51132458688525) (lf 12818571312) (lf 51132458688525) (lf 51132458688525)) (node (lf 1639370194860933196) (lf 1098953083654373384) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 5033287691) (lf 3506553) (lf 13153992772) (lf 5033287691)) (node (lf 15839084684) (lf 7084387486198430908456) (lf 15839084684) (lf 15839084684)) (node (lf 64327672045651) (lf 108864469516324) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712130791) (lf 81369229459476) (lf 16712130791) (lf 16712130791))) (node (node (lf 5570207763) (lf 7084234350616960499728) (lf 5570207763) (lf 5570207763)) (node (lf 66524279136297) (lf 14227767350) (lf 66524279136297) (lf 66524279136297)) (node (lf 53332555767837) (lf 120952655151164) (lf 53332555767837) (lf 53332555767837)) (node (lf 1056887) (lf 101159096746020) (lf 1056887) (lf 1056887))) (node (node (lf 12550627475) (lf 136349106503696) (lf 12550627475) (lf 12550627475)) (node (lf 1614019) (lf 1008919572671742028) (lf 1614019) (lf 1614019)) (node (lf 7852630117) (lf 630578717038575624) (lf 7852630117) (lf 7852630117)) (node (lf 3490073) (lf 1098969576328790054) (lf 3490073) (lf 3490073)))) (node (node (node (lf 10000343173) (lf 3277139) (lf 7453367412465659838520) (lf 10000343173)) (node (lf 126455112851590) (lf 1008908577555300380) (lf 126455112851590) (lf 126455112851590)) (node (lf 1695823) (lf 12818907144) (lf 1695823) (lf 1695823)) (node (lf 1990771) (lf 76971182948364) (lf 1990771) (lf 1990771))) (node (node (lf 42333143965709) (lf 13087408144) (lf 945866977925791818) (lf 42333143965709)) (node (lf 1071961176664227982) (lf 11274911784) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134705007206597) (lf 129749620613156) (lf 134705007206597) (lf 134705007206597)) (node (lf 136905775554745) (lf 9932603412) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 46731190542357) (lf 1116971880478375952) (lf 46731190542357) (lf 46731190542357)) (node (lf 136901614182553) (lf 1008908577555447866) (lf 136901614182553) (lf 136901614182553)) (node (lf 138553499295962) (lf 1062957271447494724) (lf 138553499295962) (lf 138553499295962)) (node (lf 2023663) (lf 1044942872669356068) (lf 2023663) (lf 2023663))) (node (node (lf 85837127663780156267462668) (lf 9150341748868272947224) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12027664488512300269574) (lf 1135026961187029068) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7047274535) (lf 74772159692808) (lf 7047274535) (lf 7047274535)) (node (lf 3326245) (lf 990885382684540970) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11208417415) (lf 3375457) (lf 120958627840056) (lf 11208417415)) (node (lf 31338833158153) (lf 136347495530524) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535523155985) (lf 909832137485139980) (lf 44535523155985) (lf 44535523155985)) (node (lf 68727597867123) (lf 7231952416195958210572) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 13892722831) (lf 13087752250) (lf 15838576720) (lf 13892722831)) (node (lf 11289920813158002606098) (lf 95662612332590) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 999917328870719638) (lf 111057050353712) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16980599027) (lf 1098959680724140052) (lf 16980599027) (lf 16980599027))) (node (node (lf 10268893319) (lf 7822257235954015617040) (lf 10268893319) (lf 10268893319)) (node (lf 35738222026781) (lf 927847081589702720) (lf 35738222026781) (lf 35738222026781)) (node (lf 106390194929471084095471648) (lf 13556768842) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 17249018081) (lf 15838576676) (lf 17249018081) (lf 17249018081))) (node (node (lf 1826977) (lf 8265006119719660945432) (lf 1826977) (lf 1826977)) (node (lf 13289160840) (lf 9298140911126400680014) (lf 13289160840) (lf 13289160840)) (node (lf 1621353597059760168) (lf 882780298319101960) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3326259) (lf 491568) (lf 3326259) (lf 3326259)))) (node (node (node (lf 11342520455) (lf 3309929) (lf 990902974870536252) (lf 11342520455)) (node (lf 1400875) (lf 1135026961187029020) (lf 1400875) (lf 1400875)) (node (lf 133605092925651) (lf 909808494965243924) (lf 133605092925651) (lf 133605092925651)) (node (lf 16980582645) (lf 909804095912099852) (lf 16980582645) (lf 16980582645))) (node (node (lf 82208726765350394861289480) (lf 138551552344140) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 31339772796967) (lf 12482723894) (lf 31339772796967) (lf 31339772796967)) (node (lf 8191345281055680184474) (lf 909832140035276850) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 114852675792889672658288700) (lf 93463857414180) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 101715094462601) (lf 7896134284241535614992) (lf 101715094462601) (lf 101715094462601)) (node (lf 35738222010417) (lf 8043744292016778559552) (lf 35738222010417) (lf 35738222010417)) (node (lf 1892581) (lf 14764728412) (lf 1892581) (lf 1892581)) (node (lf 3211529) (lf 1044926379994873894) (lf 3211529) (lf 3211529))) (node (node (lf 6509830169) (lf 9150539907251877609496) (lf 6509830169) (lf 6509830169)) (node (lf 129207314800843) (lf 119861129461846) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449960491) (lf 990866690986704904) (lf 7449960491) (lf 7449960491)) (node (lf 3473729) (lf 13556596784) (lf 3473729) (lf 3473729)))))))
set_option maxRecDepth 524288 in
private def p33466 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x418c13184092046399402282210f7e1dec42190550b0a1604014840b09ce455483285950f6e1ee43b6876f10f2221c2ef85e30aea15dc2de85bf20923dd403180250236187c214905f09e2417423c86630c39408e21f826304421edc3b6883120aa10b4811514fa2d21ee28a5c175227f211c4588798a20715ec1d385d707cd408e07b84688f8312bc25484a31d76417c82e812b22a100a62bd8df322aa41942ca801f0152399401487c120860e5c811914b075a455c8a8905ea04715ec6f980a91cca00a42ca880f0eee1ef4791826304411f062bd8df30152399401480950b2a16cc791906304c608843dc876f0f0e41543b4c029085a03dc060457b8ed2410c2d98f2320c6408c3e08769208616cc831915520ca44fc320905d0af615e404a801f0b2a16142c183b1092e4154273841307f6440c30f47698ed2417c3e09157074e453c8af4769a2aa419489f857b0af21f0400f85950ed2413405491511cca4154213914f0752418c405881d8ede221c30f4769a2ca1f048aa9065227e190482e857b0af2025400f85950b0a160c8a58807101e1da43bb881d0f7a0fec2738497096e3aec01c915d1e45457e8aa85d70b6d44fe3e0913f20c616cc821915f22ae45b482f51578862105c8ab516d8b2a44fc831916d1e463f448ad87bd0eee203c2d99043072e1f0400f915520ca45c48269151075945c689f906322be16cc8219165881e41528a8c5850b06126c2519150a2bf44fc8a79062a2b70974110514f8b2a455483287c10b66410c8a5880f0eee1ef4791821522da457a89fd13f1e45452e1cb83ab075200d424d8e65014a452a89fc61922aa175c2ca82150b6e408c1cd85f907ae415482484130b7a187c88fc57d1106228c43650238f8241340548e6501663ecc2fd82150b2a453c3dc876f110e187c21690548f833c8c8ad8f230f823aec01b82150b2a088c3dc876f110e1edc3b68879227e410c2d9906322aa41942ca90350dee447a3e0d1650b0a45548328f23227e410c0208025023608542ca85811a1a343c09490230c8645c410f87b50f6e1da43b687d90fa20b841a191791f660a5c3e08f75056a45ec88d8e6522ef043406647c18b02455483291651e46161489f904300820094094902302360854321859522e2087c3da87690fb20b841a191791f660a5c15387c10b7e08bc0289176a2f70a9c7e882cf01f241528bccf23042a455483291650b0a44fc8218041004a04a481186430b2a16cc8319171043e1ed43b4812b20ba21b41ce85fb0afa16f48bbc3d72091087e10a821ea2e3456c791514d842a45328b0c5f90c3d44fe8b8915520ca16142c091610f6a1da441c9177007a00fc7328ebb083610c4257904d20be44fc2055177a2c21ef43bb880f1e4600ec1cb916522aa41942ca8585004a45cc75d84af075945d620d904ca2e71ef43bb880f072e455483285950256417425183aca2c3458479151719e4600ec1cb821522aa41942ca9171007e3aec8b99146a2e33c8c01d821522ca455483285950b0a00948b89173901e1ddc3de915ea2e30e5c8a383af1d76128c095905ca2df17ec30f516d8b663c8c01d9042a2cb015c7ba82170b2a3c8c1259165043d45ae4059169912e221a8b2c0571eea092c2ca9164a2cf1bdc33551658f6e1db443c80592092458e2de85dea2ab16c483191551e4616d48219161807616548ae515fa2b6088a8aec22122b709747e85159883210cc8abd04d015239928aac7bd0eee203c79185b5208600ec1cb85950756109482a5153842a08928a8d05d09e2125a8a7cf23229b00cc112514b872e451c75d801f0026343468783ab006a00bc7328df30146054c8a4c18102fa07ba8a3c5a5007212bc1d751458b22160c1da5143894e047c0a151418b4e089289fc4e709e2417489ec39d0c82047c23c513b828644e63dd879391161e4a89bc6bd0d861d2289ac1590d2605e435c91338f3e21a444f513186e6055c34a83130d721f844588898a25f1b8c280512d8a9e15b2895c0a90c1210242aa84590e621ce438b862aa24b0e8c89251298b9209bc312c05f047d188631285710c41449e2fc841d0c45449630a80b30811448e3768356a243164c31e864b0e9122162cb86f7059e1f443e9876d0ede221443d911f8c3a44762ba85dea237049c09281eea21b44343e051198c76115a88bc37b0c760afa88ac37b05791c762aa863b08b51c6e38d872d0e39444e2aa84569037217440d511191462072409c7691025443e00380010b7e08ba886c8a310ed20964468824a2030e7c88047c591461f12885c815103d442600380030bf60a123f4c77b0fd120fe3b9883ea20f16f41e051058eda21e23eec7730fb920563b68814a20720744518882a20316d426283b485730dec15c47db91461f023e3c7db112e1f1a87fc1ff0a8e118c037855f021243f6432878d911a1e3287dc16302ca00920aec15f02ba00921c9c377072543e6031823e914f1fac45888a687130dbc1c4407980f2020c012504f8e6a1cc414582bca08b43e4822841b209d43e620f8431207d43de00e858b0481088610a82209c631cd4396828f06b5235e47688d7058e22fa6d4c05b00be07ba6cfc045076936766cf8d9d005200b47184d9d9b3e36a40198d9c9b3f00ac01880371b3d3a5687b8e95086243ba87bc433085e3a4287ac205070d) (ReplayFast.packedGroup 6 0x155422c4491874a12421aec37906b90d5e1bc835686ab0de41aa4499874a1262249c3a5092513962a984e489c7154c27144e18aa61382827c0e1209d0f4e1d083d288130e8c204440b8746102a24bc3a5092d13762a984dc89bf154c26f438f86ee0e3a1c6c377071914162a885048a03154428044ff8aa213fa281c5510a05159e2a785668acb153c2b2456b8a9e15aa901c3a1240547761d291dca203011c8805219822e016c11e5217911e19a290ac1752427218c3cec89d0f390af611c823f0b9a0af2908d0f9047e17241f1520f8256446c8de9190909721a442547e3913a1f8a906c207022d482e3348ea7875a203c4494ea59d4a3a9a904c2090725481e3ca8892a40b16cc1da520380c6174c1e952018dca1b7c17551ff81ca038401243ad872e0eb200ec58b003a08f28fec5470eae15722b4c5370ad1396675a8fe1035e3962718c1a31c613e263ab851f027e47cc8c491f89dc33b8425384a31d913b8677084af215112561d284949d4b47f475284af1f1147f625384a31d4547ee0b08f90a3f307dc1af8199037542ae25390aa8f5b20143d651ed840a47b20cec19d0dba11c427651f78dca0d5a2b0c5470ac147d6431889b913a226a8f9c54703f2147c2ae49b7a3e247cc4dc831b136d47ce1938321151d47c6194831f064a2712875c5c90be542e602b8fa3807e024a4e7ceeb217212948754797872e00e40a087970759125632c8494937f273c4df4b0d961a232a7c8c5530d4a0f2c2714ea79d4e3e8c2528f90892b04d424a51efa3de2a0c28d8a5ea3df147c2948bc2a3db151c3ab855d22a20e22586c8ef06be2382558c3a30c2a164a54dc54f04161d6c2b4435986f20d624f1c20b0ad11f2e2fd809b0afa0a1443a87f70f95273e4e7832306322a6a4e7cab1063a2c324dfc9cf137e0c5c4f151eb8256125a8f4d1db23bd479e01f815323cb006c04951e39eb2127479e51e183460d6a8efc057047d47762a885530921476e2e885cd0e912d2e144835685bf086c16f4a6f94de2d2c1af8b7aa3b30e940958494a3af1b941ac43918eba0e428eac3a50929474e43f878190ba1e028e8c5c90475473e1bb820907210ace06982b286b70de41ad51cd86f21b941ad42bf86f60afa8e5c59b0bc1472610c809b0501471e15d91c38c7218d42c94e998432026c1434e839d06470c73c84191d31470e74191c3082e39f28e2c59b0759470e20e8e839d0a3a0c2178e729b4336846ed80f71c9d368607c80fb1b41470639b872d0da546fe5dd8bc90a1a2f028dec16109c142de20f841b216d46ee0eb81e1031146e610c80a1050d46de2d083ae901f217440751b583ae07840c75139823e00dc2539141227205023cac85d0f291e5e40887f70f2d43e62e990f8a36716ac2e49186a3630ddc3b18211072146be06e8114a35b1d741c951ab8ea20e1a8d4c20d0725469e3e287b4a34b04643c851a3a30e1d643a451a1874215542a983d2a307083c8c1519f8ec615b28cec6c10d921d228cdc0a105091f66145828d0815046645187d8822704640ed81128adb153c108856ca333081c85ec0df02213d0e7a185a70b4642f27a1cf410b3e3d0a778c25b049e3bc20c8cf0904923daa0c6c18d03b206428cbc13509310c461b98310a32b0894404502386de408a8c9c02f075546461d0805d01d20f4a8c7d09f085e436a8c6c0a9080d1f3645887cca317151c2af81b9231321843d2c8ab0f49461e37086df0b254616106918381ba045a8c0c60d0c7945fe0548408a2bf403c20c8ffc9d173a2c852915f21293a2e8bf841b08323a2a8bfd0c7086639fa8bec611080a1b9c2c9517b84923d52709ce071c3a1064709439586ee0e528bcc5ad0d8e17ca8b9c1cd020945c61d0820d022e017406f83d2a2db066c277515f8842106473a51198aaa03a488c515d8152102a22bc3a1057e115c03183d2a2b31b9c2418500a2af037408951558a8e0814811855f22a32004433c86910cd440e1068116a04708141c548f78086446c01248878aa20de437787488f831794365477f86460c7458042238b3a088a3bbc5c100a20f0a3b9c207031d1dbe057858b0b0e0a5c0cf80248dab092430ec2210bc701cc2bdc7b7044b22943bf40298b2a00a483085af1e46410c10a803b044a40d43de8777101e1eec3b988910f721dbc443802920c216bc82183971e4600ec2d690650b56418c2ca86f70af60ebc31187c10bf241322bdc02920c216b483285af208616ac83185950b0a160420c9159085e413482f87c10816459c278864120b900a62bd8df31e46098c2f18029209a165436a85b320c617e411087b90ede221c30e86d50b66418c8aa90650dee40d243cc20f0ef71d8c89646d58af637cc7918263042a178c2ca82230ef615ec6f990430bae45542db85e3005241341cd90650b2a1ef43bb880f07560eb420d8417093612bc25186d51cca417c75d905d008645cc26d8153031e082c31485428ef715ec6f9904322aa178c014904d073641942ca85850b061dec3de8777101e0eb424d84af09463aec82e917309291dee2bd8df31e46098c10a85e30b2a088a3b6c2150f6a088a36ac57b0bae0f8a368c6d50e5e1b422f1c02d1e4500a601485850b02178c1cb839d208641742d99063081613c482f9055085223da2f1c0290af637cc2ca85850b02440c82185b31e46)) (q (ReplayFast.packedGroup 6 0x9ea971c04524094b86376829106b54abe1bc92aea5bf00fc8d58024a5bb424475f84af20e14b6e8d58092a5b3078c08b52d78f3a1ff41c54f8187921152701ce031f02092479a52b583f204fc95a91f2a5ab43e41f25237840a48da969c0d902294b460d38358a2bf457c7f552cf841e1d6c89652cd878a0f726e7ce1b1b7e092c6e752cb827e06e2964c85110c14b1e1c481bd258b1eac40052c381aa0412960d27b07594afe0ed912ca57b4a44144839303ae076c94652bb8e72497a95cc27f250f066494352b782c2138a943c363250d46b610691aca56b484c0bd52b38d461d22958c63108894abe3748359255b194c3a452ab8bc24aa688287b6a54f1cc415f52a59002219c2b052a38dda0d6a950c6e30a661c6294fc28924be078c8e6529d83320d7c0de529b86ca1d441c4529983ea4a4c317c3630c5d4a5e06982c702094a561698310a52714943a7855ea5230a24396873106b64a3e0f1925ea51b497c945c73906b54a260cc92878db60d42942c75125070e24380928191221fea93fc561242605e293ec067044e09e293dc7bf102149e6299856a8107020c0658112a4ef0e1c9158178a4eb023c08952738dde1412938c20906720e52937c13f02e949b606580c9004949ae282850308fa150a934c15b09ad18be36d819906e214943a781f90a8e217c43087eb0f4a22441a8834f037606f438086ff220e026c2fd8643023a02fc30f88830f8a0464436828505be1a643178870a4cf010c06652638dd2498a932c0db022d498e0cf82e906b9498606e925f8512445292ec7a70f3a05d292dc701115b1eb4456525981be045a92bc15d031149560ed81e70311494e1e38592a4a3015c11e51c7a38e157a8b9d1730379493e91d8388a49b05640bc524b83c60442924c19b0a321b642775199811a4662923d21f229e188a922c1a70dde140a921c3c508a9490609f81baa47f0f1422c923d8e7e138a91dc78f100148e606e9114a31346240de52378eae0e2491ad1510abd48ce2128e52a46306f48c4855ea45f083c2b5522d841e44b2915c79f100148a60cd86d908e213b2913c63b22291ea608081bd0f1a1ea2912c83f10191dc64458770a42f20e490b520f8db213b2905c41b1e75471e380889110c1471640787b0a36f05640ba51ab80a601540f7519b8b8e464e2d585f2a317075443a517d8032024a8b6c5a52415456e2d590eaa2ab0f14271489d8db222728a0cf090b4a3c6289cc74f22631494910512b81c20ae23f8c7f110d5441e37f859f0e0143d62d5912aa16f0dec907445786f6115a3e5c2190f953bc61bd91c6969707e48c546d5805a1b520c8cef1032115763a9855c937f0dbc8aa49b7864244c22b4c54f0ad106762a4819c916f108485b48b5805e47121dac3a307690ace1ba82b291670dec5a548b1936e26fa457c36f235522ae10a913891530e5c8db48a5872e464a451c60323351f661d187d8913b15248b648978732441a446c037228121a62d3915284470854111485d874645f23e0c69f0f81215e2ce915a85b7086c16d421d842a08721c5c36f07150ac61ba82b085070864141428784320a1a142c21905090ff61cd83fc8abf151c2af43bd87320ef21e1c39907850c4e1b983128463085c118422f842e08ba1fcc39b07f10c3e1b9830e861b0dcc186428184320a02170c21b05c10b7610d82dc900b0dbc87a438786de0e1a1c2c36f07090e0e1b7838287570e5c1d543a9872e0ea21d7c397075d11de1ce8476877f0e641df43c187320f0223ac39d08e911ee1ce847a89df152427744458a9a1112401c80510051fc640287f08fcf20143f347a1900a1e820eac86903a91eae43487aa904f21a4413482d90d220b23fbc86910ad1e3e434878e8f3f21a43cf400f8fee003a3ebc7f70fad1efe3fb87be8f171fdc3c547838fee1e0a3efc7f70fbd1dd642e8774906b217441a478990ba1e22420c85d108120ae446882a909322744244891915622a2428c8ab10a1208e455882290e322c4438477991621de2427c8b1109d211e4588846905322c441447eb91621faa3f0c8b10fc1222e44588908feb222c3fa485b912e216a419c8971065208644b88208fa7225c3e94787912e1e1a418c8a510611f4645287d090db228c436476791461d9a41cc8a310711cae45b872a90eb22d4395487391661caa438c8af0e5515f6438857c90df21bc2be486d90da15f23d9c8750af91ec6439857c83ab1ecc0ea47af8f6207523bcc7af03a9003e3bc800e8eeb1dd400747718ee2003a3b5c76b001d1d9e3b3800ea447011c260921a869f0dc41a7435186e20d42276c54909d913562a584d489af152c26b44498a9a1122223c54d088d0fde1cd83f687f70e6c1fd43f587360fd223cc39d08f148862a3855c8ab3151c2ac455b8a8e156a902c39f240947f610291fca3ef0de48fb512f8aa244ba1c8c3770721278e2a789e29b3f0e7c6cf51bd8aa646f28ebc37923ad47ae1d291eaa0471d5c81151b98c0646e28d7c20d235d46361d1918ca32f19648cb515d874645728a3c397228d487e2d1914ca2ff0e8c8bf477787321dda8a2c045228945662a89158a2470de489142bb86f60aea160c37b0581116e2aa845aa43b0e8c6cf44fd8aa213f290dc39f076910361d1840c880f0e8c20344058746101222ac55508a9114e2aa845288b3) (q (ReplayFast.packedGroup 6 0x16542d785b50b660dec2bf823b0486090402b83790b02006414b858300360bac623804b1b06352c1bc837b052e3344657802d1b1e08642de8399273e088c3da93a1902621b444b86030bf610fc2048d66a73f190c6804c479896312461c8c47185a30bc61985fb073216f410a864310da4e763da821ea7234aa42ef4cff8bf621b24c2ccff130a331439a81dd187e4d5c02083db04da486c048912d27221a2c25f939d237e35f267fc98519fd4e4639a87430d960ddc6869397271f27c4667cccf16294cde3df82229ad7005490d4cff83ba019c0f581171ad633a407d897a999f0c641908b6a98d316241754985930a331240cc83f1031317e2ce92ab0445315e9cd8d4a98ab00b41114985930a35aa614c7350e860ddc6144c4d923a0c6c48f4c2986821a14365484190821ef24c2d39b06f21d1c0f5837b08b2261490d80110026005401380470082011411c82410486161c2c485e9052e10241758c29082a31f46a28ccf1876328467f83990432026c027811d0eea4d2a614cc69189a317462b8c5f1852314462a83990436047402780a104461dd63ba87bc930b4e6c1bc837b27224e3c99b9395273a26148e885c904de090400c801b0812163417582f8a73b1cf40f284b9097e140299bd3371afa10446ae539b86f64e662e9806304814cde9c7939103d21d0c1bd84bf09661384901898523a20f6c2e4826f0482012c6c78c3f19063434657816f266d261639a81dd225a4e443a186cb07ca4d5c047826d130a4e5e6868d8f0d5e360a9c7d3910e7a079491184bb0a024e546be842b08224e5c9c78c5ea72f10a42088d66a72b0dec20284070b0e4e4e00c8240a7231d1c0f5837b08b20f1c1e48240a71f10440f2873d0a0235749c6c60922b9453e2d19153229e449a9c5c0190199207640e87b8a71316bc9115387a582454a1dec5bd07794e16278915ca6fb16d49be53838fca1e7c0ba53818f76222c332537f8c9a1a3a9bec4bf1b3d4dee1bc9379826a196417553778c1218aa9bac5af1b3d4dce10e878701814dc60018005050e1f1c170536f97260c84585536d8b2e187a3c3c7870f714dae88983d2a6d316cc9ae43c38b7a013c1e153678122063a9b2c5bd23954d8e39a87430d9d4d868a9866926bf222c3dd535d8082486a9adc64d23d54d6639a87430d954d5e1bd935580ae08e29a9c3710db621c29a8c7e10ff14d3e24684e4a55b195c956534d8db61c02976c02523fe4bb29a5c03704394d2605f81f503794d1e88a82bf051a08d42c953458e5e138a9a1d12d03b6444a9a0c1e10a094ac606b92b0a67f05840c4533d8ea61ad299dc69302b2135a99cc20907194cde016825f0b4e4cd603a857b04414cce0d386ef0a014cc63af86cea65f036406d80248103020403b8024a64748ec1c5434f83321b6c1a752f784224bda990c50b07d6117486152898d36056c1894df7867637da3f6c20d01ba1fb49909114983b14940de4b2982b21a4c26a47ed841a3c9c8d680dd04fe4c8c1138c1d257a467c1c6832f182e30645408b53141a2ca41b192891d061f8c3f6532d8a5a496a810c2d30cba0bea60ed02103f24cac197820d1e4e307413f91af016e46b45098525257a1e3c4ea5021a6560cbc1068f27183a26c2717d0211c5e096c7b1532b841a0e32994c25f1e294c962d483ac9e4f0cc46fbc761072930766fb8c1d235e09fc05b92bd150e07fc793478f83320d8c3c7525b86c6496a793cb5906c63c9a3c7c78f25113c9e5438b590a4a4a240cc878e9bef0834992838c9b7336e46fb8f2704b63f526fbc26904c63c126dccddb1bee09746dc5325983a07fc10680dd2646089c13f831526524c9410680dd26460adc92f532983fe055c74187e50f3e05e40339184a64b4c9451a836315fd4c963a78a3515fe149494487f1244130769928c1ca64f158474187e78fce21aa992c20d0e960e4a60ec20d01ba4c8c1138c1ca6470afc990c73107254c7e0cf931d85c60d6260ed27f01ba08341c98731057e43e49868761235a307498e8bc908ba2f9a98ec1ff0ac2218c3f18e83165d49fe106927e91ef029c47b518983f2066c2879189244149fe196838c9d2b0c8493f4e838642055c34a8312916f3a0c45b8e95212d4c6e0ff8178a6331a4c35a527f82ae49fa097c133025e07ba98bc15924fd4c565528add2512288a53fc5210a46142c53f531382920092988c5210a46146c538527f8ea62f8e0ff927e96a31b6c36c8b50930b2f8c4ce845d13092f8e231845f17c51ebe3d78c16a61f305c4cf846117c94c3631d80e908b14be61eb83d504f145ce0ad92f88f5f2f1c22e8be48f4f267c60b8463178d1e3e3f781bc836f07d43c787ab22e5053605f81f508c64a4c87e8104828f051c0a6802481e311f427040ef83320dc40fa80f1036e03bc07a87af0f3a05c2078c7a70f461e743bc80f102e14c2e0268230a5f718ec97d53098db21c02983c179260b1e7c3f2525da4ba0702981c7ef03754c069808a830a5a2f0a980c5250a42297a8e3c74f238d4bfe8ff82bea5fb0e941d184fea5f703a415f52f98d360c4297bc7630ad54bd639687310a06078c88952f3915a06f23f7c7ab0fdd496e0cc86db24b606f2978c06f25694bbe45686fea5db0a2c88a52eb82c24552974c1e30a054b9e144922781d2489a972c78b102109ee03382270bae) (ReplayFast.packedGroup 6 0x7741bb810f186625b203ac5a906f6474412182210f7a203c3c0837b0b92090402591d1048631b403a837b23a209c461f4c6d82d20dec2e48241003600441d6849b02a531462c68296912f186c44b8d30986f047c61b489786f6474413885c90482012c1218caf1906225c0b78c3e986f0de49bd82eb0c9e35ea44bc03b0b523142437c61b06f617241208019009600448e8824304e24e6c44b8c370b4a31dc64f8c2d18da00bc0b784af10de46541d64c7798ee30fc0b78c8298ef169401d8c5184421ef43c08075187d30de64d8c3719ba31dc2d3802d02de08843de878100e203b407a80cd18b1225e44b8d309867324407a8c50912f16941bd85c90482006c00c804b00224744121826f04e2225c61980cd01da30fc61ac02f186930ce2d28c33192230b4628802f01ea30d61d6919500e530ce2d28c2f807633ea454c2a50536182c14b4897893607a40ee87b1831e054a30dc37b23a209bc68645dd90361ec21f6c7c5050d0b5e4c282d707da16742cd8c9a87db34ec2d48cba85af360c6628caf05ae1aa41f688a90c3622a41bd803b04421edc88285dd00ce225c2dc827d047517769d985dc916b161c31548a984860984131935718690fb666286a906f60fb419a823b0b7222a444b8263187d225e01d8896915333141f68985186e098c30d489784421edc88291ca85af331465782d711520e5c01d889704421ef43db880f220a30bc45a849b095e128c61985df27360dec2dc85bd0476090463d833318d3004400d8152986719749cd8c330b7a35249bd82f6986719749cb91ca985f19741bd8c3f00ae0fb412085890f2d225e01d8397042a0de41bd824304c608e411d935718d24ecc00c858718660a5c3218c2f22a61ed4409886d0c06225a3cbc2fd1a220bda16bccaf05ae126c3cb8c4b80764e1a622c8110f7e454a3cbc985198a186c121826326ae30da30dccc52736261469085bd1b350b5e6628985195e0b5c3cb861b110230ae3df821e8f2f0dec1bb824304c2098c11d935718d230d4625857f0b1230dc61982f306821a3c61581690e22047462284ab0f2d186e30d88a8987716c4347858d0c5522a64c28d308c3733144c28caf05ae4e6c01d82210f7a1eec40787f5075a0eac8b18d550c3633344548c7b05e230ec67e8d171aa20d14294852706d122a62d884a5095635246a8864d115134461bc8d0382520baa653d13302e9317637c866a98af0c5c5904c498c1245fa61dc5b106f60bcc388868f0b1208ec120805704f930e62d888a98e221a3a437c04f00e9186e14c93a518ba106c6a243ed84da4d5a16bc2d727360fb46908d3b193616f430d8c3704c600b49d0461ba73634842de935704da090c68386af2556087a1f6c2d70c36315c6c1886f197a00ec1f68c4926ae09b41218d1104421abc3db910526c90fb601d85bd0c86086c1cb804f04c64e9c99b881310da0eb41d583c10952128c21f83ed1b2a35e46b384f1272921be6c18caf0c860de41bd8c390486098c11c823b26ae21bc00c85870bf60a5c617461b85ae186c65d8d0300764dec6348d770486350230dc397273630ec64f8cfd1aa6085401d937b18d235241218641094608843da87bd0f76203c44588b5115219ac9d9861b10d930ee61d937b18d2090c6538cbd1af200ec6a0c4a319f74b041104ca798d2090c9bd85bd072e0de41bd8c39194e19042518cfb0482161c2c482eb003e04a414b8c6d191e00e410c85fb238a0eb267dc39706f20dec02580190036015c1758c2d0b1a22d414b8807191e08646a54c6986f20dec11c823b003631a261cc03b27550b5e9cd837906f60b5c61c8c3b19f6006c02b82eb0b12193c11d8d411aaa312c6608243005e4eaa67dcc3b06f608e412082430b7233ec64d8d9ba722087a67dc37906f609042c482eb025216e411c824326f630f46538c6d094a00e41d68c89a73e202261ec03b274130ee9cd837b19f633f4649803b187608e4121822304864ea261dc03b00ae30cc13193aa987334ec65d8d9b1a0600ec9bd82f11aee3224252938685af0b5c6c142d9814e0a5a16bc2d705b234c46c4803b27664ec461d93a5187217ec61e8c2e98734ec461d886f0c8e30e261dc03b276630ec61ed35704864e8261cc03b06f630e4121823904764d5c44b80190b0e30f4409840b100e13c41d5842f188930e601d93b3274121be9d8803b072e4ecc10d886f0f6620543df88970486088a44bd39b06f608e411d9357009600642c38c391876102421f8896a7674e6c1bd85b90b7a090402b8c38a76310649d6c03b22a62bf63de880f07550b6616b939b06f6326c6168c9f198232f49ab80570b7a090c12085890bbe21dc43d916905b2328420c916085b30e5c10d93a5191e17ec43682d90c3d0b5e10d939b06f20dec9d6824304c608e411d8c9b193e330465e804b0032161c2c485b9072e00bc14b8c8f0bf60b5c6508409087e225c4098815100e21bc45282d98c8e4ec465342d78bf60e5c10d8379083202841d5880710da1d9c16c82d715f94eb662b93ad195d4ec61bd842f086632d462884b509e202a424b840b00364ebe2c38240a66f00b499b53ad805a4eae11193a98b7a4e429d3c02d0f6a088a9d2c37906f64e8e30a80b3052d4e869c88220a73f44142ef5337a66e20426a5c5bd07324e82623c4130c3d2616662939b130a)))) (q (q (ReplayFast.packedGroup 6 0x25e62a785510f7245a431186f10a791d0625b90f68d5b08143ab838b22a247f2141cd351ac2364c6ba84a3075d088e97283aa835b12fc8a14111990e0a0c6c082231ac204448d287330e821b2c20f85511aea13a45de41119b020a0c1118d61083e46946c385530aa22fd46c986ad1aea13a465581ad02222ec44bc8560822315442aa8b9d088204446a749798aa206b418a886310d61e744018979236e27aa4bcc551035a0c540c18a59188606d41c38b650672329455d41ad835a2962088c0b703da077c2a883d7188635bc08880f712f132ae2a7855117712fd66c986af1a1d11ce3cc8178877311cc1dc876697e3154c2aa85bf0b7a330c9018d24844734d43a082830e661b2c6c08d870b3600d42188bf5229e20443c587bf1b262fc43578d0f195632cc12582229957358404e80350aa61554664920307c6060c13690b901da0302652c26919d932762a985551992480c6a74bf58952364a5f8cd93006a166c2a785510952453c406888b193a131c5f88bf50a1a19b264ec4a90b36154c2a8812b093218fc3344c95808e4812141c283190e44046c08c950e7632746528caa98e3153c2a8851318e132ae8858d74994b12746a44c9d883e442c39d854f0aa234b42748d491772147c52c4c95a216356c6b28d2b086212742a7855117522eac2878a5498e3147c5dc42838506321a262c59d22990a0e25e84c50936361c6388c9d197232ac652859b006a453c274880710720a0c1788c9498e3361c24d84c51a6a00cc2ce8c71229e3602638c59d18e14aae2a885552319450e2a785510a75014602885c107812f4e3208bd322854a0e0ff924b8ea64884903d1f50d7147ae0ac81ff0e9e485491051dd865244d229cc73b0e66153c2a887150a7135ae24991dd0b0635aa8e9c4b92215472e388854f0aa2130c29c51c58b66488a1d7c41b075d469625d90f698e349ec63851978b1a12628cac5510aaa02cc30a840ca2cf11744f7516391361ae237ed2810df9453e21883ae97a7481c335497f8a9e154c2aa8bd3132225dc22e897e97a7154c2aa8bd308c2118c5cd4bd38a9e154c2aa8bd308be2eca89dd2810dfd21f6445887ca1ef154c2a890f6a21719348ee50f78256124a6d2c3a5232d36562a885551af7182420247038e9e1c0a6bcc6ef034e0d6a4e9c36506c6274a6bbc7510db24a0a6b3c5210d6a47d4910433d84120cf41ca4d558a8e1474331855d23ea1ad20a0c11d0c8605048d282e09aa7075c9254d5180a208ba6a5c5f910391e460a1847910721e426a4c46f0a0e13f4274841f175135162748ba89a8306bc89d91529a7718242044d27842a2232690c6150815345e95482209a2b1efc90f4d13885a187a683c755231531561318c54988f17e46234cfd8b7a013c1e04cfb8dca1c5267cc5bf261533763448714999b0f4c02c83e6999700cc0168da499270a3c0d183548fbb048c1708c9322a500363ee8573043e1ed43e2811900191f7616e93710fba1eec10e4cc5806e0d1408e82870f921f143ee87b505c215cc8a942db89e247aa006c2dd05b615e40068286998332d435a4cbd8b5200ec24d93869937169c321822105be324e08c87b49917007c14b4c7d83ee4b1a622cc45075d31de2d48c4a8507048c1414c738b5231c601d91528507191c23c42819a36318c65782cb1a62340401d85a922a61ee48b487b502321f1465e828118e24e9463b8c9b18fa322c2fa8c9285030d146398283050215e400682e098e731cc03a4cbd807616a48a987b502321f1403a811d197a0d14170857905060aa46744cbd807616a48a987b922d233449d28c77193617d46c48c931ab931ce1548c7299771d5435a838b196b200c4504ca185c21f7c3d94c9f8eaa0e2a647c619053931662c0858d0d1d0b2e65782cb0b5234c260fc015003e0332165c2cb1906307c698937b18b212946b84c5980ea00ec64f4c37823630da60fcd310596323c60f8c831a1a4dec177803b1b1e309c6b8809f0441307e03a824518e601d41228c1f19ee0bbc66c4c1f80ea091401d937b22a6339460f809f8c82129c08f839d00ea085c1b687b50f7a1eec41c8795111611dc23c9143028219a4335869302b21b6428c819b03e61d3435c9135113e01343fb81d50ece027c2774783894e19048b342cb80ea34442c682ed0f0631646838043048e087c3da87b90f8a1f4c64d8ccb1a2a01d465080ed19ba0aa41bf82ca9943337464d8ccb00ea085c15488a31a4e326605480cc8f070bb4178937b05a632643c1803b258221a23c1c03b00ea1e0c64fc24719f5326e1bc837b05b132666c784a31ae1324e20c861e991f01d4125821f0f6e441403a8c7b8b7e092c2ef4c7786f20dec30582d898db007c1754afd903a087a4c2c07323a6177a44bd10b07f121be37d914e8f07344c1788cf88f030de41bd88a885af2bf41104075998a0dec4c282d723a209c430d886f112e34c403a803b005e30b203ac37b0b92090400c801123a209c403a8c91198232641bf87810f061ec607680cc8f070dec8e882710b92090464c82f1192630b4025824306f20ddc039878310221ec459888a5068a1684647829919791ec60ee837b23a209c42d685c90482006c008826f03d231b426187b098db0dec87b873d03ca32d42178417197a32849c686090a0230ce32685928f0332441bf8c2d03d6) (ReplayFast.packedGroup 6 0x9f2a21c5210ab15086271942109b951067cb82a91f7950f628281e109c950d60ff8157286922b645681ba9bab16c43654ca184ba09146ea422d8dae08b46505251a87a4942063c1f9018d50fe12d8f5ca4a33d4c1228f9aa433494490c543d84ba09447794ef984d2093c12d8ef8a87704fc0df5439994e1ad2a1bc7530ac150d690a855a987b16fc61e540b811a502aa19c15b09a950c60ab879d113605e413493b8a85f49f474a4a9582b22a52a16c1ff03f62512a15c75315b51c0e44887029aa3016422a47778eee3542a14c1d70a014f260cf93c906b1509e1938319165944fe89f8178a84b14941b293c2a8470c6c9dc542182c6125a706cf3f04b6383270dce1b04d209746df476b82ae4ca2112c073044a1daaa0fc50309fa06848ea4e1b9ea6096c70d52358eae48d4402541d8ea64c9aa0dc5b127794c9e0ff9326a833055c0ba53f7a7ee1e62a0bc5330a05505609c82d305f5504e1968394a823446c0b3540f8d2a0c8435c540d87621a342db540b81be4832a04c3c50c79501e09881eea80b44cc0bc50698df61bdc8345403834e067c24b540185063ea29ffc75327fb05e489986b4a60f055c98353fb865a46c2884c03b044122262fd88890c3d0b5e01d82d69113220c44487c50f7e4424110539d8f8a4e7287ed0fd020135462e08d50a7f3076489653f78fc20c4a9fac7d10f6e0882984c1f719bb0d944574851a1e63a4c21990b0838b21443fd41c38066030c3c382208383066c9799308837f06fc0e181c082f71ce43988cdc82ef05ec0e28176a7e7072c0dd53f1a406464415c53ef97f22de418d8b1ea7db0c7c58553eb955e0c6c54c53e984ce093477c52778eaa49da9f0cac527c22b529f3c9bd155e4f9618c8a98a7c72da45c6845d16e54f8622e8abe9b8b018c11e4db59b6a09446e253df9b82093c77a53c781c24f1a886d10d0bbd4d463aa81fd26a14f764c1899b08ba25ea9edcb7308c22e329ecc1fd22c54efe39c8731277d4f5e34a8d54a2c70e1c8b187fca7ab1cc439f86d2a7a703e472053d19eba094477a53cf8ea607fc2b0481ba1f20f7a3e1c15717c51dde3e1881b0eed4f36105912ca6a33a0c9a88386a79703ec61a527783fa49da9e4c12d03dd4f1e05382b8a78308149e0514ba296135a9e2c1e7021d4f0e8fe915110094f063ab92a510094efe29b8712872b08341ca525d83e649729dec7310e7e1b2a9ddd2070ac1031e0638560a7731a5435c40c790c61a548b140c3818e000c06153b781ba0ae29dac425085a38ea9d9cf3b086638fa9b6c57526d94ec62df85df10ee21fc3ed880f221e0eaa644cc8907554eae2c1857f047e006c1754457a322115a4bcc39d12f12f4e2538bd295fb168c57e47dd8c8e1f726a5c4131a954d1e8e19346a66f1a8c99b474181361d026a0c0331a8135563a68d549a27165c6894c1d83f230728f4d35723d14b1e2e192c6988b16a462253a9806608821d7c035075d453e01a914e988f165c623529784024a5a914c513245115762a3855ca74f1d4c4db539f8b524e7a638c52918e133e612b8cf8999700ec665534f8d464d3a1a7c363069d4a6e0fb929aa52707e494948a38432228a402c75710094d6e25e935aa4131d74904539f80760eaa9cbc1d703c604529cac59b11494e462d484ab18890ee625383b8a70f36e49b8c25904ce37129b2c4f108154cde2c890fb004a0f3427153358b8617143a453298d2a0c42985c2891af14b9605380a322294b1e30285ab0b25017602e81eea583099413593288893035c3188448a53b4a746d3cda701ee03ec72b4da79b4e03e46f2529da012481670b80f51d0d474e19a823a845f16fc1174c3180ea09241228c30a397155406f81eea36f07f40ba485b83ee08040fe891a907b216c41e4a0f840a07f45074c078a8e152c60351a78a3e3b9a8d2c6330b25453639c9112937f1d5c4df51438c9e1a3a622c03b1889442e3ac86ca867b1d8419e50f7841e04526b5c6850da1359619b818a9ab707e40dd4d4983ee4a72696c31b0632283a67fc753263129ce209844117411e162a985511b0212cc6b543b9806e2f4a088cc9d073215442aa85d71a5a474c67f8c671aea044401881ad1b0206c45398d451ac246542038d9519aa02546c68219086a031452c8a5307721e126a2c4e9083e2962539c54f0aa6154452b8a730a1629d267fcd2d23a635d49be8d81255635842748c9d0aa215546b7844119fd350e8c68d60881b17d42fc840d1ac134b664e83b70bae0f72695c847113134965e88bf308c2262a67fc411173914e69718538911b085444691a7114533d640d87bc99c316d46cf4cc98b3a097468b8bf499874d7c110476d842a328443680050ed932e613691de9957127420b8d44994b013499a4bf58b3a09742ef440d8aa21554054840c957708642cb8cfe92f3048c3238ca08e8306d4062472b8f5a1caa36ac86d098b16fc2de8c9c8507013436a4111822236540889195016e0a7a088cd870a9e15440888c871966167401984c510ae14ec3de880f0e8213042618282898b04446438cb3098a00cc6c3859d042a338467a921f084217e43a08979093613042618aba898b00cc6c3859d17ea20443df84c497eb47143a091cb0505215e019885680a311040284bf182320b7255dc39b0f6a1ef440783af1a5a350c5f8864110d9)) (q (ReplayFast.packedGroup 6 0x2be2063d20504de09cc18a85d70ee6090ca898339141a2844063891d29c2249c07d8dd11bb20aa44e1491da802249c07d84632a0d031e3a980c704061584431889b27722732063c7531236031c48e5513a40a1dcca88c3332a17278449382c7138551be39f946f2349542684f90df2a165422a87c12f09c1543684f90df2a171064860520584e64812a70c04529bf029c066543d8256131a902c773287a0cb418a826f2409535e09f898aa40b1dcc46b85ef02d2084ca6082430e8e1ce43a2829d0c1e029ca6a863d0b260b9496894d703c2078c0cf94a5004a23dc02282fb0816537c33b86790c9a14fc90280fb298548162f7829d2982183c2c9920529c152961e48064a40b0a740b482130e8e1d149c587a711ee0bec33b8679294a24f44cd897b13420d94a554da79b4e4812a83ce0b2a0e3702a84d09f21be3d3ca83c5a105ad54167a794411f7a430476c888d21c150f6a67938b80224e2aa00ce2901f65002a03c7390e7e50f29e8c10b280e49b257ec5f915f926964d4831b13494f2615280c9021a042c9e448c191860c6c46048ef80664f4246dc8ef0632236a3b9c08f0ee5540e1a48870aa0316c431554078e8e1d140969406816b0a3c05a54ff815e53529ffc1ff27fd53ee01d80371d914f269e48078a99b1d541c3547d874251f29e4c7470e721d1414e93c929a91dcea668605298218f4a53820f29161cfc8aa94a725b2533408980c9010618143b990f507420f2422594cf0bde18aca7c94fb29fe18142f7862b0e721cc4a8087170cee4692a80c6050c561ce439f87110cb64692a7fc7390e6253f438b868b0cee1242a7ec7110a7612dc17d54fb87423694a6c8025293e4b1aa7cc7390a0a140ca7a84950e220beca7bc12b02a543d606f860528fa43d422a54f58e721cc429a94f38d161c5a87ad38d07be0f942d9921b0c5614d434590f4861b055c18654f18b960f4aa73d4e70a0953be20782d6a8fb0e8ca3e94ed81be1152a75c7530eaa2e32a26c693289a2ca2a74c5a9050552965ca8a4d161652945bc51638eaa458aa73c503090a150aa71c0db00c9535e39c835929a95336a71811325b2172ca6683a107920324a6b926ca8033d7c85985a928015396039802d00563a82a71d4e307c91876016861ca9c71dcc398941329c6509e9b78a11139a0c6c4f0536fa84e4dbaa71c7310e8e1d1439c933529c653329ecc75527b1538e07681130bde020c1ef921b073e522c31980df08aa4574a7194b5294e09d48d2926d0906527e173949ea9c7090c025806504de3c8c6f985e3805a178c10e54e19c2e437c7a790550b460a0c1378f96a99b533431e54df9b8238547148e0b0b465312a6ec05f2969536e24084e0a9b309d403194b4a80338a4a008f5ea9af1ce414e931d29a92c96349869516493f0610281f903fe26a27d2cfc105523e92a6ac60f052d534e21282d6a9a3133429d53c583b24f12a67d4b504f15336307829ca9972e545268363166d53260fb81fd13613b767698edd08323b12a63ca510a1e2e2aa62c41905ad522e0ec948a9497277c0f98a4aa963193ca5854c3a182427c86a8cab21b51dce1998772a983170c2e68278a3131d5c9e191890a0e148c2818bbca97f14b428c8bb8a8fb162ca3e54b58e8e1ce43a28731296952f63068408a9771d1c3a294b9814a028c0f754b78a462adaa5ad1db0481061e0ae818700491dce90681e70ee54b660eb92d8a9670e941cf84c6a963516c26654af803e054aa56c321294952ae1938523278551de09f852b0e9e51daa44c1d9291152a619393f2914f229c9a654a781be023c08b525d827e14a492e4ca7994e1ae25b2c51916c9015602a8166a94b1d340f9813f2947198ca4854a18a9a4d4aa4fc1d903ae1ce439f865b05e604daa4ec6770cb5236623c88390ef909ee190827a9187230c19088d8a40f50dc3499206999b33341ee549b9e9e09147cb5499866246c2416c82d100152060489480a92f0cbc8d84187828a061aa4ac4890cb551ae12d8dd0996b07dc1b288af196a51aaa49c5890b1a18f2994c1f326520e1a9f9c13f03fa0d9429588af26531ff4400879d0f564fca116c69502ae0dd43a681f30fc21de44388e8326520654116549182ae1a54a1c548f83b21382a46c53522b14b4617292d0a917079c08b548983ce045213dc1ff286e47d413d43c398aa33d41e1427b8ea609eaa43c1d7072552163a9948382ae4852a40c33328bd51fe33f86cea8fb163c31e4979843625e2a3dd213244151e60ff8d5487c3172c1f053bf8d164efaa3bc1f32442218c430879d0f4a4fce9f98174a8eb1ce43988714a8e7183c2c954718b8617ca981c52b069f0d3c1b18199260551be1e29446a34b18dc8d2546d85ca0d62a35c74d0cc61ad2a34c7470e8a446c0a954679cf645fc84c5465811e460aa31d063208610cc73254618086054aa2fc14f031951761d283a109b9516e1d286590b2548f60ec923ca8b31cc439f94578be21b4a13dd3271d2a09ec9dc5455865a0e3aa25c69b02b61ce439f88490fc6512aa29c1ff286e50c4431521583fe04fc90a91f2a8a34184a27c25d1e45513642388990d714f462d182208d774f4412e86baa89713548b9846f1f4f0b4c32d46bb848a3e9a35bc6bb0e3e1adaa24c6930d71511e23f84dca70f4e1c1328db8a8871d3ca2154458666) (q (ReplayFast.packedGroup 6 0x5d43cc879b0fc21e943b592cb05a648160c9819906b22cda57ac1fb02ae0c8439c873115ce28ac5758aef0eaa02fc294813f236e52443cd865d0f4a1c5c965853315e9260e063884d0ee6467c48e950b15e225840fd944122c60b1c526898316d1458e5738a2b06ca25424c1c0bf1d0d25863b9893d109a467c4b6950b125a247489a8af102ae0c8439c895106ca0d7c4d0896129c2262c09f91b729221e643cf865d0fc2227c3b58e8328460b4c11385d71305254634a832122c6175c4a8498385f60d6413c803f024e054a4a8c15706422542426c73128aa48149df8315018e0a943b9891d06ba542c57893270f420d7446b896d109a24f4314897b295611741af898312c22d948d25205818e0a9430287730e62175c2e185ab28aa247446b835d2a163f043a9859315e20c840ab93b9113e2264433879f0fc250dc98d81750ed603ec09c82d3109a342e33b82fa95e32bc44ab4b658e721cc433b87170e7e4b4417294fd0cb5254e17382fa926300f406647a996ca2db23bbc36106ca24c2063d2050ee61cc40639271279a0d72322c45f17c1031e39894550e621dcc9028d0b018e19143b987311a161ddc06387a92a1607ec05b938b24fa533c4a9803d172a2934066874d0152028c59b8b6908be14b45b9925b08aa109420983d7212d1dde3b989a12a161cc468580c7016e1ddc93ed38b0e72533c01e80cd014e02941ad4777925a25b4193893d12f61ddc4b047a9818e1ea493bc333277d25469a8927d24ed1ea690280c70ee61cc468587a90c8b02dc39c873128aa0d74a85938b183e533c033803d019a254405480a5282e1914578494992922de2322c157064207eca70864502f21d543cd8a4d17122da45bc87a50336145c96549518e625154a85892d226a4e2c60f94cf00ce00f44a8864512ad538639c87310a6e53ca322c1570c8a05e2496c1fd03e624ca322c6950e721cc43cc879f0fc2227c3b586b505a6197438b864505f51ea639887731a16031c3d4892ca8832e541638afa8f531cc4a2a87a92a1525261638aee8f5307ec3989455016e1ce49c594cf00ce00f406680a7014a0d6c4a98b95149a2cdc5b494cb15ce066429680d30f5124b6496873128a924b63b980c7271652d4a67803d019a029c8409441125a2522a6ec6050c55535e1019436a99314345245473a9760332a26c2f505ee19e40a95205a40a031c9dd52058e625154902542f8c0a50063148592a40b481406393bf84fa09dc02b94b4a40b4efc3b980c7240a542c57887a1264d2bc65788b0aa77f1dcc0639205062a542c3a9895702ae07fc9c594cf00ce24f44bd931b0a4651ea993c753285e4c9a9ddc0912889481e282853aa1fb43f42af52058ee61cc4685d455123931363a9920682ab04d424b40c78e6251540638155012209d43b985c3271609024acd4df0539254e0fd82c7064e2bec5158aeb15c61dde1b2852d1a920dd696294cc82ab1dcca85891d11ae17bc1ba80c70b86175c3bb912102aa254c9b785c322422e543a681fb15ce2c2c9028a4c92a70b1c1938ae115f628ac34a836527b105564b6950b0bde235c0aa87778bde170c39c87310c0a18ac9c58c1f258e090433b827505fa1c5c01e86458a6e054a0aac8d70b86175c89089a103fa25444ab8155127913ae2318b6886eb13ac3b9950b123a031c9b7950b06ba175c1ba864504863c8c3bb90430b520b5c23190548eef1cfc1ed83d504ea537427144eb8ee62474063950b06ba17bc2e185d70486254c14c86050c7a2544316873f1a1613ac4c98fb322aa0f14a6e90491eea0aa43bb4953aa16254446b85c322422132494c929189a2546193832112a524a64b7892906322562496c92d06ca254289ac75512d944863a387390e8a1cc439f829d0e2a19dc8d2860f22412136426896c95e30b1c57049998e9a2e52426c9a1284a24f23d0c46309af2bac1638b68818f0cb4063826f04e60c542e185d70ee61cc439f88d7123a2bc42d582990c0a18f4896856503e2076410591552a1618ac96387110a6614dc8a2938d07be0edc4cc86450d26056426b884d0f4205d40bc813901f654124ccc96d1316264c4cc875508e2513257ac19b15e92bc60638af10ee6247446b83150b86175c39c87310666542c0fd9135058e293458585ef240a1d345ca8715053a19dca39520582ae170c2eb8739277226dc44f889905521e7c3f087eb02ea1dac09c813f05a62de49df8b95250e2cdc1ab82fb0c1e19e42c9513583f61dcc48e8ae715c228ac3aa869502ae508c8b1889f06ca1e7c57d8175277e04fc5774af18ee654443b9891d018e175c0b4831512da255c49e94c90eaa1a540ab942322c6227c1b2879f134205d49df94d682ab1a541b29162818f0cb40638773123a05541ae48d98c8a264a0aac31504860554a88435da40a266a0aac8d70b86181431e85ab0bae1cfc3a9835d06ea19141e284e302aa23641638a4d242a51bc5bc48d9945651bc90a8aee8c8b2bc41638b8286eb1d4c0ff91350d2603ec9dd435d83fe170c302863d053216ac2eb87390c5a1cfc4a6837509d6264c1e284e309ba0784a2d835d12da255c49e89610d2a0d7c8b144eb8ea607fc2a391350d260564a2686b9113e2264433884b0f3e21c491084d702ea13ac32284a1009e04e408f88d929c948165c682c715ed24764cf8b93058e) (ReplayFast.packedGroup 6 0x22c37887470e8a17346f0839f25c64714a17896f093648b429a82fd0c7e2d9400d80db00be4e340d481ef0476081c15383410d5236ac7868efb1e32228c333888b0f9136ae6d5802d1bda169c80d4deda2a61ed43dd87c5111619a480288a31f613786045881a9baf51c41f34dab9bda375c6f0888d1b55504e2e6823e9ec716842cd8f62a81316742d185a921753e562078f94a433045c06e9218847b173411e54059eaa10647a35141807616fc711c24b18bd38463a392d92916045c8e580dd28fa382630294930c7a4b1c1f04db3a282169c2d48ff69b5f18a40bd4dad9c1236b46d784a31b65382670484af094a388a704ce11094e38229e4cfef203612bc75953bf808637a625b94f69b6f37a41308db69eff19043354dc99efe38046dd824b1b913dfe7bf8f3304ae3bba7bfc24904c63dfa9cecde51ede092478853739bca405c12b8f6ea64f2b549e19301954a0d7c51152cb8b3a098c30e52b9826a0bea952c40f1e1949f66f28f1104c6405a93bcdf31e4609247ba5271a7d62b6a551caad14420d7c5514f9b8c664574a764dcf9f36373a920cf7520c2095c6f952078cfe442a7cdcf9b04ae098c7794f9b9ea609247cd49c9863627228fbc7310e7e51fa8d3cea102de3c8a8c0c44b23013db6027804d1ed9055632c8154a243026c9b94ee3806e36b246dc5a11e85022e398808b0e723b8c31a863b054a236c38a871922fe0e94345808f23064b649034fc1882610947f44ee39dc6022ca3e93c894970284662499d933a292a771c08b28fa05eca6091209753143c5d44d2d86422c0a4d2c321292124164d2890494973f0452549cb8b460a0a4d2c3271349258e6968963064e272a765cee309463b2a5aec19b0a1e356a3b9c7390e7e5272045cb5d01ba1dcc045920c8ee72d743b9808f22ad2d4e1af8b52918b395c7f78fff1e22106c461c5a905ad230618d8327138d1dce5ae863b0c720a9c39894130c0a090c076917f011e519406580c905324edc119896f141e17c413788c10ee623147e848c1873e23048268f2320863ecc45185a927392306460832711850c3e34a830ea31319fc17e4caba02a3fbc7ff8cab202543d69529022a0ff3f4480b86af20353526094815296bb51f43028083011e522c08994c1019218f406f8b5d1a92536487a4d4984de306ea52896e96bb181404794c10c7a533c1e483e496b304fc8d3472383e64b2a1a8c72306a12c3684886af21192a2e51b917314f12a1e5438423082241b2543d07f081e41ca541c7470e8a49b408693d122360bea507c3a1073e0f8a4d9c3a1073e0f7a4d1c28b01920a7a4cecfc103fa07dc4d74917826a1332485c1e7057122b614482e523ed13b636c819b0a3213b2380c8ad0e01241651b8319136523f6144829c8ee71dcc5c948e18c72236c33b942e900b023c13a4773933e20143b948cb856e09d2402c0c701ba18ec31c863511962014041808f02264b64064917f11c20a6415c823312de23f448b845d1209238639c87310e2a1c6446d868b074a481a465c0c701ba18e418a88c511b650bc33b82f705ce232c15c829b046649b2465c2b7051601e413a4805982e031c06e8a0f0c7618e439c8757100a0a7415c829b0c3208cc05b80cb0192242c4b788cb11c22c3454188fc92df1ce439f8025285e19dc17382fb122704ac32d490b92de35e4012891311fa241428583eb0abe10f4411886091b71ce4398871502f619dc8e14805818e0a243ab8a0f0c721ce439888db100a2004433855f0a0e47bc38c87170cee1a2c485942e91b72a1c1af8b588fe34a4c3f892868ee7267c3b98b93018e18ec39c808f29ba16142d5827904fa0adc1198315053602dc936896f22c6236a4b7c19f06b5258e6968b2a8ee7031c31d877312de267498789a312524f041b0829d0512258a3b9c0c7011e2a2c5c9808f018e2d7414f82b70ee609d25aec0b7053a031c31d82b7051209d48b1831511b52d560d094e6951709e415b829c91b7283c5458751260222bc40088670f56236c3d7855e9517306c5e58a8b16ba2a0e4028523258a352246dca831a922d52462c8db11891dce063863b01ba023c18a826f276e0a2408b81d704fe449408980b70c761ce48b18a0f23124c043d78772a313306c8c48a8aa2c7458c1b083651485458e545835f16b91dce3a888af10021fe443387eb0abe2a0c9438b54818f1dcc06340f38b965022063c0f3018e0ccc0488275296a0064a6a829a8ee71dcc39880f324e2235c8b18739066649dc963809105ca46d41ac52318a42157a4b8c77712e148163a387450c1e0a5ca7f80ab03dd44c61019130a2c7031c1525131817e148c9184af59cc603d46f84983817e117c736496182b2501498c495b8b065372499c52b2481229e3a69130909b1fac95c47778eee24cc1b1895a8f37229c943422d8a6e1c5a079c773109a467ca858af102ae2474190873912c207ec4c180f901f605e43cc879b0fc21e943b582d301e6538457a82c7149a2de45b48529240a4b2a079c773109a467ca858af1123a0c844b081fb018e055c4c180fb02f21e643f0876b04361e7c44f87eb01e603e414d827f0d2a18b4a20874d22c64ee435a82c70b32197c52688eb250e31941164983909a1dcc8cf891d2a162bc44b081fb02ae0c8439c898329c22bd41638a4d16d22de405f8529027e))))) (q (q (q (ReplayFast.packedGroup 6 0xb32a99c5c9047d24860f981f5124154c6419880a9a1f192c32487489a1b343c68681eeaa5f1a7c34e8592a4570c8c91554018c4e5002a96c5f1066a09f2a95d05d20ca128c82155298a6e1592a93c6a10d9554961e291552a47079c22c522b80de0b2498d922b204554861e283e4aa3b1794a8e551f8dc61b7c39b910b0cfa19eca1083cb230d54762f59186aa370f149865519864e408aa8bc66f2215545603a8caf0496360aa89c6a109c554463af8564aa0f2a344a382c7155d54164a4898a82f705ec1c8c39104c2095477654ff8b9e1d22927c02523fe015c15f4f77848a09647bb523b8402493c07f501f8402040491d83869d6f3adc7f8901f095e3ad2a7ec2fd05ea193c175417b9faa05ec78254f985b20a72a73c72d0e6e1b2a87ac20521e904460888d86a9cb082c2bdc75f225901c607a857b00e153862d585870c0e46742f954b5842a092402687758eea0872a23ca9f285f0d8450b4ead836206d475653d18b6618aa541c3a115054dce05993a3263a009254fca1915660d8c54f4a8986c22a229a7c2b726514b463a78b94a3ef304460c851915013be677c8ad4a3c312bc63b43b98b4e0ee23c1c59f0f053dce14791e09ec716a47b148db8c32236a496c1fb12593a463ae94548ed70c843b54e8b8dde4b4273ec6a3288d15a610585688a734df429c4e738ebe48b26e2c5d31b8937860b1934e9acf1d346b343e19bc239cc1f08b6a9ce70c5c1928b1487c30c7c58043919ee6091c78a417b84963d9a045c3e101161ce439883910e2a1a2c042817b2435022e1c8808b05492a0e2e5859281171ce439883910e2a1a2c0bd83e1150647dc03d808d0116042c086937305ea4f441d0947107b936ae7458e7d084a10b42098e7293e336ac74889f116d53a46192832913b132ae8b583a88dbb104c81f439187c2022c54191f70c5251c404283910d16486c36e83dc92df42bc748841b21991b761c886770742172ca1743918e6248b465587390e2e2a0c17e91c505ee04a4283808b07c247dc31494710c0a021403d808d07220f741d085cb296a49b4a17863d01e64e5c172896f29f222c47e886dd20a932ae39c873101160f843a291e893e30c8c4f8481b903632aaa6cc42308223fa2541c3e1011a2a0c04587390e6246b438a909b8cfe0d02742cb6916820d7c52e4e7d9cfa1054213909a9cfb39f42078e84a99f129463b54c1a13e52462188e86915b22b48e15437a0e250dca3ec8c31e5d51a67a78f9704964372a25c17f03dd2a0e8d68a8295c73a1c860841b213d1b767048ef915c61b7292bcf0f18ee3faa541c08b0e720f843988745292247a41ec85c328961c4454192570c7653b4a3e896ea4af1cc49168605011618f4a5a88f924ae526c46a4a8387c252441ed83d90b86512c388860528d251f431e94ed12df037c38883e1010a01ec541896f01660a6aa34d4b51fde406ca3483a50946404aa5ac0dd0c720f84042807b150625bca4ec28b0535524604583e1011a1cfc9038340a8d336cc7888c4b1fdd512e39c87310e2e022c33f83e1011a0d02a1bd08d1ef6092c79754179e22405c1258f6ea8270b0c5755373807e51a2994c05704794c9e39c873f09ca49ee0f08500a4bb145c2918bec9c7b38fc2078e3c8cdb169401c84af1d4e19b24dcc9b9256a2aaa5a9cb531501495e481845d12293ade92b8eb709523aba92bc4ad09563fda90cc2c315dd42f61618aec95270c6c5494b2b841e42f256bcad7062e0c945954ae385864f0c515835f15c5043e06e810ea2f70d7c59f5005a0c209447ba4fb18b9a08ea7cec35f13a93c5e585831d13c11b765738b0b166e2da45c18a4d171208a40cc86dd2896392c429841509dd2c8e0ab815916453be65c682c315ed2f4e7ad8bd304c643b2451c8a326e538b63b88df29c3b2a64a258ace9c234c045574e09a64e2aba6f6c9bb15520c645484deb827e4ca26f0cac115520c6c5484dd99bd6098c78b4dd79f3a45ec70e4db5885a497256bcb8f063e2c2254bcaad152e0c6c56b4ca18b4e0a0a5e9cdd31b86092c716481b8e8e1d1409791d487c30f840894391841a0e42333c1af17a50f86333817b01160f8440d48a39df232846da481ba8ea199e04586290cce1a2c33f92e31bad199e333862901161ce4398873f05fa1c5c8e286cf1bad15ee2bd821c8f933b847b04667853218a406480cb0c0a1cc4a45881b073e4b8c3458667276e228c3e0896f0c7a036ca5246678116206c971868b0e721cc438b91c50f9212cca7a938d09360e7c14c86290c0a46b437880ed0b9a4864a098593040e012c11d83410c7e0a9c35486671b8237647158e15111a36c2333c6670ee3096c2f146679d423d647b08f491e0200ac1ce811f0cce0864050877090370a64045881b276e51f47048de10c6e45e41f34de19c22076ca458299276e51f470494a50c520324065873111461f044b74dab93762b041938aa8941f22c47e843e18cfe51c43458677141e0f8260dcc7324f64e7a1f0c29d0c1e032c90d83e10b251f260458daf0f9219fca3880cb0d16486c1f347c98192032c6d787390e621c5430282990f924edca3e88a30f8218f406f948b18352d9617e8d4905ed228e39c87310e2a0a649db947d0e2e032406591ad011651c41f391c505fa0d0410392568f931ce4398871505321c5c06480cb235a) (ReplayFast.packedGroup 6 0x1cbc39f85652a5211642838bdf173a2dc45ee89f714ca26041b2832706ea4d221ded19f0a9a15241de81d903b6082c27195130e7e11645e78b7117ba27dc532813f0a5d0ef62bd912d0e5e1cc43ad84e32a460ef24bbc1e708b22f6a49cc3c70c6e11621dec54d0a920ef45e7488f8a8e1524608484188a6115439f883783ce1392419c45308aa1ce4974482f834e49ca1dec54d0a920ef2410c4131a7d206621184a3084e103c2578d6318c231fc9df8d588dd7501c22946e78dce1bac2c948178b4e127c37c8f7e8f07152c2a38c0488eb152c23a8321064e2c1a297c32708eb1ca40e481d30e42329a235c0df08b10efe027847510320efa233c0b10815119639f844b09c90ff600994ae87ef17143518592877b2f743318bde876b0fdc1fe85d705b615342a384671a2a14bc3c18d7f076a0ef440b883308ca10b42358d32876b348c6a384b3076a01041f247838a9a151c2148465105e204c66f452f9b220fdc1fe8d330a5e1e0c6bf44679b220fdc1fe84671a6620846bf852f885214bc6b9482188ce1e0e1fb82db1b2235cc9118c85094e11d441c888f0f063472380c0451931119e1fb83fd05b634cc2338429085a35fc235cc650966367a233c3f707fa34cc23383d71881119e41b8cb087fb109423343f787ee362c38083fd25c631921fecd9107fa12cc24d846b1ae611d41eb8843108231021fec93900820f5c6328d4d077a205c41988210532334c1fe8d5f015255724b5c0e7004924e61cf85d705b636446bf8c65188201141f289390976314c2088d5f271a02a469d84850792009249cc49b17e235ca380c3f70e020e7c16d8d910082486c1eb849b127225ac6bf84b308d735342358d7292d70b6c2a685490a96151c283842b099625ac5ce8bb1177251bcaa1856692d715342a58547090611f45d98b9b0ace4694aa1493985b6010490d849b1b22488c49c470187ee362c16d8d910e02488c64a849b127312ec6bf842b2aa611d46b947b18c0e182427e470187ee362c62585d71b222e9c380849b188235fc65884b318aa1ec46b947018bae0fdc6c58c4b174e02dc16d8d912436004c4bb84150e0224e407b8c409273152c2a38939078a2fa459589868e0310540098c4101ee1c0449ccd3b1abd1c066208d7f016e152c2a383c50e0226448cc8a0314ea04fc637808304c62b32380c5490a962cac8cf896b131e152c2998939132e1c940e781c90e42152c331899529ca0d94491813f0e0125de05b8d910e4a15342a481c90a96151c5cf8bb317362ec4595919f1afe25dc5b1853301f2295c5db836525092e7e2a685490a8e0f145cf8b99173a35fc2998ba50cc633ac5d14ba7873e0b6c6c8854d0a96141c2158c5319022e9ca908b98990312b46424c538a9a15242a585470996314c5d98b9b176215941e3848325ea31d6304859298a715342a483c508fa2e72625c5d707c92fc623a884310832fc465847b1908211d2235c3bd103211d21fbcd331b1636442cc83f71abe11ac213842318ca02a43d88c4b095e16641fb8d5f01521ec43048d7f270a32046548ce70086033407693ac9897314c6258cb698a718249c28c4b19511ec62cc854d0a8e128c8bb8475004e20ec41887b088d736441fb8d5f0c1211ac01d80350b3215342a38c5308ca20c440483a918ea128c9c28ca888d736442cc854d0a8e11aa1fbc5990a9a151c20783f708d754d41d543f7881e15342a48547000611ac1fb5531aa620eaa1fec54d0a92028430183fcaaa30a9c9cc55278eb6159241bc54d0a8e11945f888369a2b15342a384132ab611ae2328831103d0b6e16d846b2aa133ae3af952688d7165468a955908d633aa66fc3bd1a9911ae0228cb104ba337c2a6854708ca11ac20980ed1932357aaacc5b31b15553e2168c649a2b32c463285b32a9e33cc2a68547085a119468a8836aaa30b6c2d78d84aa9f15342a3885701f255429d6c54d0a8e09742358cdfaa9e087a16dc2db1a650fd62a685490a8e11944178835222221fc1fa857517e90b6e16d8cdea44b15342a3842508c9337e23384231afd31d69cf83a9095232da233d53719610b6e6588d9108ce31d42078595007645dc2c18581189612bc63282db190131d62ca93ac88cf165401d91770b06109c1d58467100e204407c91110f7e556466f8d2719ce489463a55598a9a1524aac4c8198fe4e1464042db893612a46bf8d7305b6357a912c4b705b545de25183ad244a11d62a4854b0c8211d241ec03d22ba113405484f722ee07ba297c5490a96190424f852f107a11d2297c5490a8e1bd424f852eaac702a40125561814e0092aafc4251b1555762a685470f631ec42354ab9814602a48894ab58a9a152c55a83c51571556e2a685490bf20fd21dec54d0a960ef2aacc09d07ed555e0958024aaab1a848de55538a9a151c41d883108c9119e2a68547273e54c4233555188d6553e41987b8aa6f15342a39536aa9b191c16f554b8eba0e3aaa4c34505524722aa3c49d18892fc63df8c54801b091c17f821d001a1ed42bc8bf0a46b081491a51dd83f601bc8ee4d2181663482aa2c20b0acd550e0ed84589b5336a412054178d76505aaa0c6a509c51fbe0cc92870fde4d229b0c5a726c154fe072823eaa734494a9c8408aa7b19543288748aa7734ec892953981c24452a9bd39f2a6b54c423253f5a7ea)) (q (ReplayFast.packedGroup 6 0xb6c24d84850d520844347864d0c960d3c2a5912d233e075c105850508962ec42eb8a05027e11d2491c31b1969239e1a7888e84230d3c2a58a77121a4f344868211124612141a7854b181a0b6c2d8865d0e4a073c0e487210a96467c4d683b509ee13d44ee94a9027e2524473836305e20d6459a49dd8a962812108c485121a0d3c2a4854b180644b42a4854b0422082c5bf94a91401248e16d85b10b6a2434242834f0a9615ac97b88f30416248c4d6cb63176e52a44f449238a96295a486c5470a960d3c60248e785b632342168425189e4df463c4887834e1bbc1ac4485890a152c1a7854714ea221c5018c0705b619fc19b8c0911ce0d948e78b8091cf0d3c2428c070a8e152c53a82db0cfe3024295849b0a86347a443c34f090a301c16d854b0a8e29d42a58547121a15245fe865d0e4a073c0e487210d0619fc3398c09234a25241b18b4f110e35e2242c34f05b619743928549039e0724390854b279a467c2b2922d132e223c28393cd069e0b6c32e8725039e1c842a58533090a239c4f489ad13ba248c1b292ef2691239e1a782db0e4a073c0e487210a9629dc32e894906ca0d8c4738b350d0619cc6bc91a5110f0a44a978886932f30045038b8514f214cc60783f586ca25221a7c34f03b6079c1fa8997225a15242a38c130d4245524cbc5470a920b6c1a783f5132e0f140748af303d6076c0f18545141647ec4c38da9164e4d6c663933f045202445684bb187ba4d741f24a0b85b6197439485490392074c390854714162c9c1909439027e29f24cbd2bf069d138e2138c6a87eb0d3c27184e5132e13e422983ff0d4a0b6c1fa8b9f8b6a16b41ee4b0787460b6c4b589f694cb0b6c6bf8423085634cc63285b52439265e271834f09ca261c27cc73709b2263a272c1eb03ce15143a483c509ca13e422944e3869e079c39f845109c525ae40c85b511e723cc69b84251b2d252629592ef126523ce21184291a7d207e2d6868e87a318dc1e88458869f0b6c1a78489103e193445ec3c5130d207e39f849b078a508240cc3a30b6231d21a7c34f09130f1422c43f5874630ca1a7c2db069e16d42d683f508960f721a7c2db069e193439f945d23490fd616d85b5076a0fd469984892ab654dc6514489903e20c491243f5876a0b6c2d685b11ad2366465f83f519e50ed616d85b10b6a0dd65d88d69081e34fa1a7c73f130e1384225899685b7364416d8375069e0ed44b5912d03b620642448a652485122640c834f12d644b40ee81db03b20dd42b28531245a0ed416d8545117a25244798488917b22f4244c3bf160e1cfc8d2848909c12c1e373874922261a8c1ff8592929320641a7896b06ea159429885330a0e0ed48cf8a6d16f22fec0e7872106ca02fc63e951b129120661a7837512d61594298854d17a20d3c4b5912d041607740ec83750aca14cc1da919f05b636442a68545179e1a84a8986cb26620c544c084f30e9253741ea88190a9a279c5d28b5f27e6294a40ccd9105b60dd41a7896b0aca2c1c896820b10312c1e2788b0724462e7a4b5c375069e0ed43978ba712d615345e8834f12d61d6c3af8d910a9a2f3e5f3866317c92ec620984251a512e9e29880f103b2159a4b5c3b510431cc43979524877f16241e889f6876b0d3c2a583bf076a1d7c60543b58a9a152c5ea834f06ea1594298854b17d60d3c896820b03b60dd42b28533245a467c1da82db1b22152c4b58ba7160e446488986330c5623645d88819903220846944bb1839e07242a58b6314ae27a41b2929b258a24ca5d3cba71b0a0f5422a496b869e0dd42b28533090b152c60643bf869e0dd416d8d910a9a152c242896b0cc60efc2b2912d0a66076c5ec8a6522250efe6c8896b069e152c3ad83be94cb2e9c583496b8a9a152c5ea8485069e0dd416d882f0a6252cc2b2856725ea075c0ed83ff22b2494c22c482f8a962faa242c34f06ea36442a587310aca14cc2988beb077f198c606434f94ca25ac5328d9106ea0efc1a78b07179d0d3e1df8a6506ea0b6c2a58547090a2ec41d083c507920f1c5f486e7098e13344c785070a6a04e46048a75069e10040a89312869f152c2a381c9105e444c5a7873f234a3e9c1a74bb1890a29942a3854b130e3012242c3bf14ca0dd416d85450a96151c1d28bdb07be2ec45f48485090646942298459080213ec27881db03d64b7c2684bdb94ca25ae2a58547078a30121dfca6506ea0b6c2a58547073e2f6c1df896b078a0f245f4848509060ecc01291a50802038c889496b873e152c2a38bb117d2121424183b3096646944198459080225aa1dfcbdb076a36442a6854b17ba36141ea8c411ae60efc6a64bdd87b636125edcd9105b60dd45328ba7076a36141ea8bcf88a6115439f81e722aa1e0a5d8c48913ed2e9e24d921b008e32046bf84f1173f32142538d7296e3011c90d4b2b83420092583cd33094612a46b984f11afd2b3619b818c94cb15342a38be093ef4694229845907fe079caa08592932f07840f3914d0a0926569a084e09323557c699498f83c61134282498789be13740f3873f08b126062bd86a1291d25de962838686eb0dd4447c54b0a922ffa297c75b2a510dd66c883b5111e0dd42a683c5077b15245ed43758a9a15241de8375225a1cbc398897709c50dd68cf854d0a92073c0e481d903b6083c10584e32a26) (q (ReplayFast.packedGroup 6 0x7740f48188921f1d440cd851918f90cee3b0833b071d24363b08331071d1ae612982570d7123ce374946c91cf118c89848e5841a3c9a45ec04d0b3630d2447c643068a0b72420c67f0da120de7fb8e5d084e4042419c8e5004920be0bb881d83fa4b5a40cc81924163d1a40cc415084e3ce23efc4a318ed1e0e304840a8ec750440f74729884e106c6ab47258e4a397c731840f1cc11c968ba9041082a40fa390cb6928262afa375c15526b60bda2c8d45d09c207bc095932e8187109c061458f89b607ba111c5ab0a9618aa061c22301851616a98846c8a97161c2c085f28a9341e4840844120f915162c785850c5513ee048818c89f301d41bc8a17045228b227bc031035e0312271c5a3103a23ba244c5bf0bbd12160fe8201124911d6a00871488cb3ab471981b31ca1095652a8baf0a4a2eaa005c5bf05fe09542f088770fb60464118800b05bd0fd62d38cc31efd0f46014906520ba128c253904324463aea1dec5b326ed0ed602280cc86eb1a04338859285b70dec31c8748839313dc16d8375076a07240e9c6250b6a159c2b281d70ebe13ec0e7c64d09721a3a0e4c3d105b60dd42da84f7076a14c490d801303a6072489684e30e5e1cb42c6864d081226520e4c37505b616d427b83b50a62486c009937d0c4a0e7c8cf81d30cba1c942a68545039e072439081d703b2077410585631f220ef424284f8877b1b9c69d85050c9a30e42c986a10c0a1d221bac375076b15340e983bc86eb13dc8cf81d305b61974392854d039e0724390862506ea16c42a483f503ae082c1da84fb11e60f4423e8590876b13dc0e982db0cba1c942a681cf03921c8429883b50b210fd62a482db06ea16b427b8625233e074c32e87250a9a073c0e487210ace15ec2838531076a2d7c5d28ba308ea16421dac2db0b6216040e983b522fe12221bac4f705b60dd42c484e303b23e441e8c1d30a9a152c5ea437589ee18948cf81d305b61c942a681cf03921c842a583750c9619341fa8b6f14c60f44298846487eb0b6c32484f7174e1baa1e8cbd9179a197429583f506ca27d4a728bd707a20c6c58c46eb85b61924326864b0b1a13dc312919f03a61974392854d039e0724390898109c246f40f0850522fe30ec24484f98b22294a1bac54b0e4207240e7854d0e4a0b6c0e984f709f20e9427181d70c4a1b9c2c983750a6211f420088f3173518963ad85330ac90dd62a587210392073c2a6872505b6074c27b84f909c6082c0ee919f0cba1514347875f0aca13c42a4859106ea18143a486a1179a2dbc5ec83f513e916465af8ba513ce0fd45cc454983a6153453344f989c6082c0eb919f0cba13e427d85310d1e26045e68b6f17b227d41fa8a6289f71404396856489f314cc89744e3a25a159c2bd870d0a621a3a244c48909c634fa0d2c1a5165513de2a3854d03a62f82272c03d2ac51226216842518b51216aa78d8a88031b9c40c850284234bcc37f41d3842220842a58547180a152c20081d3176911d61b283d107ba0f9c19280911569074e23a82110eb61cb416d81d30a624bd42b383ff03ae540428084b911e5074e108875b0ebe074c16d868f0b6a0b6c61d899088eb223c200c82104210d3e107856683a7074c1a7888e87a31bfc94094cc83a70b6c32682110e621cb41e881d30802299423a82110e5a0b6c32681d30a020784397854b0a8e13845d9447584221cb416d864d03a61196280844f83ae159a200c67905b5074e16d867904220b6c38681d30a850e26940838887a3114c4c7911283a70d3c10882db0e1a141c39881cf0e42152c3b181d3261a116406f88d9181a2e0c5da8a7713260d941dfc0bf18f9074e10882db0e1a1d7c2b18763069e19342c885890e6a1cc439685450a96263c88984f7080207bc0e9815d0296021c0c6833322f218945c18a77181a2b3c1b28dc883a716342c1862b05b619743928549039e07240e987210a9620bc4cb8d8b140a2e0c5da8a77181a0d941938db4869f084416d864d0e621cbc1e2883708b1084616d8729069e193410883c510810d3e39482db077e16d42d692cc842308441e8834f0e510efe3948211089e15141df444f874a0e8c1d086ea877f46941df89f70dce164c1ff911303d613e43a4421187a21ca4242821105b615242a3847517d90f4639483c50e520b6c1e8864d130d0f462a484850a8e0f44487872904222fb423291a508b2079c22782db130e550425c881911e62ee2232cb9f05b5113e24285470a920f44487872905b61194227884108a619348d244658a92151c1da8bb8889f0f1439443d18e520f441e2883287a31ca4242821105b615142a383d103c607ac227844d1a1e139439b86a50a0211f45838baa87a31ca41e8873909110f4639483d10746121410882db0a8a151c23283c508b24c9c23e84fb175625ac3c144658c9a14040f081e508ca343a3c1c6e70b260ffc28147298f0612162b284850e5214c44474729890a08444174485a25a07640ed923e88eb12d445e434f89e222f2108c90d0aca0844486834f0a92152c2998bfe8423152c108834f121a29ec24282db0cba1ca40e481d30e424f34504813f28720c5419391b1170d08461a7854b14ee0b6c24d84850d52084434786490c9a192c31f91430a9215142a584750e923094610812308f6210c3ef82e106c6308a23ac90d11ce) (ReplayFast.packedGroup 6 0x3c0477a828709f20b441a5832b01fa05ac1424579854e3712258c2ab09623d3c2138e408ae3103c20d8e8689eb43042138e808963007c02c83a109ca3d242078f4e884303e4749440b87b23d721a6c29522290b762058a8e85570f5c1ec90b107ae0b748214285869a0a14155918a85bb0f5c16e8f3c8817552c1c7838d0e5a075c51a835915fe0d8c59744038806444a16ec3d70d5e42d4133859d05ba108420590268843167435790b504ce087c21087b50f721edc85481190fa644145fa85770b7e3e2c27c82df023a3b2425e8b1e85bb0f5c35790b509ea409c2ce86af1a6634bc35886ab04ce087c21087b50f721edc08c87d3220a2fd42bb85bf0b763e2c27c82dd05be047425888452a0641c227cc31b059b4e6415382cc89eb16741eb826708170bc483894fb06fe33249fa85bf08151086091821f0f6a1ee408c87d32a9a0c6c17f82cd081755447c543fb84b20ebe2d48c2e87030964461436d8e2254021b4c42711850ce613382591eb90c2e23089f88613056489f933a860f39cca728092860b1d7c35086d285971d6438a873722150abe06e82be855b1a8427042a3805217cc830423189e2055210bc3c508d502661468ef0812f23bc3dc87d30f7a1e243da87db0b4600cc07c81c301820b3c16884e30012025c04c82ad03ee0e042ba85f704620c14183918a83cb184427a840a838334849138406835708fc8e8805b2229048619c9338818b14b492d809f0c321e8c426829c813f06641b181bc813b14640e0409b8b4609141548888801b01d40f481eb03ba07940068d0126f635c404d8d7d1a36027464182ed05e232bc6868d8f048e205c2d38c2b11290276657800d1a024dec6b8809b1afa128468d81b3023e01d40f481eb03ba079401b81430f261e543dd8893102e363c1778d0d048e4d2a04dcd1b013e363c0068d0126f635c40908d310136362437b80c5190632bc32084a70139026e04f81211a620034680937b1ae2363c6138075238a320c65782fd0b4e00dc43483150135031668885832445027e0068d01024234c41bc864f05d600544c8409d8b4e00dc335935f22a5026e3db809f220a31ea006ccaf1a360b4c0908d31013a334400680c519060bec01b937d18c6026c18485711989031668d8cd1068a0484698839f00ea1cf41bc8735238a13046c482a31b3e45142d185fb26fa15fc2d784751b1e360ca8a86430dee16fc471876c801b00346be81dd0e6a15ac68d809d19a20d14169807506f20dec1bb8c8305f60bd40d9865d062a28e45168a3f145213e418582050eae0aa419a838b1982290a006c1211a624404006802d187e04e46be81dd0e6a15ac68d809d19a20d1416980750e7a0de41bd83771b1e0bdc38b86f9062a060c5728b3b16ae275c1548757105d00366be81dd0e6a15ac68d809d19a20d1403a81e90e7a0de40f581e5001a34341798d8f0e2e190c43485a70df21eec5ab888b0fea19ac28f8368813b346c0908d3100ea0de41bd93a31aba027401b80331906318c14c82d91b12160467485a3048a087c3dc9169244635f437d9126813b0dec1bc93a31aba02746c485f9035502761bd83792746357468d82d3024234c403a82990c16318c14b8ce90026091410e87bd0f1202746be91c513220bea04ec09d036a107c06241ab8736346c16981211a6201d410b85a310de454c6be87bd0f7e1e240d58d8f05f6190c3d985bf2712360a0d5c5a3024234c49be8c63013a108427b83fb190504860908caf0596340401d85a906f20dec68d82af0356454c3de880f061233449d18d5d08360eaa184d1530f6a04643e2809b068a0a1c3ee91b90af235c46ae82e10c9a12d4278811b092d0abe65782cb1a02346c4f38d89024200ec1d3807503d207ac0ee81e518c60a0414c8cd1068a00341798d0c835735f46578121007616a439e81e50862454caa393910f7a35c4641878926b61d0428193a519a1048665782cb1a0200ec2d489e71b12309c03a837906da0dec1bb8d8f0c8627d468d82f705f621a43da87bb0f8a046444587f5075e1bc433586650936048466893a30c160a5c6ae8ce908361c8419983fc8243190c1a2888f1d324724170836906ce0c2418585ff0c020abc09081ab1a0d0ebe01d88690f7a203c3da87c5059634042d4807513ba0ebc6ae93a513d233424eec03b10d21ef43c489e71b120de41bd849b13ba33449d1860b052e357404a8ce90836030407a83fd030630fa4eec49b0b5200ec43487bd101e27dc6be87b50f8a0b2c6808345237235744ee854093ef12a48a749f5995e318c68d89e71b120a6466882cb1a02190c01d85a910d20d143da87bb0fba1f144458d7123723574304938d270a277462e8d7c93d3552467442cba6f635c416587df1b1d0b2e9bd8d71074e0b2c2d4865d05e2320c61b84a51a82346a4f3c9e7191d0fee04e85f9243e491c3da87bd22221e241fd80c509ce0d8c9ad87dd1ae1279e1bd83792746357420c8075195e33a412288c293bb128c2548d7109e235f24d6c5532565265e95682ea915b160c31547cb9b5e22b234cc0b705491a5e3f585250db60664943836326a64d348838c1d0d2e1a643e5499589a24d942664991897e263e2da921a8f234dbc5084573823e35042b98790821300fcaab41038206071c0844987941a459c4fc496b80ea30b41278c909293)))) (q (q (ReplayFast.packedGroup 6 0x4bc9cc9115038218540d085010cde150a335c6d104ee089c088939b04264f541d0911324061a8436987590a8602c401280cd22360d366d586fa8163084c13b834d0161163e054873c81630e8436882770ba619bc2a183fd044e04449cd91c1078a516433586fb1b56101405880ad0b1e14021a6c3fd069a1b4c39887590a8619ac37d8dab0e7b02cc14f440381c6100a1a6c5d30e7e1a849cc919106991abe33986830b2519eea048f631e82165c79f466f8cde19ec2c9466ba5ca4e6222bc3d900b21abc13b85d3234219ac3688df70ec2076c36993990e7e1a8434e8457222a1a0c55846fb975a27bc5e08b5914b919ae3578243233e0f5c1ec954b0cd6427c7b18f4f21be0b5c617918f0936150a335d19f0cd6000c3d346b1a0aa410c8318f231ec6534a357c66b00b20e8487c8097002a007c049820902ba1aae0a2818a8cd7467c04783950eba1d8487c83d709ee023c2bb8adb15aa2b7454c81ff0d2a0c846aa8f23075e410a332c72f09c1188656d899f05922e4a300c1db031515d64c58575159117de97d91248b770afc88b873f237a53c22c2c7d9223115d61648b78838704bc0e181148ae32abc56e94251445135e049832f2a0d0eae2589506872f058c270409b8eba33ea01cc4d712f5001e04b84f707ae15c479e809b075600e42ba8f5f0072001c1cb4577811e02344de4397872e007c77a8ea10b7e4ec409581270252177c15382a91eb23c7443b8f010c8e21b42fa85f9052e3d240f283588aeb3a847ad812b23c515c627b83d701360ea479e428780062b6a04dc809220a177c2df8ef4812f025c04d859b09ee0f641438f4f08930b7c01d8d16850f025c04d859b09ee0a1c7af8c3d1f510a1e2cd84f729a610941438ef51c824ec415481c31e010a1e212859b050e112227cc5cf0d420f4a234c40f219d112621380350755102e5fa92a910ad0b4643b88810fb61efc88782208137026c1eb90b2838701641d0803d2ac1026e04d80970b2e13dc1eb81c30b7e177c43f887b106a45a479d82d1188e3ce2168c3d71e7601641d084e5276a38ec8b780f91dfa11a421f912483870f5c7c5409b812e165c27b83d7043e1edc88285df0b7e3e2a04bc4f707ae0f641db840b2812026c42882d721463e3469c8d3d217639ec07c809711de070c3de87b91a9620d43e9916908d20b3c1688621089220b4984409b87ae0f6420584f700b20e8401e8025014e02a427c90a31f1a42ec7dd84ef013513e6a04857109f253bc8694571a1ca531486244f985ae13be21284ee8843108486e44f787b2505a27acea70cd513be209909889630cbc99c448d87420aec91382b901321cfca7883fb23fd11ee90c8b7887032d5429f40998b1a0262155c2511c8900161558004868f076c15f42ab858a0b0c4b64005929a0b2457340038556000c1a3800486d3450c17a434787b24184a279055011a02444a380f91cca2afc82a834708c62b52002c00305560f6400283810486022417f836920aa103c64c904c87030164002800305560f64049803d06d1001600280030556019c1c0847b09134154212906288f72f044f78a5d0ea64ad46228f228703023c00182ab07b211ec14c810b070243e415c43819b8a40141c08f2288f70f641b4d05520c23c8c732825d06d111b606f80d90811110e7ba82a91f650fee1d083cb02c61384246859287f34b940664381a0c216a401d82210f6e44142ef85bf069743e47ba434984ba3dda002c55700060aac1ec805920aa41842cd80051cca00d421380f90b0900160028347805241542078425209a418c304915d0c4a4dda002c03d0aae0d1c0028f22868f03b4049824305ff230c791400591864e7c12e880920b220c423640038556000c1c0800505fe0014155800307020d2404683468693000c12c82ab007616a411087b90fa60d24076808f137a0c9c1684349800a0aac0018381068f01641d08c1f09ca4204207907c865715c427a43018846524217fd081084e39ba16fd0dd09123e5a16ed19f15a900161bf800304b20aac01d85a904421ee43e982d101da4fd415383fb09360f643548005059b4e6413b4267983e0a9208cc2a5014e0a72002c059000a0bd417e8aaf2a964ce48a180930b62030e01e82a4800b016401f809326722aba001c00308160b742df8ef51e5e0dfc13382cc8007102c16e85bf1dea16ec2bb85750d5e3d840618ea105e23c7479786b10d560aac2cd87cf0faa0464407800505be0c040019398800b102c0618ea1007e0aac2cd80590742001408d83ab09620092001c7cf107204646568cb11e9e0f5c02c83b707420b841a48347068a21cc43a8f0110921fdc15a926900063d2405981091eb211dc23d91e309dd000e3ea880f0f9e44446568cb31962003420783ab000600d41fc8e41088623dc0f881d485bb102c79782670556166c2ef88810fae0b741bf82cc85bb102c13386af1ec2030c75082f11e3a3cbc1bf83d91dea09dc17f82dc850f20244058285a20a45a49b685de81873cbc155840b04ce0a1401c81390b363d3c17a82871c8203e40d780c2850f00e42cd8059074200f401281351eb212941d68809220a177c2df8ef521f2023c066428586fe0aac01c840b0d621aac133859b012a12c41d58807102220243e287e90f161f5c88284f70bbe15d42df85bb1c82029c7a781c9195a) (ReplayFast.packedGroup 6 0xd3456d80670c42000a143c3ab011a0d0487c84f7050d0c0618094c1085639da224c15706424c6a1d5c44321f213dc00383d707b20eac01f84488843108426b859d0aa603e42318e772762392a2a9c4210b3a1aaa224cadb128e1124a83919f15aa108426b859d0d5603e423188c31ced112697d8ac50892154c56a444988c2108484f84d70b3611222a9d2fb158a18648cf8aaf0eaa288c2a981db05720a249808983157d154e8cf8aaf0ace44b428387310eb60aec56e827f05120d943cd8aa4875743e427b80070c3201640498adb07562b548cf954504162abca838507225a1d54398875b05762b7413f8289154a0d843cd8a22875743e427b894708860eac55f8e87017e288a1d5d0f909ee251c02c809308c22b1497d83aa888743e427b80070886016401e80930aa62b544a383d707b20a641d583a125f64f1c15c82bb091a2b1401281db03da1cfc2e5859508c242dc3574553a33e082ca83912d053219ea221d0f909ee016403383b707420234086810b08862b6c4de8ad5069a49b48cf922d155e1cd4193855306122b3a221d0f909ee2b6c87c84f70aee1d4c2ab800721f21ac414c80b709ee07fc22191ad151a288c55f8add0a4203147d28aa51af214fa221c00721f21ac414c808d09ee2a3455783270682110a358c299276d0d1e1a383928cf71cc415d45df8afe22d22b8d2fb00b20e8404293b701ba0a2c15f80250e7e0feca7844efa786251226bd3d31e9d11a6144829a85bf470c2c9860b22290b465368b7917e650945fd429fa1c23b648608f4f111a3ef2133c7590da502c6302860b2471025e4dc8a18800f01641d08267000e021414f8267000e0374047808d01620f5c1ec80590fda025c97d93b7057e53c4146873f07f60d04117c6830b6d025e003808f21f1001e05880070306016401f809304da025c00f81a081fb532c07e8a4106ca2d6a07ec35f1511001e05880070ae213da003c2d104ce02c4003826d128e03f407c8abf08c6117c1178ad5158a10a48cf863b01d244649138aaf24be348413f8aa50c4a2b7451193010fdd08be4a3846308be2b54562919f0c7603a488c9227155e497c6908aa50c4a2b7451187512659001e168826707b20f5c33d8097003e08bc7ae8007052a0b5e1428f41081e3d2a142c42508263ce2117d2fb054e0b7c16b822f1d9a42ec01b82210f721f4c8b482cf0c3e03e42fa85f928cd08be16b84d7050a088400080371d4616fc886822e850b1ee414287b685bf007c14a82df08d2534c2098f851d8616fc01b8cc888d311a426bcf8f0bbe3b3a16fc2df09de42ea14ad2fb297a0a5216fd4d321e50b4613382a70162135c121826d012e0b7c16846af9e9e1aae86e84491f0e3b142efc5bf006e4e8216fc3d707b20b7a168c267054e0f641eb867b0d560b5c7c390a30b7e0b442ef46ab87b20f5c33d80071ea50b7e33d82df1eaa307c9d942df85be21dc44087db0f7e0884000803b1f0e08bc85144d789ae0a92335c2c912f5135e05884d70ae3174c65c44d78162016401e809304ce13dc97d894711fa019c19b8ac501aa02dc18a8adb09622abc3aa9301203d0ce6562846115a9099e0588339012e005427b805904ce024404684d684cf02c419c8097002a13dc02c8267012615c456a8665a33e39cc1a0457181620ce427b8267137a0d3454c8315076e019c2b88457159d15c6058833909ee0f641338059012e2a3418a83c5158a18c433283410d42481c2b84665937a0d3400a809300ce18841988ada8c43151c4de8a9902ae0dcc18a87530d2a05e49fe91ad0f321e7456e887110c61bcc2ae4617858e28aa133c08f01620ce413380968aa7058c2a9812f0cca44b22c7c19b1775115e34d8159227e49a2226c8d9123a542c4968308869b07f40ff82dd155d0ce61368dc4860f076c398911485471064825429f9346009214ad125057502c614f83d904ee13dc058845707ae0c1c14a429f8ba602c41ec83d7053e0a8c19c828685471ac4791825d05450c1e04680030c410a7e04882430162115c1ec83d700061e4435840b181620f6436893990ba60e8433986830b260706146829c82233cf47ac84a51d4102c61ec8059012e09dc00a830707b209dc27b845707ae02c40ed81e7052a1aac04b40b18162044414f85d303810a7e1ec93d50162115c1eb84f7057e541c0468295a7ce1ac20e1c163055907061ec93d50da20e846e291150c2a1aba0d0c0cd054904461ec93d50162044488983d70ba613dc9f0950882230f649ea911308ae01648d083d30d421b4c39a8111222a371427b8097053e541c0b1810d2a1d04461ec805927aa444c1e986a10da61cd48d0845707ae43e427b8097057e058ca8384e1038604346d5872081630f649ea91c10da20e8413b85d301620dd408881a1038244549cc41c1852a4e620d0c0ab015a185a088c3d904ee174c36883a101620dd422b8091011e022412183d700b20094368867d044e04449cd821327aa470406681a1223604bc9cc84c9222a18541c041a183ce068490186a129b50686074844d06ba54246d587a112f502c61ec8277011e0224048845707ae01641d081a103ce02c401280cd038203a49cc41c1a4061a8427086d3091604ac3ac853f080e0d32058c2770162038c90141a18da209dc113811104264f548e0866b0b1e174c9cd83a1004a)) (q (ReplayFast.packedGroup 6 0x5ca8e4919802e547a48ac0172a5d061e00b81869223005c8d2490f802e4b1a482c01725d9240e00b932e9203005c9a34147802e051a47fc017238523e600b926c91ef005c77848f5802e46ca478c017234523b600b918691c7005c87d4079802e01e2012c0170049164e00b8592919b160c46648c98ea62322422c36510890b1e28a82c686931d441a448df86ca243a46ecc3112d5121610284848d3b1a74a8b48d78eae4b42201c633080507260e48d6c91ab005c8ff48cf863a50c2466c589296123261909452918f07fc6b348bf8066448245dcf9b08d522e61be8904916f07cc49948b5864e4f62453c52924b922760f988a6912b039ca52489386324d42447c7552845223691393f09117037c889488980de03fa440c33505ed21fe9e7887b864220bc431487783324d2243ac75b254121ce01694b490df126c1d7425384a63bd242bc525246d0676289819c90a31e943fd8382909b1b8c38b48458a320682040cf831e6e09247024077802e081c4228077010249b49694845802e044c90680db24d920d60fc88a68f97005c3e548318ea64ee2417c69502ae1e743f1889b02ea1dac35ac6b502724082416c63b297909c62e4827123bd205e00b867d0e6e5474885480b84ae098c77a4809a89234ac99d47ef8152499a3f4c5a90b363c523eed00720223ac44558f0e8d3f1a7c2ea43858ea244ec1c247d98fb25364800840f1fe11f667fe900b082e3faa3ebc0cd24ce00f499f446588ca39623eace6d210606c475e47c783f2148c23180bf21f91f1600295068f67141427f86e30a8515ce0d785728cd72da43358abe82df05bc6f247a18b5618aa3cdc5f1066a1e46047827c8dff1d5c87a441f8d36107a357c7390e2d162e3af94568aef1d3c91044718d2a11c22b4c69506361ad22a2d0451ccd13de39b871688e30c84a3c44318eaa0c9c6f5441f88e250ca1d2c08b055d0e8e3ad85688743484c2ae439f82b246da170c3272611008e3238022858f0fac44e41bb83ee066c0dd41a18db21d4437f41238b524422011c123068a0b843e391b880430cac5719097082a39da00ec96f0862425c20f8e76802f00741638c7718e6126c3de880f273e06841d1832b1366008c0108017019a02340a941a1874a0e7c20781a121a90e7e1d183a52196129476a42c787423d141d18f491e9e110400e840f058e1abc47842c787423d141d18f491e9e110400e840f11e20e841d184f708a6115439881db1e220e4c46b41a1894a3b6200ec39f1fde0e7c79e81a1058e0df42bb801d1f16091446a42c7873e23b43c8839f1366162c82182c7048a32e47c542c7873e0e8c84b83a121260b1c27b8544858f23b41cf83a3212e0e8484982c70d5e15164678441213d06861cf8f3d0742424c4d982430342410c13682731f1642c42e0859d1b3506864d9808f062a008400b879b11da552c2a281a08f370e7c3c8c37f20e110c620b84311d011e2e04592388ec31d841c7476da7be0914a3547459c161d0670a84191c511cf67b0871d8b4a30d2381cfef11863c4237dc7370e5a1b3a379c75928fd1ac677090b51dd21294874417b8e6e1c5204bc09702f51abe1d083a329d91aae345871a8cf714940fc874f24524b2491045778aee1fb447645778aee23222ddc78d10ca157a2bbc8ed0aee22fc28385bb123213dc481867b233e24541b186db03ea11840ae9293013f1fc430c886104fe1e9415080b7013d19ee95e88de8b77008400b80cd11da15dc3ae839303ae467c45f84f7073e0e8c1d288f90b7602fc6d58e7f0e12141448183eb122115de2bb88be8c431064861457791da008400b80cd0aed16ee231845f120115de2bb92bd09ee0e7c1d1919f0a8a22dc15088ff11e2231c46e88f504fe11843f8457789ee0e8c3ae8393233e075c97e89151222240c99088f88ae31d74a4391d68aa702fc04f44f78c760e841d180e908b50b1e16382c9058622ea163c8b9058e233226bd0e7215e128c878448d81d21c72221c1ff114e1f9c3b5434d869a2af2215d0f925f5108638787090e910eae34186d0869b286ca128ac2816b068c05a434986c24d32155c50b0a46146c534415d8a4a07e48e341338ebe1b4a04bc34927d24012003c007048a0aaa003ce4d04ba38da001c003000e0f6404b86290c4e481c1d0952e812f43e427b8add21f213dc0018443000e0f6402c8097137a021c09992fb09f20aec26b848c826743e400184f70886025c4de808700b20f641d0828b02ba00940998145069904ce1bd80590b760afc099874527aa06140f7434d83b6359204bc059000643e422192fb09f20eac2a984f7000e0f5c1ec806702d2024c00a803d007e15c415d82bf125a076c2bd828904fe05a41538619012e1d2c1a686d1062a2abc2108365288d10861c387f90fd64c521a6c1e70512182c2d886c5069a46442c482eb05e9025e36586d30cba0c543428421155a4b4404b44218856108456a442b928a10ac49545718e7e1cc430286cb0b6219cc5414553800e0f6406e80b1057e506c2b844d78e623752221c3ab21f213dc56e8a23155e43e427b9507011a26f400193e52a0e39cca128ef88857149466e83650e061fea1d5c90d00050d361d083cb18660ab2143c6050c0e1d22001d0f909ee0eac1438377088652249cb820d23962b148d78a8d0c62467c56a808d137a) (q (ReplayFast.packedGroup 6 0x522c2704c2382920092610c9150d95307629294c8982704bc24c4c11a6f2133a607c019179d30363c391d483db07b48fb49238d2a248a5d3cba704f12e6e00c8b9a828f03940a38188981343e41f14aa18a4a47aa3f8ca1b0fe22a82603ce3f075e39d254ec3191539300e00183dc919f154411f4835906a233c4314c01895626ca5ffc9b3095e273a5fec6070dd2164a5cdc011173526b64d686a50b252e3e1e585d493bf2c244ef8b8e97eb1b9ca4a4a7f94fe0c845804bf196f22fb64fe8319163d2fa637381a50a052f8631c863506ea4ef25efc7590d7e0b6c3374bdd82ce21a2308c61108692f6e23193dc97af07bc4d6816697ab182c2c94bcf803e059a5abc26916ad277e19089de979b07740f5811681d702ac0754bbf801a07ba5dbc38d071e2ece0ed92a6961b2c3481a4ba9975239b25d7cba30e6e099a5d4c0f901ea37ea2e8c5d1047d2e9e9cc83e296eb1ecc29d4a87950e2dd48374ba38cfe2e7e3ac87149737006c4a246cd8e6e1cb43664b9984de43aa5c3c7850cd20bea5c2c16703dd2dd65438b74970319e417e4b7f894e0fd2174c2e90b252dd6841841720f52dbe48a850c96c71d741a34b5f8e161e125adc53923252d669cc83e496af166c6444b55841a04524c2c04d0b7e26125a7d493121d2cee2a88240966b0b8c0124b2f82520092595c0531aa12c9e1bc82e310d2009258dc4b909bd2c6648a8b078116143257fc1dd03d60452579c6e709f92b965ba831916352aee90b8476956b0dd41104aada9364022521d0d520563ef4840802321810e6e3738502830317e41cd859f0c82447c8b0417d82fa06045214a8f8b564dda544c5670aca07649a24a7f86320c9c58a4a7ba2be29e67e09003081e3fd253bd3cf22a2546253acd7902a90a4e0a2814b11a9068e14981a32519290e4349266942f1d6c93c4a11a7d60c949f6418b82c2062a02fc05f00b607ba4d9c9b314223b942548ec69423127424f8ed093673b2c77549a58dca1c5a4d1c753281e44cc224499791ea1e824bfc2b729a903068d38dc080bb030402e4977818228424b9c0c1136523c606089a29107030450b428781820a1a210c0c108411d8e06087628b2303042c8487d8182265a16dc0c105b520f6060883c90d30304a5c4787818254f23c2c0c11a1d1d9e0608da88e930304a70473b8182452236ac0c1266919a606092ac825f030409745e181824aba2aac0c12355154606091da8a9f03048f4453981824672286c0c111e113d60609136898b030488d443581821d220f7c0c103dd103618a92c1270e36da108c1990db60842203c13f13490eee0fb835f12ee47e2110c9150d9d08562cc866910fa17820f6ca7f0a19077e8eb868e818303046594035806a45b2060c0c1086a36042a78551197a14ea060ccb3086a360469a80c103be0f6c6c384c5238a1cec64341df9a6a03041ed8d87098a0f5c0ef84350aa215543c28d931a9e35d46c68d6f073219045398d61232a4aac2028cd518ce17d455d88831a25077e5218d34835b190427a40c183da077c08b8a751a6a35bc6218cb3005a15442aa8767042a319c07b81ad1ac236542038d8d012a03043c3921e835b03dc3b384351b0215540d689731b2611042d382831939085653a8d351ade310c659802d042a10d46c092ab0a724df44bf87851ac213046c98d750736321c2d38641023e0eec6c6840d10d232746a7824907aa08846c386d50f6921a653a8d35255635846598c431ade1d9c2aa844112e603ec67643bb8b4e0e6c016821507751d9e0168215086a36044bf81ad0f0a364c6ba85a7073a190453b8c67255614e46b084c10826321c6c6811f07770a6466a8603014221a43da887310da1d9c1dd8c9c94ef15442aa842d082a36346bd8d6094eb35bc6218cb3074e16a41ef83b7193a092414188c301ee319c2a88555081e350a534c3df0b8e17ca532c5830be529660168c5e94af00b41248ca4948710d40d68d80948300b412f83f4947f093c9e54a398b8e0f4a516c03326c128a601683f493a70c9462b473b806e33246764733806e388a082c8650f1a041221ac9d30a0e10d439d873329e510d621a854f0aa246fa286c50f14c2143452c450f8a1e14945df49d3886a15444e985098a12147c5d4450994b2142452a4435886a28a46b044359b2a10d2514c4111add10d62a88555231a363421a8c6693a7153c2a889d314d6296c2888a7c93a7153c2a88c71114e2eaa4a8c1fd12a1269e4e989a706c226a250bc013003202bc04981852895284601e92da9417053c5664a098d0619cc2c944f58b5200ec25184f4940f12ec64a4a059af20baa1c2c6d90a320e12082c203020927d628c89f494071d7c9a1455383ea14b42a9406188fa137a02ec06100b91bbe2f585e50b25069e0d386ef266612541ac4a018cea120c26349f98eba53ca4fbc0e7004927d60cd920f038a4c222eec5dd078111e608f847893d31b8c38a49e78e7e1cc436649dd896e47623bac2150ee926e6298856b03b203c24d9c5c90b5a1b0c89b8d0f0c26164a4d1c5cb29fd260e048952c802f005c9b942df802e0b7a337c0170cdd25be00b940092d7005c97f48e1802e238204cc0170131042600b810886eb005c1ba4401802e1002272c01709c911d600b84748dcf005c37343f7802e0fda0d2c0170349251600b924e9267) (ReplayFast.packedGroup 6 0xddc0338d3318d61d741c981db0a9e18a4003919328e21b5415f8d358dca22a2635c0670c56088c2bf91df000f31ac55f800701f225ea699c40b0c1634cc2a78d3507b6337269ad417157d153e3ae8d1d06ee42e49aa934f0a9e4af443e870505f534ce31585b319b931aea348c6a9a5f0b145754d15816248e4045862a8587288c1618a2a999f23fc1574c7ba44e3712301cccf18363f9c7f48f6b1fd6180c7d6440b8682102c1ed88b11a5e16aca3891930b920abc3908c7a881734541a083d713e2418482485bd081534561a089f11a2934be1a089f10cd63f42695cbcb16d60d9452f4d2994ba2f241b28b689a47540468fc60b053522b62c688ac9a3b00548f24d1b89a21334298849893eb2f245b489f51775345e8488ebf095a422a2d0c5f90b41287624d8a1c9a2b3c8c8218fd128a2230a2b9ce531e123f642b98fec9a27133417d8135140a126257ec41315f9101e0f9840694b3098c52c4a3f809a28fa680c74d1a0101c612d8070932f181c4cb450f8a46143a2b4c7550ad1280629a8a008133160404c491992662462466c58d1199321e3748cb0848f091c6434d1183f244e20d1c0e1034526963ae89a49a1f1d4c8f94d0d80764c92683c08900fe00922a8c2270aa1340619094a299f718244ca4071805a01c22b9c0370ae51d26302874899e744646e24ced9f0e3e1420a8e468e6716fc3994bf7a08645948264a859cae402420a8ffe8a4f2fdc2938a84906f150c41b8eb719d729845fb8a6a99d314fc86d4ce7a0aa399420a904c98f731ec7824837906e3ad47f891e11e25337e009917c99bb3c4460d8fee8547337421282a299bb4144207905a99ab029c16c82e9804a067e0cf82e899a71854233801699a34de4148945a999f3c2c7868eed1e1e180c77d4cc9816e0a04663c8690199274e4e98b05063e2dea441c0ab11053316859909f085242ba661c2930c01318601e8c01a716024a5c8c29d054a00f4a6f47f18fe22af2326c64f0c991dfe1428a7a849b1dfc126489797222d9c2938b768e8350fc71344a1894230048564285912e0a14630824f0e81225e7098dd7049e225a219c4331cb648cc72a443399863fac219900e998710b42138ff4998309646f24cbf9be2096c7904acb8996486a142c2850826096c1228dcc881741847328fd108163c8a4eece25202a09a4876439b8a0a27741cd49df8a0a12cc1cd496392c6277a555cf2318ee410a549cacb15262aaa65ecb6f0cde4d8a561cf1f1f92096c6f742e985d20d6a4e3c13103dd1fc63f88ac2849b276418b89c6848f01d4123824d1921321e6438074996f01ec47c4aa7949e0c7c5174a9f802622a254ecfcd1f96109c7274a19953e286218ec31d13c9270654e89c0953f2a7c1b2835f154d2866513942f14312fde294852d17ed32ce0cf88f899630b941ab4bab978a296c9f98baa995b0ff44544caba0fa423c20c90708dfb1d4437e88ae99531c6c4f4853a85d30a4417483589823304417d4c5b8b1a184c621cc5d08692ffe62d93a296db238c270420783fe27620c4c0af052d01de103808d2916062403b4b31966229141b18b6c8493310c6f38f7104923c4a4e7c9cf17fe42ac4d94a618aae4c4412a851d0a3e2982653d37905f5329614d91250039328e0068538993b3a0c982844885ff0bfc82149ad935a10d264cc22700ea015c96c805e992f09bc1368b58991f3c6c7a68f471dfe008c796464d8c9a04da646c9152215322648a8c210e0a10d2643ccd9048a325a63fcc7f1fa132167128f5b04b64052621cc431ba609146e1476d8eda4e72641c26904ba3702180c301202932069e48f1118ee3fba63fcdf304b63c8a63dcc1b1f9531e61b293c08d57141c3554c75801a13d2371c6e3086931ce1db933a98e307cc937471f82b207fc90a813f0e3e452a637cdbb183637e25dcd0851cda10cc837426197720984799825f1c010986130826b1b752ee681c8f1f04c637ba5c7c14b028a009230fc425085a39a22d0c5a11956187a5c2c25f048e3742587c01510f91ca614087291a612c26113823b0aa301d42a84a1f8b4e1872285c50b0a46287a290c521171d287624a86b08d7f1afc50e4467834a119a559c01f1a75206640c8c6f1c750c76559831d161d27164e28b0f145e51dc5844a1d850e28222aac555170914261558bb91756144c52d42ab8556142250dca1b15a22af250dcc711436146c50e4c718a3e52da568cad10a2e2882206c40d1b712e3e2968a208d4b1a945c74c6f903238f2247c48f225d319e6339008869b0d345544c6b958226ec5488e951579319e7ff8411202928960c88dde942b289450a831b1431261612b898498cb15fc2c4868e98c702344584c619f2a3e3a3a0c7411c1d06260a28188912f3e1c20c8f928c07180c0508441112e014262fc9bb157a2b0453b8aa898bb171435349b5934e26d262dc8f31561315e33482f698a70cac7f748c1a71e29fc46089d894ff29fc6674c33821a30ca627c15727063a0a300c1e70c01312e0f39129057d311601e818c986330c413a4c4384b6093c77b4c41a66e0fec6f046ed8dda1ba43774c3f8daa45e261ec07b24c930de00684349867042c262807891b716942d488db1ec930c62e48766830f052c0c34c2f8f0a1e1c2664c2d8ebe48ba615c6a10de51b3e39f87310d9d309e2e39540984b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1334268899509e2465a538cf07075e3f62366c6cd1e9d274636794708dc7118c5f946118eba1b8a306c60d0c2125164a28bc090bb52f442e49918082264220dd0c908363a324a2c97b08c22e8248bcad508c6251a0bbc17703fe51ea394cfeb1e1e40448f08eb08d7f19f4368469d8d3a23fc35f4725a35a18aa366c8c3213d1a7e094891681634024a0b93e0810b1154229930d03b6079c9024053a01240642168e56800f0a94042800707ae0f6c2d98bb10082014c058807b191211ac366932b0d3e1a2c29782fd238a052448282c31a9e3be429190da8d3f021419cc5b3086502c602980850b6602c4aa58432816302140208cdf13a2024c02b800707ae0f6c2d98bb100a635ac3e282951162339a029c085000e0f5c1ed85b31762019c18a833906621a149de805300f65224739846b2a2602c4157869f0e4a3be46a7872911ae494454a89bc8e4b1a149de869f0b661ca454240b1a6aa17440588a7080a70214003833907ae0f6c2d98bb10d0a4ef4198804119be024c4a280530e490ce604285b306720d048d684339a3e18aa19cc6cd010a0f5c1ed85b31762010466f809300ae0d048cf829b0c1618ac378868b08661ce4a7a89f90f0647142598b2b0d760ce486a90e11e9e32341dc8ed888670104049805300ae0f5c1ed8067173611644cf86bb08652a169bb8a848d9b02141eb89d1000e16cc644846b0d9a2a124e8c085000e0f5c1ed85b31762010466f809300a60a6c305862b0e4a53d43c18a848e4b116469d8a848b37411472f4573a3520d02118c7590e2d02161528573010a08c4aa587610446300a2b9c0850462552c99587610446166a0d7d0831d1206bc76d446d86460c5c4e84085854a15cc236800300f602149cb8725053620de892846b261a1ce400b47258ae611b40018231000e2064a76872504b220dc73993e115c520de003846d0ae62bfc0018ca507b91b36892829a88db001c2b9823118a618242368085272e43dc54e86cd0bca17ac3d08c8919791b366b586cd0cfe2d92366c6092a02150c41b86cd07fa53dc2808782953b001c11888b11539166e69182fd20fe42e404b8ada8ae7337c11880070ae6000c3e2930d1a761c9414d860b1162166c314867f0caf1d64110459b9a461e842cd457399be08c40038c53153a18243c1857311523a2c45886ef0cae18a451ec91504cd195e66f87831d16182437783ab26ed15ce0038cdf18a610ac69d454f852a32b2219c33917c508c615282310006195c1988433235a088c1ee44338462000c32b833107ba0a6c66f8377232616ac11194710b8a1d742a78d35086908c632b80070866314c304823108da2d52118c657233e001c629843319be34ec215829b1aa222a417782ed279233ec6a385730462269232bc65705491ca634e896e8caf195c176803f068228f46ab800307ba1b0436485e50bd60a6c30586ef0f4223b438b8de90cb5195e00383411aae000c51e82fb07ba1ca436086c90bd6163446686590cae18ac35887170aea2bfc6a6472987ba1bbc3a486090e51217642e84349aaf001c2198d5705da001c6a8c29b18a644940598d21085635426a5c6290d7d15ce6298d4b1a423abc27385729aaf0d0451e8c809aa3221c454442b88564c326a7cef927c24f8c22e90bc99db33b4724841b1f2535360458420994b279c2a591930f42243c2e2842108d632926a5cc771c72109c7874d47906e33ec62949c193820c726a1c35318a331441754d3f97c62b6a23dc47b159127d64fa8a5c9a3b09c487c83dc995b348444393a2991b3b6474381af21010b0e1618a4c97c72a6456a8e951379299634a815727fd001e00382a493cf1624532449d893a43a22cdc9e705fa00fc4a2400b8b36191c005424d9f963aac2528fce806b09346f64007800e00d4656800317c616cc6464be3800e00d43b08cad00060f745f186731a3a19aa5f1c007195a000c1ee85e50b5600d43b086cf0cd62f8c68ec6ef01621c82656c007006a33742d983d7191b0f6c6b58bb097c7163465e862a945b406c7f784a9202900d60038a3d006a001c51683310e4201041ed93bd128a16cc0588c8c928b337c68e89450f892a065c68a81141a4fcc60c4a9597c61f0c54a4a2d9a7e28b403d80070536182c01f803500062bfc9cb83dd04e21bbc4798d43195a054ca7b80dd055e527c2624d4386620524012828b0e4135068388c1b1e5d34fe51680350006001c57f83dd0e9216ac36486ef170e322604594dc945b00d400383310cd500d60038a3d00691afe3ac8c88806b28b404280070d521afc2d583db0bca09c436086c915fe4e5c14385930c7e23cc01a849b279232b417694f7055e1ce432d4c8d922a29c6903862a948f04d49bc828f004928f633f8d22945b001c35f86c70bca0f6c3548a2d12de18fc01a849b23ce4f22516c6bf0d8b0a6c30587a0806b1b1471c8f19006a3c22362cc1b1ca628b47fb46bf800e1afc33f86270c5232321b0ca3d14e20d8452346bf85361afc30593d107b91afe1eb8cdc88171b1435f4115a15e306c7ad40078816001c3f691a90e5a08349cb811501b222a41ac82e3010a240a4cfc99f15b534f64d082c515f534e6533893d08c22a024cfcaf9058a267a19cc339128d153e3ae854f068d34de48884589a6723fc15f4c6b9e1e306c7f540078536102c8cf860b19be) (ReplayFast.packedGroup 6 0x1a5465d4b25964a2cb434d8c0a956712448ea8ab3283d33162a8896e9983304c2704cbd9eb2128c7b04c1b87ce257e8cd83de926f25a449b835f12bd14262848c8f075e306a213c5df26ee28da20dc41b084e103c7088e6a996f169c9c09152995b0bec53a86b0994b1b548c94a7d803a2eb2352c62911da1c5a32ad06f075e3cb2284cf2d18ee41ba26bcf37118641da254c7390d49127e79883af20e5127626b849d0952127a24ec49d2169131615584c50a110d5e0b084e10e5e32920aacd7902aa0d5c1aa86552805144628485110a5229f212acceb04a9329639b873f135912861768a75094131fe05f810298c73d647808f4900463c72630cd790a81308e33a870511e225ba60dcfb7204a4254011909c98330cdc0034c178e921e82609c7370e7e1d0c4d6449f893e42a253aca7526f12a9e3c1853b00392a4e5b3917b14b528de3738504842b190410a4a15884a104c83649b5936a28524e9c9d3152526d65538325062e28da2f0c5e1136a2caa606c11924cd2ea6476871481f32ea407c80fb1b45300e7288fdb01ee3772600ca1921052f8e69888c319212cae2f08b2a9757216c9424b7b802a3032590cb2106322dea582c321064e2c1252cc5b914b12e6e834906b0df2419a5cbd06f20f610648424a4f9b6212bc715499586ee26524a1c1ff10fd153e059854e89df13bc4a14a2f8d2a4a0a45cc8b9145e26a41908a4e970b33142118b7d884a43ba5bbc20303f2246a59acf73166a0d5a5b0cf7306ae0b8c1ad8b55804a07840f18064969b010c1524b3d8cea1a1c2c9439785d64de41cb4a558426331a4f2ca5516c20d7c59e49d7a8c6463415149c181f61dc24dac2910b25269e17b8d0305f9096612c82651b7d1b7602183f885470a8c82386dd208111b64d389b513ca0d7c4eb412fa2c604ba02fc01b00bd0c7618e846d13812d1e2d7921a96730ebc817495b953a28220f4c1dd03d2063a48bc917157d18be3178d1082df3f440b78eb2914f31fc4538c7f04ca256a4e5ce171e9e437c4e58f9684bf3c3c6f1825f1f992bd66d08af51f99094e1299276966716bc87542c18c7603a41604b2ba546164a0d5c5c9035506a621a88f10d4d017e00c81a900bd2bfe2d685f2953b183c30984f48de72e8c39b86f2950b4de42654a6b99e6480a4d9c1511845256e6f2825f1e21094e5c282529233244444548a799823702129c2531b811f7e48884528e4b21f44ad82ea8d9714fc60984ce8d8729ac5bb835f168d1af61c594eb182d180e2139074825f04bc59c8363172d0b2e33f82ca86c3180c1b08b7d06c62cca306cbab13d9180e1b0836506be2d32125c24b043d166e14387a08ae7428460d8f508a7b1a840458759123210d2262c8a714d512ae7ac8ea1094e3d82204c6cb0f0e1bba185d0d71f7e430c011902c84e3189c6a5424da04e42a484b80231f7104be8b18a4e80f718eca78400b910e14f2003c00d000e002c2cd810d0216131465b400b800e002c1ec859b021a042c65b812f00f616b41ed824d0616179436186bd121a2824342867f0ce639cc30685431a6e09c457980992986353c390430b800e002c1ec830b196e042c2d683db0a96279c8758d371a661024255919f235a46a440f872d07021322255cc6306822fdc390424d800e002c2cd810d021632dc03d83db049a1b1c301424d800e32dc085810d001616b418583d907b6152c4f38d37081209343928a84849b0d04301407b800e00f41268007061600f403d84ab098a32dc9c580248957001c03d859b139e32da185c0c919bd09360868c0081630c2c493407b83c6042c4bb400b849a166c003810b021a01ec005800311f215cc3689359139e0bcc9ac8a9c8017002c1eb824d0b3639cc4d98573277a11ac058400b800e166c085810d049a1aa401e87df1ad6002c2cd824d0fbe35ac73984ab0da11f7e2cd80070192042c086807b15fe0bcc47c8109098a33946988cf70fbe32ba57fc59b049a39cc03d80070216043457f8c81095719fc2a184aa95ff1a1461484cd025e23e2005c1531a9253dc2628ce500ea34c46788cd700163362507c00d098915ce34185729367001c01e805701260434085935711f204b4262824d23be43e42bf82fb0ae71a145d8424d800e166c0868a0f071a2bfc1268a0f233e001c2cd810b07ae019c2b9873108b2505c9f089b295ff166c50787ed26a9283e003859b0216043403d824d07ae283c47c834111622bfc1bd87350e8e3424390922d08b2353a57fc12d098a0bd2507c341141d2b8e4d08c1908c22f9a126c59b00f60934571932b1162300c003810b021a336454e4ae3849a001c2cd810b021a01ec1a08377153b131447c424d98060932301c0b7050204b417a424d8b360934301932a952b04b401246038b3609348d687ed06ee001c085810d00f600f49aa80c9233e15cc397872d0e6223e4097812d16da180c14e854f150b29ec66e49cf825a0bea301c8f90532177c17d85b126ee222c1c083d30fb2180a4e3d0191fde1094804412d825a271a26dc4db07b90936003859b0216043403d8341132a23e409788b11f96093463b8f048d4b1a9447649b3a8d234fa4cac8b119b1166e630800689573acc7f790151e2212ac63b44ad8d160bf2250c9cf136612b4250435391520d4c14d4545a08a15142cd84171cc11016306840489e3)) (q (ReplayFast.packedGroup 6 0x14fc24d847d140a0932437c0b71a620a04657886f28c125d65e28517182924be44a83c50c89246e497891a92d30cb460b494581f2300a127ce1f049e3e7a49fc24f048a36fa485d3a3010922564568c5d0b351e1e1f38783801a305a361cd5d057d128e1f380190d89112e225863c88370d7446b85f6803300643ae837707ce128c361841a8e7b06cc0da8e348d871c1461f441b87ce0064361875d08361a92361c4a300321d741bb83e70e121b54198919289470cb400c448fa74602cc17440198032123c1f3895f0d8e24cc11840198032123c1f3808b0e1e1c245e686d516b5123e00c848f09460a6496c91cc8947123c1f380191aa617a4479896e892750f4268448f89460f9c2f4890b12de09bc00c85f1048603b431385ab0e7a0f7c5e692d912de23b414c93b70196032412180ed0c4e123c624863d0a062d7c15584f718820f4c025801b0926127436190ae891f522c96c8299276e032444a88f9091e1e0c155888b018e405239ec49b167a131c24388f900961b0c85a8f3d143e382a361c3af0e7a3702251c7110a0e0f9c2f4890b12de17c4137801901da189c2eb83150f0e31249c69385281628045e683df0896108434884a31a961b0c537928313f9128e2518f8b1e7a42d46508e0a894724fc25194e91979128e71584a31c4124fe7d584a31f411e1e1ef83e70bd2242c4b785ab00320a643138bcd0e1e090c199808b170e304c334878711160f4c634849b0499242e089801890ff2d3c210461b8c36018c46747638eda23121fbd2fb053622a422d83f68bef0d7448e950b12862bc223fc5f706ba2474a858af129d6250a00cc01908fe0f9c3b186270dde1dcc37283790a72179414d828907be1f146e2863d0896314c3b68abe8ee71b9414c8cb08ec7306c23fc33507ce00642f4896f08fe0f9c00c85e912de0a6c144876304863a2c69088c48ec724740638af129d60d7419988f31d162674a8581e31a4221fc250d1130c8911fe14c8c868837171c1ef40198032189c1f385ab08360a6460f938b2a66257c36383371266179437782130462128423f876d122d11fea308729195a15d220dc0190c4e1bc41f3829b12be1aa4363833712661bbc1ef821308fe18fc22d841b122e191446e842b078a0f2429c88a9179e481220dc41b0bef314c635441b8cd633b440c8245199632dc20d90a688ff0c548e8861b056e14e222dc5f7274501c670c8e8920163e647a8804d00e10fde055845a80330f9c2f4896f0b5623b431383330cee084c00c8299183e4e2c1fb87630d4a13dc39a8cf708fe2f723b1c3e70c4e17a44b7801905320fdc19982130b56128625088cd1a151d0e7ce89e08e3b1dc479d871d1ead1286387938b183e25bc33b88ed05da499c25b80a5014633ac3b9874317ad0fde60f8677066609bc121831528c2342c9bc865307ee1abc25082bb2a0a29c436189e5126e118c4a243f7816e307ca3082812716108465683df07ee138448580f287ef01ec024d50519010066199821307ce17a44b786770b5623b41378627053601241fb86a50d5e13dc608873508fe05240a8801887ef01241f38333042617a44b7826f119a0a6c4b786770c4e16ac685814902a212dc67587730e860fdc00cc96b1152062400c80ab0ec501261f385e912de19dc4b486af053609bc49f80491a160b9c9bc896b0d624e8c53e493f87ce17a44b78677066609bc31385ab07fa24fc45482ab25f61914673857292d30f9c2f4896f0b56189c29d8507053619dc19985f104de090c2eb8315127e342c9bc86b112d225d497d864519ca1ca24bad3a303121eca4b4c927125e25a44c48975126e52ac4c6493f866617a413782ed18d20ff445492fb07be0f4c1fb8bf4925f24fc49d8a2f125d302660488a29adf1d9c13c4c7b922e191463d88a29adb235415c4d699d7a3aa475c8ed300463b5a6b3c2330049359617288a89ac7329c2664559815e0a6a082c1050ab12ed67d683af1df5264e4cf8a99137a50b443f8ad489231244358471f9326118c5d68a5d176a1c7c4f74993931624f44c9871f124d12a625489ac9ac3156c43183151c39357e1628af695371c4454d4d5d852649526acd191057d2d46134825d1b791bf60fe8b510df9355ea20897c9aa30bb44434d4f881e3caa087c20f021d352e7978c7720e1351e91e912c9a7f307c1754d3b9a3e0a6a126cc63075e09348384c6398c63cba69ac36114e1347e60f94609a13449489547cb8f964a7a246d2271a421232681c0c71901304e6a6870f182533f614c811299f726cc5c34cf7919a26cc6854ce599ca337a679cf091fe6098c6ef4a95844e01d415a823305162a52678c5df081630ea61acfef075e3c42507ca0f28c11446382870b0cee3312262cc351b750aae155851109892f6e1d78ff0847b115422980e70479251636186ff16f119164a28bdb0c8933ae4b788ed0cb5339e357953b0039339607a8c0691873c3c4618fea92270aec47b82b90e7e1ce446a812912252f865f081e791aa44520a3cf13203a098c6f340e18572076c0f380e1028d135e6e08cfd1e89020604084d699bf36fc63b8e068c8b19149ee49f781c627da66ec05b08b133662258d7a99af0ebc84f447f919a11fc32d4c0ba1420ebc7a846af8e621aba466c2ed11992b4670590b519423e2a285c50b15a113de39784f6965b) (q (ReplayFast.packedGroup 6 0x4ffc1ae80cd014a012404e8401099211bc4fa409d925a195432e8531177603f404e86fd1489012602480fd150d012632a849b0cba12d4298850901fa186c37e8fb51ef20aa457340218032001c136802105320aec05b832d003a019c18a88ad089e0a0417d82d30092133434f8d1309b6341c43481f11902542c48e8af1260e1daa024c019000e0a641968cad0091113e003832d05da02d41fe8c93089d02d604480cc8043008400c800704da0074456808900b20a6c17d8a47099a02d40758c6d115103ae14782e31a0d02d614d92fb057e25ac14581e303b615ca010c019003a001c13680890d9a0a6c176805900ce153c010829b05da153c12188c502720cb41db83152a1624745788d57125a0c2468088d92a0a0f144d980eb016a03f4a1b46cd85364bec15f896b0516078c0ed8149025615ce02c85df2a760f4c5b6872f0e6e44b4282864507020aac55385728c87542c48e8af1125a1a540ab93fd226a1d34a2044e58c8611fa1fdc63b07f5123e66986e5274511fe9c0821e87f71ce431b83fa881f27dc272845487f70a6c2478455010a067c4fb43018112023422c8301183e27da00ec01d07b90fde45486e526390c06136829b07ee1b94147931f1a0d0ba660f84e4811f0d7448e950b0ea61f0c578401d8032007460c8335003b11fc00c808d003a1d6c29786250aca44b49e6871103b2076c0ee8007048609b4044883d19b2231406683fd19010236047808d000d007600e801908fe0fec003817f030a021ca3980190c52189c00e847f07f6001c043829b1506172c3a3873900b2220c18082e929a90fee31486271506172c00c8059048609b404486cd05320fec225870320123fbc2078ffe8d9b172c14d830108962312180c73f0d9900760068019003a001c0bf8185010e331c00c801d000e021c23f888f00b2189c31487870c8a2064a3483011185007600c86290c4e11fc44780590486022400e88950c8a206462487d91185223e1368d1c88ff0064001826d08fe1d6c00180590c4e18a4044912d0aca07640ed81dd107a223c497483d80b2189c31488190f0e20f48894467a71a119c89749138e16308a23fc0190006022413686270c5211fc14c892f001a244a497c5cb07f6031a489c2990032000c047809104da189c3148067062a0aec44a8645122612a43a5875d0bed244e3228e9111bb2474a85835d262e236244ac019011e022455c80cc88ff0064001808f01220224136824300b2189c314829b111e1e1c00e8645224a0ddc1bd847e911f1cfc0638a830d9b0a2c620807a803b0a6c31386290f0e19148928819003a1b3240cc7090e1e26b44788ccc8f0f0a6c1e392fb11da123c88980e313ee067c4544773a4c20a24945459b801a166a24ccd3d15b9124e2638493093112de48e950b15e224b40ab84b7113e22643cf87e102ea50543b54763a73209e232ad441134116969cc82790f8a267c56a84b10b231d4c4c940f99ada244c4a9408191e63dcc0cf8b548033020400c820f01f20f9c2d5922d1ce61e842ef88ad26ee537439787350446020c96c948b069e222c61e83df0c164a8c1e98591072e138417d84a3896a4dfa040c019233e0f9c07c80810d8e0bbc3d08c3b0c16448c227c49b065703f46a5424d86f2237450c408187ce02042f880f90f0d020600c832b233e0a641f380f9044609bc12185ab0f424ddc3038099049a02042688cad2a0a34d4227835a8103467c93380a52546020407e8fde8103499c05292a3183e128c24d826f0486195407e8763150e0ebc0408c6f1dde169451f465581fa1952126c3e7003203e4111832b05321e842d5937704de0264126919f0bae0c5419982fb05a61dcc6404783875e4a923b9c91d2a162bc43b587e1113212de9dc888f1331093660f84a3096e126c12182ed04991d8e79490771bf23de42d380fb0505186e1d78d4e8947010c199815287f70aec6b6888d0e7e0fea195c3e70d8a03e600c875b245a0f9c00c919f065603e43638a9b068103e607c938b183e0a641f380190656467c3ad862709461bbc4998773045a186c3e28fdf0ec64f243c14763866e518230dd211257e0ae207cc3e700320cac25189330d8e467c3ad8315053608c42998d2101f21f141ef861b0ec503e61f384a30d8200643ad832b1266467c363829b001a10d411885331a420a2415b876d157e314c70880f9128d128e1f3895f065700643ad922d07ce17a4195896f0532006460f85ab0bd223b413782430eb60ccc33b886f045a51842518b868f0729b45a4835f16f1128e2f8912d03b60ae4681432b8032467c08983e7053600642f4896f0cee16ac476875b0e2e14cc690826f225a075c479929d0656128c6a0432b90320cac568474386be2d22251c967126a0d7c4ae42878e8626c200cc3e7003225a400c83e70f0600641f385f10eca16ac251892f26ee1e84303829925b22f341ad8287112a49ac29f83df079a136447c898d029213224c6c53f18760aac24e8361211524be497801907ce0ccc19b8222925f00641f3892f12d30ddc4b4492f894600641f385ab0f42537460f8607125e14e446e886e925f128c60f801907ce088c121886f0f4209bc04c8765053226344f2849b07be24bc20d925693cb307c437946119e232b4a82825517b63c4a4c6c2230eca307c121886f112a16ac9bb88ad0a86) (ReplayFast.packedGroup 6 0x1542f4896f0c4e00641ed81710b664b8c90d80130bd209bc12182fb28b6359417282a7077336746d383b91e5e42447bd8ca11bf90ee649b84ab043a1ee43e982ce86af145c2968b8a846f228c0d8c917201101561a0823702e200642d98279008201fc02a862b115a181c30581b105f60c0659a8d3e836300642d980550865028604784b31511023e26e84df0e5e4fe202ac019046e09e403f83d7008206c403d8171062a14bc17d80a10532023c02a85890577033460f80a503130bac900835a80ab14bc4b782e71cfa01542078a5501571914671408f80320f5c0338315018e023c1808644814314bc313807f00ce0a6c10980eb091e028414b8189010a0b9c73e80ab0c8a23746718554853f1454524423784da2d640d8c0190b66090c03d849b02e206c413c809925f60aec315811b0de21f2c29782fb26f21914173803191ee0a640188c8d046d00c614f8031006e38fa14fce9f006638d211bc29f02861e4c3dd821d046e3d5c2cc8f52853f3b7c74f83f51dad08de11b821f1c7e00c474f4237843a3cb471f8e9f1e9a199c7ab41b1846608d400c85b300f606c411b8045053e53741fc429f8eb623b4116423780f600642d9837b0536182c14582b70c56164c3ad8cfa842b1cf43ea41b180320a9c03d8171076606c414c92270c8a312414f41b182e2084c17d8a95053501ee00c85b325c610cc0d8823702d200642d9921b002a004c971817105f601ec3e28d6512de47ec8ea82151e2101ee2d9921b00264b8c3c086270f96486c008801505f60bac2c4823f00824de403d430f9c222514277407b8d860d5c03d8bb0846f0d040d8c33303610856759901b1156404a0d8c0190b664b8c21980190b66486c020827902e2189c17d81b128b6174c1f241b18c3200640b892e30b66486c020801104f20a6c00a82fb240208543a5870f0eb61cc431383a7133a1bc413c8227062a2ec41db87630f960c3c1f49539078a4a7411b81b10f4e1c7c492898912aa24ec09f8c4e861f13f488c82ab049b191486d423788ca3acc788901b0772404a0d8c99d05f60b4c1268bad13fa2c7c0ab830d0fca1e7c413823702ea10dc0d8843a849b267417d82d31a2e0c3c8f7824d1526158428f8863146220bc4d5424d8a520932187cee721e2129c873424d846e1f94545830f146908de433879f104e158421d89af127603d45918178842b089c03a8b3b0aa211d415b8b8682e311340a782ed00324714227844d042a54440b88007097616cc1ea85e5046e305c00e824d1a31085600c844d0976113c9de8171185209c4003804705da0524354849b0b6618ac2ef860b22462f843e291d3114628647f18f691fba3f942df8214889f05c41a0444d992a0062225c2331209106e88984018c8a40221e1c905048105c600c82ed02e20f0c2f491c50b66281c11b83bd08021e821e1c17104de00641768333066a0c542f485d7238a16cc50382370f42026425b423789ee33aa0b8c17105da006411b83d704da47142d98a0707860ef431584018c16008a1e1c6af089d092e6f18f0f1ff20f0c806423784f205c41768019140e100411b82990e02008e7d78fdf1ffe3f1c0119012846f011c2d98a0704f2471414d860b27a213dc67582370ede123c27f8fdf1ffe395c80a9013036b06d46a2421b8aca2ecc2b34171889601fc136801907ae019c1768333066a471409c85b3062a281c071950b15e22474063892d02ae05c43cc87e1108e1dac741844f077a18ac2fa860b04362a2400e841a8437086c48e950b11b2113459483990b82191c25b86430b3221b463187b50495113e27b85d519d5112e199833502720c5413c82270552100611980e28553542c578891d125a313a071c019008e47142d9921b05521b7435794dc803b22b49bb87df0c89006600c801d04e60d148c980e304461c1438583f7801a1b52071c019003a09cc003817f068a464c61385ab28e2456c043808d065e060c17d8a1d0802495c111801d003209cc1a291930b8a279c2d594710a96001c043807d011a0f64071864503d71d6c9e640e3a61a34dc3ef81e303d6038c4fb842107ee04d423344018f8a15d434f896a87db00944418d6c875351f483840b5a5f602d20bbd50b02ee0d721a2c335183104264fb84588143182c0758c8b05d500862a7829a803b0f7400c808d00320084398801d0142060c9e68091000604241e286052a0219143944109803202840488003010e008439893cd030a05fc0c185cb0c0a1d1c02c801d00f653c4225845103de06943028747115a540429f86cb103503ce0d28a3681430064003808904da0084302873f00b20074a8080a101e60aec00f8b6d026a042417d42bb8112341c1458d6c855352744d940b59a1220b2050c021003a1814a8093bd0032001c04482430b961ce402c807b018e112c46282991fbe0cb459a80fc813b0ff405a40218032023400c809d0042021c0c2817f03060074a80860b19920a6a04ec0210032024400181831901008600c8007066a0082024ccd71e9d008600c8007065a09b4121801d00ce0c54044802105de0bcc6918c3b0cf2126c14c82bb0b6254049bb85f500922ed492b8a71013a1fa463b878307523c34781880701420d141f6409d9e123fa47578a4b1f890126a8091230b624ddc2ef80b70cba1864a85891d15e219540ab86950e9a)))) (q (q (ReplayFast.packedGroup 6 0x1944568184830f319c32a80510a5a422a0c2c7a10c160bdc4d38e3125224a8c933835282cf00c413e803105ee04a403288ad0f2e177c2f7890f225a075c2f0872482bf11b41938b30815b467c01882fd00ca057c1118031279a1cd40c2808700fa082c0be814f028a32540128e31030e069439d80ad11aa1f1483f8c53025e059a0c3c5410acd06160c683e728be32520b3c3e11f91057e105877b00ca22b4018820b0122063c0af818d2902269c0c38e31051e31844f140658eb615b43ad93cd00c903e603e817d0e76156401240e3a07a40bc78f81ad2065019629780e30c4e18a4018806500621d6c17e82f7025232549008fd10e2e15d429986eb2a55038e3138629006222c4032c75b05fa0bdc094806500f70bdc17e812916ca0ff4a30803f0f020a6c13a827d0bd2164c172897f0cd10196900822c804f00c48cf80a3004e00c400c875d0d4a16244d285b301f20bea013c031065e0cb43ae862701460ddc00c85b30e12329401384b305f64da424a945b09a626b447886390c6e038c3228ad5049616444cf4027804e028c17d870900620cbc196875d0c4e0ddc00c85b30726001c0ec81db198201ec0328645122e10ac0718b8703520422071d4711f62228a03dc01f00360b9c60f82e3119e34cc45440658c4e00642d980310eba0e4c0ec8cc103b6075c197832d000e009c05182fb0e12141c03d91cd051e0b94012896f079e1544032407b80620e4c0f8832f065a001c05182fb06ee00642d9887d05d651c4071807b25aa35b2071c589065e0cb4003823b1146358456a407b8532001c15b807a804f028c3848031065a1d743788377003216cc0088013004e010402283b3119e14ec1be837707260a6c0eb87b3224a116c14a8bff087e0f1c1a186d50eda06141b387f30fea204c3dd821d09ae3d72070d4bf12e9028e00c85b30062471497b8a07008e0ddc07082992716033438080a3065a0cbc17680e3000e0af40b3862b0446100c45183e50c8a16940114167a38a4bdc50385b309ee1abc67581670c8a290a070c0190b662dc424d8031238a4bdc503804706ee0cb419781490536001c305862b0de213dc357875d0c2227e41c98d210dbe076c040841b0c8a0ce48ad8aad01c10ce61f292d51c360afc2d2430f92e21ddc4b2835f12810a7e5e4845f17cd09c622f8be714ce0d945b9424f867227ba11ec7a9148908de5d28a530a322e720eec357053e29420c2cebf210e42445bf8f2e82ff3b048448f311bfe3df41ce811f10e505c61e3863708a5059e1e3845281f30bac9bc8015159503867a790e11c2e28a486a40b38cb204d40404085a71603cc29f4051927a185c5264031803200c419a805101f202cc364808501c102ce2d98c1703ba0f542bd801d19c5021601880f90d82014419b8019010a4b8c022852f09660f5410984dd0e024e2c60f80cd02ce028c80494bb094102160b882fb0e1200c407c86c10d9201441a2833500320a6c0bf8ca3121e2d3c6b282e507aa02cc042417f8e120dec3e58435056e3f7c3b68e1081f300c49ac93bd04e2177c00c85b3066a01748e9862b0c160ef4a738051068a05c414d92e3008a0bec07c84cb26f24e2c59a40f9a77a12cc1f28237130215ec0ed938b26d5014600c85b300620cd43e2805d0c4e24541bd869d02fe108402885c3121e0a6402280f9271608fa0bfc75901c317943524051803216cc01883350f8a01741bd86270d3a24540b883450842243c31f829b0f8a1f2c21582a70d52014415b80e10a5e1db41dc40e19b3a1bc432280e11b4e251a070c93f049e32dc779407ba53a1db4646892a80bb18ac2ef88ad013254fc16f40518512329a018c0190b660174020921b00a206140bf803107464f3431587350c16331c14d403182e20bec02880190b660174020921b00fa06140bf823d07ae05a4018807b05362c9c9bc87dd0c8a307c207407b85f60a643058a470c561f7426586450e1210ac1fd8cd308a500c60b882fb003216cc02e80412436126c028807d047a0f6c1f487c506f6026497d83ed0c56191408d82e7026a1bc4a34803080bb0fa411e805102e200642d9805d044651c41ea81eb24aa1b0c22c87c50801017603d805107d208f40b880190b660c544a4925523760f94187829901c21f1411b83a304160ef4a6e85df267e01749b5430f91460a6c305862b074608dc1d187c50cd61b0c3e594f50a160c3a1f4c019047a2ccc03d822700ea05c417d92d500ae32e49aa85d10b9a177c94f8421150908f61998050815744646e2823c810327dc488911280ab404437c900a80a30d0402a826f048600640b883d501020ef405590091d663fec7b78f111ffe4d2c67a80508673284c4ea89b10a5a278436d8baa8157015413780190b66020431580990c16181c45683bd07aa090c1ed81710caa247405583b30672307c17d8b6105d50ce60408339003102ae97195050cc63f0c8688f611b4e438474b8415117d020602a85e900320f54137824307b625bc0408433076614bc73e83e90426033438080a50146303c22a80ab03dd10ce040801900aa0f541ed92e304de090c1f4cde5253a3c447b685e28103015400c83d50bd225bc1f48e7d0a5e0ecc2d988ed0c4e09bc1ed85d702e20c5404082fb28b6132c2838433019a303c0068a5488670a6c22d80850c8a369c646891a87d3) (ReplayFast.packedGroup 6 0x177c5ea829b02ef4ddc60f81ed0102093202cc2f5053601941ee803d00b20c0204ac87d057a4a3c1204023871a14fc0eb8426803b0064013801d25c6348a00ec02705de0bcc00c83bd062a16c432e84b9097e0ecc34286790bbe537431587b117aa448c14d83f9003a0ccc1968c9725f21f7c066809502ee019c321802282ef03f40c3817f006f152411b401d80320ecc01382f30b6219e42ef8bd5097e537414d83f90d0a12e417783bd044600dc00383d72a8a0074521403789364b541f288a3006e467caa28340806f31ec2d28d6902ee00da04ec09101390a2e64a82f480933b64024909f094a435202ac52100aa289a12acc6526fe28da127c201264603fa0f3c361093d063e12a8a61112e149c30640558a462b62013c027031e015431386290eb2093c15d4055851617942f885ab115a1e845ea81e7006201542bd81d72546269a02ac28b0be2079c2d585e5115a2f549bb94dd031e0ce41ed83d5003a01520f3c377182e1d8202ac18f076617c401882fd093612ec26080550f8a05240f340559f9a3f6c8088de31e1e401c02a8a4086730a6c00c876105fa126c0218c1f03ce02043e2864524ad0a2e12786d0831f063c127c90d0061063e0c786270c52195a0c7c2fd049e5444367828b0ec20bdc094833900864b8c14c81e70f8a28b492b8d25031e2ae459743398d8a1b42127c7610c3222b42ef854305161b442d5805d17aa1f1419c94e5000e15040b78d7908da093a19cc54305161b449988a8f0d9e280c3508c9529ca31a4003830f94720f7a185c46d00de0c3a0b3d091210e3cbc4558ebe82ab05540b389b4860f16cc64a921b010e0632174c36905f90b063138b6e857b537459587248577245436985e515690aa61e38d36852b0f9404083d2851f12fc61c428b8be21b42138c6750e0a1c2c66241a383462b92136d38b05d1038628780e0815f02bc6a140e781ce3e02125c74f0d2d08b6190882e843b1b9c1cd421587321772109c6e713bd07c63078c5a836b2b5c54b402f805e2d5a0d7c30b210506b62d581a58bd2164a0d1c3271a59063e1e48108830b0e3c183838c82ef402c0d98fda82cf08540d74155a062398c8259057036a414a0a1c26f04da0f9a08fc58505810476275896c814707fc5bb403f8eb614cc4264037991e35a401b934b0f7a1e540a1811f023a40a2019c3dd07ce01647d14027804e22b40198019014616cc17d862b0c0e182c14d8c1f2716011459a82ea806700fc01984b1004e088c1c7872d02aa0a6c305862b0b66057e00383e682ab0bf4456938b0532010c59a89a6804f00cc013954a807f00cc196803e81f307b4605403f80660bf4aa5803e806700c401982fc80f71034875825280cb29a41f34033806600c40aa80f900ca0554018803300f616cc911805d008e0bdc09486af11aa001c88a89050532012c7918af51c5a3f4203dc06502aa00c417b803300f622b40b3407b80621bc417b87cb26f201ea032c155006600c403280f98f8a3f42032c14f02aa019401880f9115a150c4d3930b0556417a07cc031006603e20aac06500620bdc09480331162052c0a78c9513a605543e28a2d0a861c3c38486f11612057c1bc8f73194a009403e83e682bf36cc4d3863f13ce3c4483f839108fe406a0aac0331162053c4e98c9500ca00c407c88ad0a86269c24e828902a903e6149837b029e32540a582f702521f2c07c89a713ce0f9a097cb391e3d02965fe835a806700cc05240ad8bbe4ddc5f440a580620bf401fc2f7115a04a4175803f015a03ac14d403f915a04a417585df2716499c14c80a502be4a8c3d08276806700fc032803105fa32540a78213093618a491186af0976011c37882f7025204e412192010e2e1d2c39a812f053605dc0c2818f1e0a3f5c7278fcf00660fd20c7c18f0bee01fc1eb8645091e114a0c2ca9512d505de4b188c1125222e423181850a463a22097cc95029e084c02392670532295436e82bb014a303c2c48e7d0ece4be203dcf2320ca410c0d6905c807f01ec14d806500620bf401f8151093604bc17b81290272068c7e8818f00ce01fc6838a470516131c48e850729d605da0c7c275044e063c15441a38486258c4608929030a118c603407b80620bf401f8151025e0bdc094824324ce029414c91cd10de019452a849b00620bdc60782bb26f21a8c26e83c50c8a012201fc065025e267431486270de200c417e82f7025204e45b2946100f600fc387827d04ea17a4113945b093a068c4fe8bf9189e2c7a0d1c963118222e40c285231c8639e474d81ad1d1d04be0328031012246d417e814b29020244314862705ee04a4a2282750bd225bca2d82e5025e0a6c0c79393052d063e1458d66825f4e2c3f783c30f6614ec3574065a33e0192056c6c504f90196032803105f90196032812f015a00c445682f702cf04a445882eb1fa21f140d1828924ce0a6a097c031015a019445685df02ce022403f812f05ee2d940d289b300620bdc094818e834b01fc04485df0bde0f6c1ec937717d2131c5448da4825f47140b3807f011200c40568065115a177c17b8b65025226cc097803105ee01fc0c7c27702bf0bac0d18240825f02b4044803116ca126c1218065115a17bc3d08a8f0102181c7b98aab1a960c3c097815f04e201220b3c03102ce09f20c2c929017e22e20b3c1670062)) (q (ReplayFast.packedGroup 6 0xa6e2458540852b13442668c2f0a7e13cc23e8c428527083c92c4281a1b2106485f416d82da1c6c14c8037090e25ba0b6c4b3048e4b8c2c094f88003044c140808b02da0002141cf971e9e0a0c70b416d84f20a6491c8c9680030a0417d871b259e1bc412180ed010609e4064829d07ca0f9c64b8063004a0a9c06e8a4705ce24042ca83b10a76139c14982cf02da3c4480d8eb3202600045bf42938f9e1f4441c87b7043e3a842558f59227a3d82145cea51b5a01341454231841e460c1184245879a0912145c7c90c3a36b2140c2fb04f20a0464b827902260cb419a831501ba08cc47c82e305ce2404133940d04bf01dc0c780fd04be0b42140c20f230608c414085df05390a06a45811304f2020c1188c99164e161c16c42678b66006212fc07715024f0c4e28b95172611c44f042598b964602126cb1f17f225444fe42478966486a122c8e329c508961cc804f044908de26c85cf0ca21a9a118d2d91add07a65e8845d17e5077e37281d98eb61c520e1c019054906d6a028f3a8367021c67941a9986209f20cfc8db1e8500960318024832318f4286418791da08c20c1cdf91fb21dc4794417f8b3e188c8b5914682fb14fc2494177902e2e7a0b6d0171e224b2c6f2415fa4fa320c3a0415585861c842918ef882a323e49e2412f85220a7207ccc1d298d02ce051924a812b187c04a40ad9242028c52d409d83da14fc1244097944a06446de82451b9502563018e70810f2d447064085803e12045b64081a7b625b203ec00d035101c60c1800680bb216c4d440599392276a013c00d0f09008612f8259197d0076013801d0042020401385b1003a189c382870b00b201c4010805d00fa021c183407d80fa009c00e80210b62189c382870b00b201c402e8a9b06f63294aa587110a2219dc47092fb1a6623dc2549539156619141498299283e055203ec01d004e16c431387050e160164038837b194a244c1ee40718cde245416d405d800e009c00e87050e1601641bd8ca500ba0084aa588b106f61c2c31387110b62144433b88e10f964bec92088f72a720a6455f854524362c3c145405d80b20dec00e802712260f92010c05d0666009c00e87050e1601643138bdf06f6329402e8a9b02d2006438885b105de1a2c288867711c24b8c90d92fb004212a40208645283e228c50d807080bb0074013801900b20174382862717be1c2c1a0851111c20d1a02cc01d0c4e009c2d8807d010a009c00e807d0102016403e8087060e007402c92090f8a01f40138a9b0e161c14388867712de025436a83791a62091c6488cdb17c633bc551851b075d025602c801d004e1c2c3828b0924121f1403e8a9b0e22025c7e88c350e06405428d81b4810f009c345801c80fb016419b801d00b2009c00c91010b620bbc345867725c6486c0098041115246ec0ef4059804e007431385b100b201f4042c66f122a1794133407d80b20074013807d0103189c2888677035a09da03ec01d00b2552c013870b0e0a1c44378865d0f8a2654652807d2202001c4588b091e0a3f247e98fd51bb63aac7b3859d18aa06cc39987b50f76295c3ed87f502da33e4596836a80fb1c143858995194a057a02cc027003a19fc00e80270032016402ec6270b621a2c2888677243606b4044827880b3007401380190b620d04177868b0ae24b8c54f921a8067007c0cf8296804719cc377401d8046009c2d888ad0bbe30ec5ea803700660a6c00e809d2a59007601180270b6222b42ef8bd5006e00cc14d862b05e2448c61d890d0c0e537400e805d0f8a08ec02c807d02fa091c50c8cda80fb1aa412981e9143213d47ec8fe31e0e45047b44059804e008c2d888ad0bbe2f5401b8d3b006500de971829a8067008c0138c3b0b6218ac30388ad0bbe2f54a6e801d05360bd405b828109ea00cca96827700fe022459a83dd14ea0bac9cc81c3111900ce01385b129ba18ac3038023187622b42ef8bd5053602dc14084f5003a00cc16f81e303b6330c4bb83e680670a6c17a890d00662b3403e8087060100ce003840d000e1f140b789bc8047009c33c8685093600742d885df26ee18ac5ea80330486520401184bd2202130c17881510292142489180810c8a467c07e8a87118204ba011c0270b6219e42ef8bd5053618ac303937729ba008c25c84bf07661ec41fc8059233e159c2b28c1f271607643978081166a13841e980fd030e00dc8454059804e16c433c85df17aa0a6c01184bf076618ac25c87b102ed008e01385b10cf2177c5ea829b00464e2c8cf80330c56181c24d805901122cd41954059804e16c433c85df17aa0a6c9c58c1f016e0a0400e82f5006653741ef8275012a1cbc1209291072e2232011c01d05ea008c2648135004e16c433c85df17aa0a6c05b82810066090c9bb849b2716016404480b3015a191407c4059804e16c433c85df17aa0a6c9c5803329ba1a1400e8275012a1d940c282408047009c2d886790bbe2f5414d80b70502007417a80330d0a12d401187650536009c2d8937729ba177c00e8c1f2716021404a808904e900ce013868504460164880814f006501660138685044616c433c85df17aa0a6c315860726ee007402c84b9097e0ecc0bf95450ace15940038c1f2716076439784e1052905fe01385b10cf2177c5ea801d0d0a18ac303822300b20ecc25f84b90f62) (q (ReplayFast.packedGroup 6 0x1dc1d28721034e3a1466d8fc9072a27c20d3c3a50e42322403b83790dca00d41ca8ca50eb61c3c3858fd301b60aac6bc9245034e085c89243958bca2c621c9c5110b920bdc172896e872318a4313801d0f2201dc64480cb035a2d7c0c38b6485330a6401b801d0d16061a1c5c0dd1201079e03b81e687032da43a88bc886f71674216911d09c50dae3f3855c86af09cc00342eb973640f481b86f520750b8e9d7829683b303740ec403180620a9215dc01704f9061e0c391ad032213dc06d808d00ee2f3400b910b0681061e06d80770462023413e81910d5e0a6491c86bf235a14bc96c91cd134e1abc03b948d271a222c9f082e30a1622c482b40db832216ac06d87590f82061a06dc19103e20bac14c86af247201dc31391ad011a14bc96c91cd057617a40d68275291a036ca138d7b20aa0d5c826841120bd0aee04685ab06f60aec03d846b27c23f340aa905685d7189c8d685ab011a01dc5e6801705d61bbc1a042eb8b12061c4f342a981be0aa215dc07711610a0e7a782eb0505064615d819107021c3c1b54381844e01d4384870f04de32943608d4c86d7089c03a87090aa20dac4b742bb8e121c3c0c8855112de0aec113807506d7022c62b42bb8322089c03a808d002e0e420c8c7090e1e0e2c0c886290c4e0aec1b5808d07010dae0468bcd194906461c5836b0e1e14d4384808d072218a43138113179a22ec14c8ca50daa4edc3608190872318a431391ad0e1e01dc6108340871702341bb880486d702341b5827506d602341bd86bf07030bf43878395093601dc07691c5116249046f990611eea22f4821437b8b56171c4e8919326c60b021b5c7090e1e0dec478801909820dac4b7437b811a2f321bbc00d002d0dae0458b8686d317ec88f916e86cf13841e943579d0a40d20b6c16d27c1025604a8bb886a74aec4594347a7160a921a1c01d0de50ce660682a4865702343c5829922ad0af615e8bae85170a2c165430f8cfe1d646544307803a0a9408c926703190c060f68ce885e3091c2598b7a85d7169c87042e38e42317a025c0ed11f2012c30e42df946e14fa16dc60709e90b6607d861c859f1e243b4415d8db60d8c0ae42bd8eb2179c2f68ba8852b12141c5417b8e5e05ea145c933174503fe10080fe850f5084248425fa2ba0a8211ec277000d08c612180070819081e11f92fa840b0814103421f80de001c6f24207878a208495f8458840b0f143988d4683e301dc93a81e7800e044a0ecc077000e045a038d19f00e1060ea158ad480e301c40ec81830292240c88141dd83fe0e840ba41d986620c5403b89bd15b62b545118ac9290a2a620c7c30f07cd060e5a68047003105b603b898706464f8a0b3c16716ce07f44f64167840a081a09ac00d153904ae8529095083a428208dc42f0c4104568c790de81e714c423e89b90ad61cdca1440dba732337412040b583ba08f2050c7531285013655786ad15a9005e19a80018226000405a826f002e0a64a4580c9003200dc1ea94e31365005e05a92d904de0cb400082ed0086090c18a807701920a742a780a10bde17a400b94f724361ecc29d871b0229005e2a7948b25b2175c03b80ed093626cc025824529c6039c1db83d5002e067c026898701b61c6c5d485070e962c943d792831012301206dc76503e2164c47980fc81430bb414e854f0192010c107811701b6240c4d9812b0142161c2c080f302ce15041a740a1a3064b6405040b5800202d402180c9003209e409a8c94816b0cb400082ed008604e4121831500ee032414e8279016a04d4634946102360f9c03b899d044e03b490d857f0b2a090415388fd04be1bc40b6901b1e2237947ef8fc7005a0a1c2728c4f193505b616787d10f6e087c7ae8f2f1ebe22147b04135829200941f24115831e150c857811516fa436a05ad2d904f20324176820f0462460c64c85871366028615e82d9110e475c2a0404d83060ebc2624017a012337c38e804d1de60ebc7c34001866a044c000826f0bde17a405080170196006414c83d525c64edc96c948b014a538c47c80b512de05b4a468137159622ec329887e816b1e849bb860707024ae45654017802e000413780ed05b5005e000829d014217a42f7826f04860c5419682fb19a202d438d9475175223b428382af0e5e005c96c8bff146e534200bc2af05f60a7406585d700ee03b41ea92d929161384a71846b002e23e409a89cb05c64f8c4c387af164a4a0c5a940b5853a17a42f782fb19a2090c076876503b2067c14592d9016a031c5ff82950bc228dc26781ed03cd02d612188fd055e02d439c850503da14fc24f84cf06c1076606583d524362b2c96c948b29c614fc41b82128143028400041678eb62ea209ac9cb211e41f457e8f2e8143083c61e88f90526467c2f485ef016e09bc2eb831505f60b8c16982e7026a164c1a781d90032189c9bb83d525c60284916874b02cd0b6e80d8f111bca32847b7416780ee0b6c1758be505be11b40b342eb81fa152216fc2eb2892226445087e1100645cc58e8b03261228ca16dcd290a922e820ecd2d9053a1854309850503b20a4c8cf8541099a0f5416f82da85d7298c5a28bd903e6031216fc0fd20fa423c539907885b703b44e542c3a3ae221c29f417f8bf205fa14ac5430eca0a5215ed2d90196083c8c1922f022e0b64396931d1205) (ReplayFast.packedGroup 6 0xc3450482d305f204e48db42e1811a232a15cc319021a05140de838103fa092c1c387fd0fc600049db8227061a0b4c01c92390c6a18e410b8a091101092e0868145007200040ec8e84842f0c640fe810d028a06f41c08001070e20043fc88670fd6085c97d93b7055e09fc144862d04961a545e482b91476528452942b98072000444e928728ca2cfa125ca5f17964a1c5a14217863204340ab8145037a0e040fe83870ffa1f8c3fd889110021eac3fc822711260c341898a5f17960b4c39388fb0002037401c82a706a62d0c1259465178506f60868145007200040ec8e850f160e940d68227032201dc4f781bd16d1052e3fe87f90fc61fac1a88312821b2c4c0a2821700021f2c742829b0072043419989ef066a052a14dc14516d1085e0a28039021a0ccc4f7833516262da4694814a828b00043f6800100720cb40a241ff8cee1a242c941d981ba0ae20decb1311262f1a0d4c6850d9d04360868039000205167489455257a413c0c2828d028a09f43d082a524ce307ca7e414592620074152410d92f604344f78b6916260c6452e810d13de07ec0008b691626055c0a2880126122f243e58e8516823414a6680ef178e04e48c44145821a27bc5b48a5d007200043d5801d11fa3a145a08199028a052e4a88bc6828b007408689ef007217c40c88d6b179222dc5d6406180c21232086c03909f6000401c8077096206a45a08b1316d204e40a2814b029e045c52e8bad0c5a18ec5d0854d021a0e040de8bc8821b0004470810c837b07dc1b786db260614ac1dd91f906061caa0d4c077003a23f208bc44b12d500e601c8077096219aa01cc117000200e40c28007000200e48c281172a964af40d4827f114e245c3f84039837a001c08b80390d5227c45618abe837b001c08b800103b219ac0de92d90ee5076608b80012a964af45a08bc906c629720ded32b1d0906a608b91b10cd600040b3c20f03b1045e08b866b00ee00e43548340822f045c00087ed065e2c4c003919f02ce089c97d8645127d059e01c897b13de2f040378c9c822f059c03b81170cd5059e18a80011376045c3358aa914ba059c5e0834d0f961e2c5a08e85035a3e249e186ab156d059e08b80070002460c3354117807200043f6919f122e085c55e40db8382164a01cc0390cd624345e3403980021fb45e38e73022e141c0f880b701b62f2401c800101ba297403b8bc702ce14fc2a181a9037a48e492f827f0f1e2d020d4c08d25b216242c68583090628dc215917e822f036c04681a9022e29745e48b6906ca2afc798825b1bfd06f631a86ee835330b45e34117978229742928bc881b7036c045800d01b62f1c01c8001055e172491c828d0bd62dba06dc66b178e00e4000954b0d8e036c086c01d28e9036e006954b0a722d8c47a83472a6500e65e38abf0072036603b80ad800e057a01cc90d0cd5005e43d889c8003000400b897b1a5e2afc01c8bc9121a5154258919f178e1d2c05689ef1782297444e8863045a2c4a01cc01712f634bc55f8e910001005e52e8039000246b403b89ef002e24348d4874b179207cc5e38b13106a2f0200bc017157d00e68cf8000802f49fc000c0d9175a0034589801716d20f341e18bc70eaa00e4390868b03e2032403c800104fa09d42eb8227136d01e600681ff021604344e7807881b3005c5b483cd07862f1c1938755007201dc390849b1626055c4a88a5d03e23a1490a840701962f0432e81df01b62d9200bcbc9007201dc1e18bc70e9a005c5e0816701b227641e78a4481b3005c5e083c3178e0f34193942514b9005e01c83c3178e023408980b7002e0f340fe8a5d05c20d94a548801175a1eac1a785070a62163c0de4017801a00e404681130e42020c107811701b230f441992d92916529c378922d069e1cbc00a818f26fa005c0d44015802a0a6c27043cf9a22218c1168b00879b00e41e3c07713dd0f0e390879b00710dee2d684bf0e2222b416d8019003a02341c5827527320f7a16dc00d0e2216b416d4085810a431c20b90e286ab0dec95488ee8067164c14b86e900650b6e1b6822329ba0b6a15cc289222a0ae4119873908d232cc1ad41e385120d540f18352877307a45d643b187622c144fe43b1964227fa10bc32f152202844dd41a3903a46da02cc1a300b227ea02ec217125a017209bc4b9026d0e8e34a933c874327dc22a439d80ee26f205cc0b900d2003a1bcc37912ae23244cd43799abe0b141bc439b85924c021ccc1f7193d024e0468092872719f40bb4379951a2b8414cd3cf10c6226c3a9941d0d2a1ae474a427182c221a414c41ff801a30ca0c8c67f04e1046e3888190810b109408d4015802a0212098c51d03fd02be09880ae8497151c125432ba0461af203dc24300f50af601e840e855706b468a429980ee1f5a138c335057905760e688e6813f1494949809f02b907fe0ff8576834b17bc0d2421783e607d40fb891e835b023467e41a784ce18aa03ac075003a038e046811301b70a6400c4075803a01dc8d6808d0c4e1bc403a81a70be206b413a867705ee0e4c06d88c105fa4de47428c9501c5036e00e827101b5069e00e879100eb18a43138075147a00748d682170e4201dc04689f1034e3f247428cfd2399085e195801c834f007404692d880eb00748d686290c4e32240d382270b92456c03a82c0834f))))) (q (q (q (ReplayFast.packedGroup 6 0x59c039856f0b461df48318813078210fc220904d003a312408940158f2207c404690611be600a482a83e507ce00ac83181ad002a4b6481a932b081a3c8c70893e10b3a012c0529263055100ae82a8597011a37cc01480ed1fa20004214905f24463aec0158985069502c60588a0c812b37cc791904920aa013c4e0408f8d0a023c1e5852f233e44b42b3872f0e5a12d426184e103c20254078810d06b2193c3468171a5c2164a086c679072e0bd2078c2ef06b203f204ad12d0e5e159c25a91bd233e0a0c12380f1040a027424d81710682050c12183a9012a46345cb8b91021905c62b384b5225a1cbc8de874b233e091c32e852f01e2081404e84d309360a7c0008a5d118208340b88b69000206ec5e4429fa84e275a141d22d011a159c39784b51849091e25f8566811f023c25a8566841b00044ec89f3070a27aa0ddc32707321fec44886a906ca083428c81bb108908360788bba83cb02341f341bb8936134c8cf852f070203c40b8865f064e0e6440087f70f5613b40dd813b08ee210c3df8d271e2105c65b58bcb1a564a6c40087fb0f561fdc4488bbd0a3206ec27688450db204ec3209107157503c629880f082db2eb4371898a82ab090c6e28bd2813b007400ac015011a48b4967820f0e5e1cc41f283e7069e16cc1de93d11116161c0468113187a011406483d3048e2db200ac09d0e5e1d7c3ad801d041a088c0aa808d0526044ca458c3d11f200540c79389051e0ddc17e4155869e007204ed22d003900ce0f880218b5e367c07383db00420ddc04e8032824f00047428fe0813b01dc332403381ce0f6c010837701924b6401985af02aa4f84093809d21d61db204ec3db0b5e179436086c923a60be417082130139049e01980e707b600841bb80c925b216bc155816d0bca1b0436482f905c2084c29f812682ab039c1ed802106ee032496c80330b5e05540b685e50d821b2417c82e104260c020b6c9e721d6333a0aac0e707b600841bb80ed0b5e0554875828282ab039c1ed802106ee032496c80330b5e179448686c10d920be4170900904260554674402181ce01dc99581711ce617c401981e502da00849f341e582e21bec0738e730be20f6c96c80330b5e0bf491184bb0a020ec40f690571e4a3f4c6fa825b27c105c607380c907b6522c1ea85af02e243aca7189b305f905c607383db02e20f6c2f480e7006616bc0d281e505fa4b648bf821324460d3c14f41e583ca22b214fc71b024d05c696c858d25c2269a093c1ed190a049a097c00114ba2da45dd88df053e25f2073c045003a2562019c2e50b5e0f5400e8033053a0b9c14880e70e0205c42f940e787aa0b9c98680450b5e1bb42f28cd50e02039a019c5e907aa4c3402285af003a046414e82e7025e00cc38083a085cf4c3448542e587aa11ac2d7930d29da22ec90e8c890e721cfc05489110906196c17382e518a20a721e1c70120990b3e73290631fa20b3c82a435586ca215a167c42d00010aee3858c3684c7098c1aa42b3857611ca128cc4d04a24a22114c22905661c9c18940f791ca0072004c0f70b464ea430e87bd00120b3a1d8c7590cfa205c0c38712874b00047e8439586521a54224815704524fda1c8cc3d0226522c397801511f10a3e147871111590d860d6923886a701dc48b435180021c0a16ccea1095e3d82095c02d1dc50216042812a83df23f43e2401b803607ba0e4c1c926a503be0e480ee83ab07240ea42bb83921de2138c1c910e1042e33b8689122103ce0858278804f16b4013859281e303cc397872d01e109360f8801c83cb061c9714021848601dc00383150041076603b8f1700ee0c8c18b89cc82cf013c16c410d942a0432096c73903ca444a02fc47b0aea0a9c02f410f8662552a06ec5d7282d01e6577805f83b201e4138837d02ce09343c581ad074a1f2c06e8077000e083c0878875141e017c47c812d05ea426c17d424d86fa1e2c0d68077061e001c1a088a682cf09c40ec807900ee059c1be89fd06460b420eccac900f32bbc138837d049a076406e807706c207c41d280c901960d445b2807904de0aea1a8c6890cee2402126caef04e201dc1a8878b035a0644126435184e22bbca32879b06fa01dc1d882d084e32de43f68aee801b0034138434d801a0e421a3c00d07290aee00682ba85e3003417842c1801a0b02186c00d1225017e006805e825b00340964303801a14f217cc00d160d0b86006885c8573003420242af801a10220fec00d081507be006887c837b00343a440f181e211f493d4125824a09f2093d0db219a43bc57e8f5a824b00340fe8125153a179c5044125801a207c324864b0b5a450c62c8c6503fa06f4053827505d2010ca268125024e00cc46582b5086a07bc933820d841e08343b2424b97de2fec5bc88df14d907f6006824b03f90a6e006824b8bca256a10bc00d056e25ca0fec5ad18ca17ca0dec0a700ee499c622807729bd051647f9238822f07cca0c410d9c063cd41d79074803f004c00f811680730b4c3b54001842e07f45188039028a092c53f81fd021a000414d403983fa06f458b400180720004984880110ce2c5444e94651621092e1e3810c83fb04341e3814503fa2da210bc10d0f3600e20fec00105720a3401c810d063205140de838103fa092c1c387fd0fc61e7410b8157066a0b841578227046a) (ReplayFast.packedGroup 6 0x2b2203ac09500ea2b3c00c8085157e015491a839315ba0d9451140a58eae0e7454c9483144502561be807727cd02162ab808327c1005e3a681f3002d01d6039839d1ce62b540ac831523fa218c3ce87e3073e04e418a868515320bec34d929480e7015455f40718eae155c0fb837d00ee251c1a992370abe1f1443087cb0f4a2afc43b8aa4809f057494d404b81da1f145578abf0ea201541df4037a01202140004033803a00660278075009616c400c8033011a06b403b932b006e4b641f284bf061a0d3c13e82310bbe22b487c8055014a01c40d08c008097023496c8019011a013c9958033009609f42d985df035a01dc052823114321b441308b0d15b501c62d983bd1231013e01981e4809701dc00c824d030e03da00cc08d00660f9400c80e300e20234025837701c6099ca6e83611b8a00641de888b006603cc025808d05f60ddc071826729ba0d846e288ad0bbe18ac01990811b9e4b649708a19235245c43978396809700cc04681ad0096006401b830d07c9012e2d88033011a012c13c82ab192d012e00c804b051e16c40e783bd05de16c4019808d035a02741f28c3b0cf218aca6e89190f620d840f6815527c206ba025c5df03f900ce02580190066012c363804f0446013c02586c7011a06b4196807307aa027401b948b0eca22b405d859a80e70064025404f8e161c1433b83f712dd012e04681ad009e012c0458627028e03c404a82fd05ee04a403989e7021a354c0c4410d80ee0432078c72f0b8a009c27b404f8b5609349bb808d009e4b6431586070a0622b4155948b0192032c9958077013a03c417e82f702ca00845b28b2f02fa018c09940f1813a16ac3158607115a53742ef8c7523261a3c3b282750b364e641ef80bb96363172027c09d009e0b6c04e85ab26ee023417e91c507be171c04692d901e20b7a027c5ab26ee02342f4827525b222b429f8543132e49ac1bd821d05f9003e0f98d1110c61e7492688611046217c427889b10922a8409d813d0e9e148c34988c70cbe1984594933b2892013c2de821308f2210c41d883f001e2054406857d01760f041d683f308ba10e2109d249058e0fc410a41f98416285a0f3c5bb18fd074e1908116838b0c6400a41a786d645ca0b7c26b04ae0c4a02aca23034e01548cf81a70a5a015428395450a0e0c74a88816e8353007438d41a78352069c56a41a98352145c29486250a5e2b1a0d4c1a714421d6c2838564834f148c511415d838a49220a6c74f02ba05320bbcdd904d209746e34175916205be1a0801482cb0f7c01083e482c74c648fa855c82570c84532403b807604aa0a8c21906d1052624d8286828f17ac1a3413380220912097c37d0655049e20c85a0823f18a41604113a61a43e408f40f58eae47cc4358803027e147c0fc8557256a0a5407a811282371d3c918411390c621843ce87a502ea072c0dc41098ce61a0c48040f785fa08345b240e1a5360d9496288b681bf4df434081a707cd020e04680df247e058c0b28150806b1d640bb8ca8805300a400090090106038401a86450f4e41fc8808601031a13ec1eb8917261a11649949416806b038400080292a8a00d44c8811281c3020c01a83d700024024014823d01c203dc0848113a0fe2f1a084d19f016e01049be898f0aca074c29782470e62114c09740f780ae40243228c1f0579038603a82a48107023401ac029000200d4880907f04fa10345604035831a000413e840d010500a607085af07b600a45b8818d000205bc4f74029805203841ea83db00020ecc3428a0b035200840f8900913de19140b78149021100a607085f107b653948cf8035005103866b580e12a2204cc3af83050af61b448e093d5075621045d88541122a0bc40eb898f0a0a00441ff84f881c3046c6b583ab1762367c1eb80e10226103448b40e19ad60eac5d883d704f9020e0b789ba80eb16cc0009009010600740f381ad011a367c96c8075013a53742ef83bd1116029410993e10a7e07b41248127028e03dc8ad40838b66007404181ad011a486c96c8075013a177c31583bd14ba4a8c10980e10a7e49fc0934247811a09b2110c01d172101c68e28070841b010c0f0c24d054906f63e2827d04ea172412041bba77a18cc31b8374822b2e1408a41a78ce2244463a40f38342044ca4592d9041e2efc079919f1ce601dc1a0807702890686a0b827927c100ae292802a82d71d441c481a082cf0cd42c5414591620052091cdc51f62116208dc001201104360c3946081e301dc04693bf0225025638282ba80e300740d6808d115a177c00c91010b660ef450381a706ee24645798145069e181c0de92d903da0d6c1f2815500e228649f0908280971c3c38886270c520884046811b0096306c039c34d03e1012e0d68036805b13346d282fa8057072c0b58d5a802b00546f9808d074a00546f9802d20860f6c82a802b20c610b420983c31cc900b6016801d20c500b61d380151be61864a31841904da413200ac01500ce229c0259055002a410c7918067114e048c3de880f0b5200b445283af08462fdc82f860906da4e141e840159fa20054830806707aa0252025d04309120bfa016c24d059d0056016906320aa175c03383e7002a3c8c1318c551cca1ee48b48c47078500b62eb802b802a0072014d0551be60f54824804f1e4600b47e888a701f6)) (q (ReplayFast.packedGroup 6 0x1e7458f84430642505408b4079a33e01ce007816c8033003c4c584631759003e007831500e601dc4fe8323064e00343cd8bf8801f02145bc887914da2eb45f98523010a2de403b89fd03e601e40768907002a003c5f5808317a20ee431880d70ab6218c42f879d1052111c95883ef163e055ca1a8179027a04ec112833105322fe2007c08516f2003c1988bf8801f01dc4fe8a6d175a2fcc291808516f207cc00c890712121d4c007816317f619743ae8ca8810b01dc4fe8a6d03e600640468bad06fa02145f5809517e60b443ab8523002a1ab402f830f06ee2fe432e8162812b023403b89fd1ce64b3c5fc8bfb0d264c241b288b50ffa175c4248c7307c9021604a808517e601dc4fe808307720c0c58f80a117f102560428bf314da2eb45fd8c79010607a2042c08d041e0d3c91692cf072101d619a801480e74cac5bc40718f961d0a035ca6d175a262c05f832313160b24100807300e21e343ff929b07060e645fd835f17f201ac5a4407193160b24100807115de01bc07f80d517a24c34067824312720f24103407380de0c8c1648bf30eae093c0e8922a80e3034c4444055817e2eb200fc98b01a62bbc06a8bd125ce2d24483890914da007c5bc832d2362552c5f9862f17f5007e0e381cd1316034c57780d517a24b9c5a492fb044e489c13f8a6d046618ec00f8055019e0df41af8071062a01a45f88109171e0bf2038c14b115e53345fd8bf9023e064201cc19903362d245f7888700722c7a034c37d27dd016e486805e809f013c27684e91aed015611a92fa809b0b4c17b404b80660a2a01fc23900b6048a01ac08d044100ae0468b90801b288c01f800d137a00d4564802b06ca2abc54c94ad121a2b6a015c03f006a2b24295800d137a04fc03a894703f6234c4688ebf18d20ff4025919f15aa04c4a3b862f10c62184552879d0f4a22dca1d8b5d00562a640c98197032a02fc05e8ad302e652b497088f3110e01a405c8adb0dde2cbc3ba8811008e3ccc9ca8f28809700344de8035159204fc75f803f00ea2abc0258aa5009a03840cd8ad31aa24f9c7e4404d8f8a08346a481e2809700fc00689bd006a2b2455787510a5604fc9f383ba807f012c5578a23001a26f401a8ac900ea251c01f8ad527ce03d201fcadd009a01d41a18add144600d4564804b155e00344de813f00ea251c18a8a9902ae00fc3e28071012a03bc552403f95ba013433f8a23006a2b2401f8ad30a260c5402a806b8dca02745d1405580962abc00689bd006a2b24511813f00ea251c0fd8aa51c2221448fc404d809600341a0800d028a012e56e875d021e2b6c1c78315144600d4564919f15aa147c00689bd027e07740ab8a98801b288c03a894711a6234402a804b154a06640068ad5030618bc56e92091c220212006c055233e49c402a8adb233e2abc3aa804b1c222a940068acf0d2600d45648075128e07d41c38cb510022b743fb81f9033a2b4a025c00d159e015456d8693006a2b2403a894703ea013456e806b15aa19ec6aa8ad3062a012a035c04d15ba0034567805515b61a4c01a8ac9233e2abc9388cb4809b013456a9209155e0034567805515b61a4c03a894703ea01c49388cbb0cba00740ef404da41200d4564805500ea155c28f807124e2013202ac00d159e00d4564807529ca2b5428f8055067a2abc54c91fd10c6212420f8ad326161f140d84055954a539456a8075128e234c46883370c5e0d0c56e400d80aa539456d8055233e2abc0068add006a2b244918a98801b01541058075128e2afc05f800d233e39bc70880711cad015602a8add24122abc01a8ac915aa147c03a894703ea47f4435880300d630ac938812f1c1201c63e587c480d748245578ad5006a2b2428f91fd10d6200c03a894703ea0c5419b801d025e07bc704405595aa3444435880300aa0c541979309155d015656a8075128e23440fa88d30c5e2a9401a8ac915320154237955515b64f5c99c927080ab344442f884f09da2b4c025d339006a2b2428f8075155e0d9403591ec806b00d418a805500e24ce44de403580aa01c44de820900e62b5401a8add14463444431889b0fc6012c56d814f065e062c5678a9919fe40848b9407180e62b5401a8add14463444431889b0f3a012c56d874f15321a5422183210d6a074a02aca23006a2b74557807315aa012c9389424809700d456e8075128e01cc56a8203157e245c02a811b10c221ac3d288031446154c552890d155e012c94d8ad300d74c2c3e2403580e601ac33e8075003a00d2035c075128e01cc56a8203030601ac4de8a2324122abc1a980a50a0e01c42af8abf10ca21ac05f878d100649c494b9023012a2a32052c68b00ea06a2042c8e7157d01ae03a894700e62b6c48b8abf00aa1bc4345808500d6126c86d90e11e9e0ebc1fa909f09664352042c07515aa245c74a8a9880e701cc511852f0109025603a89470f960e6a042d19f00962b4c2988add233e012c0428ad2809701d44a38abf155e2b741b2819b00964d243d187eb109e0b1c56280e90c76489c92f827f2629021603a8abf233e2abc1b28947010a2a9498587c51fc1021605f875103ea031203ac075155e0b740428add0e9e0e7451181f300ea2abc4728adb113a218c1168a98810b01d48d68aae80eb01d403b837d02e901d67398095002a2b5404a8075014a) (q (ReplayFast.packedGroup 6 0x944934083804a252a040c025133501f6012896c80f300944a74077804a24f203ac02512ad01ae4a68025811a01d403b806b03e20ddc1f385b52202009203bc00d03e201d404680770012008403c90f90ed901e604683de80ef03640064075a656005403a879b00ee07649f3407580ee509a039c6990205016602c845f1251016e1998014809b02fc0264047866e0106023818d00820f6c3688d6b131d011e023805b07b6282c5a3405d806a012402e825b279101765278e0a80930b6479e4025811a4b64a4580c9019601ac1f28279004a01742e9864d009101c6266805e80d700241bb406984ca4dc2031c1771c5d017602b806307c9016e88086d08037006c11f4055841a2cba027c00907cd013622f92c280930e2c120403b8076454a013c0e70549007e03b8306803b18cc889400983c216b4363800900ee0ccc073803500c900262d686c7001200742f985c700990076004801d0066090c00f4009803a00cc1ed804f048640647888de52012002402a8e56803b007436385ad06ae078402a8049004e17a4032404986ae00cc14e81e100aa0f7c2e380b70d8e16b45cc805b00ba4bec0e091250b2607fc33c804903ae09542a0404986ae007436385ad225a1cc415f8c4b01ca012202ec6c7003a0d5c1ef805b0a0e0edc8cf83150cba175c028891d2a161adc44f87ab10961e7c99d88d900ba023ca828723039631c202ec01d0b5a1b1c1ab83df0b8e016c8cf950b076e247432e85d7062a1adc44f884b2676236410291250f3e019406380510066075c2b185e100025434655874515e203f407d81570d1631c449b405b806604540004055803a4df41a780e680934bec896821b031e1cbc3ad84a309c1009e9678293245a0d3c10783df29161cbc2518c3d06cd007e4e38702803b00cc0f08119009e09cc137801d008a440406682ef07aa522c96c94e326ea04dc47c401d809e17a4137827300660a7436385ad07be007417792d90a9e090c019832d06a2007c65582c301fa1a2c476808b0e1a2dd411b8c36803b013c2f48033053a16b400e849b065a19e43458d4b0b260a4407e401d809e09cc1ef85e9048600cc14e86c7062a16b432e85d705e60cb4013867711da07fc307828d003e1c3461b801d046e012200ecc3700fa1c6434883c50a0e0072013c04f065a0bcc13983df0bd209bc12186c7006616b462c937f0eca009c024805525f634945718d39010202c4a54930e80ab090c12c80c714f21c0a027c6c70b5a2e64003876d001901361ab83de803f04541a8401d80ba4c3c04080b306ba32ea00cc0190b06007413789a6803b16ac152803521f2059200cc5ab11fa16042c181a523a1003e0a086b280172c7c02a8beb02b6016c5fc801f001a0c7c00c8bfb0016017c5368b7925361ff43f1800f13161fe43e6822915de4a2411591730ff622443f588010f5601341b2874d121200749858b490db6154c943834905aa441c0a8401d803e003458f805b17f20c7c02a8beb00322fec005805f14da2de494d87fd0fc64a2411588010fee003c0268365131607d44838bef04964924276804f02d602fc0c0400b963e01545f5815b00b62fe400f800d063e1a541b9801917f61d34007898b14da07d4483800b13fa01bc22b91dd00d249342de85db16921e643f08847109e45cc26a82d312f2221c36b8bef04e217f4924400ba92e01545f5805b17f2007c0068b1f063e00645fd874d001e262c53681f5120e24245f980710a4a058c4fe81a705a218bc32e801d05a60cbc5a4800b05d5015603589fd096229b400c8bfb00aa2fcc292805b17f2007c0068b1f063e2de402f8073137d015603589fd00b62fe400f801917f61d34536800f1316082ca4b8b7900be01341b2929b10021eac02a8c7d037e073409c923b00ce4cfa035c071001e007c006806b233e2de2038c00f003e00344c5806f02d22c7c00c8bfb00b62fe45368bf301061974095406983320dc4194806f0e9a07d43498159249a4774184896105661e642ec85db0cbe034406a87eb039208542ff9286809b0134536401980b6007c034920916f2017c5fc8a6d003e0034192801903d62fcc04e89be803300640f58bf280d3016c00f800d001e27f40358b79163e01e4007801f001a01ac5bc8bf90532021202dcbad00d22fcc00f805b14da003c4c584630a4601c45bc9237137e0d9418a834317f501c6536806917e6148c007898b017e007c006805b06620cf44fe90ff0e9e552c5fd4069a9ca007c006800f13fa01aca4c8b78809b14b45d640398a46041200fc03917f2007c5bc8079009a27f4196919f17e609ec58f404d803e04845bc4039803e0cec5bc401f803e01a44c18bed003f01d45fc875500e21ff444d803917d64c6432e87e3003e0ccc58f804d22e501d600f833f0029007e00f807517f1007e4fe836f00e21ff440087e3003d00e60528bf900e21ff43f18801012a0dbc4fe801f801e262c53681f500722c7c0ab801f03a902960528bfb0d4217c490340a58d421bc405c816717e5025604a833f0d42029405c858b17e502e65fd8a6d003231e2052c33f18550256007898b14da07d45fc875500e22004433809504162fcc039855f013b148c5d6409582c20ccc9b340718eaa0df4007898b14da07d41cc9309070e54140388bfa810b467c5f9408393fa2fe45f9889d10c6) (ReplayFast.packedGroup 6 0xc5c570402380d62bac57b8463001e001437f40198066038417e802300660a7409a82fc80270a2407e400f801e012c00780030032004c01280f90a7e4052012ca4d172a0064292807d004a009c00c80cb0032235c0078003020a034c5734025801e000c00c802700fa1494012806711ae00345b480cb029a00bc09c930b159a0332013c07d16d202fc52640258032003c001803300fa2e545b480cb288621943c680728033004c5c6400f804e00fc0128067149a05a424d8b930072517c18a8b0b001e2e5400c868b0061003e00994eb11d623a45c6807d00660034292929925262cdc43187e31136034434c869500da00bc08281d102de003c1884025949a2e4c0098b8d007200945c194eb001a01f4a6b88630fc6080c585805516d201161018074804b29340228013172653ac5c6807d0072013457380d30049011601f802700262e4ca758b8d00fa00140308b7301aa0114526404d80fa009c01f806116e603540098b9329d62e34022c7c716d100fe526800d0072004c5c68b9329d6002c022803f14222e0c349807d29ae218c44d87e3009a1ae49448b0a809b01f4a6b886310ca1e343f182031616015463f8b68808b01f48f892f113c100fe5c98a111726004c5c6807d0072535c432878d10c6226c1018033001a2c2c41893d70746175c5ca865d02f64bac95b8b7321f2035440586bb020d00e600980cb1719004e5b4801300720004006803f010202d403e8a4d172a2dcc5c48b93017e07d43a680d5058e066c1f5885310aa216444d878d104a20ac3d6804d020210f4222934904ca09a439386f70d6500fe01c8033007e044c0028052807f000401c80b5002600cc006804501c6031c01f854100b245742a589dc80b302ac14287d8808b2ae4054863b000a011201fc08b040a02e407180c707ce01944f385ad1a35004e01c8001006600343af805900c6022c04a8087279a15942bd80930a82076c04c80130172038c1f383df09e229ac01f401380262ae405481bb074202ac01f40999272037c1ba84030259021e001803d006a01640318095031d018e001803300a5016635080390ebe081415c803300060112021d417001900fe01a83d50efd00e6013806300022e54526852d00fa02fc0fa80270066002ca728b930e9a198c01f8b3700724c2c0024039807a271a013c00d02ea000c03e821f13c100965b480bf0071000601981eb2a4e009c3838537004a2eb452e804b0a0e1d6c4f780b3233e2f1c5b4813f0cba00041938c9f0eaa32ec40087f9080e068c34887270f561f340e881cb186e06e447080b7054209fc1588ade804f549c29b8025175a2974025850703be07ac4f7919f16d23a142188bc6804b009402c8027008501663ad87150dc21894690825e80871d6c01287152a4e14dc6d5808b00864f340734043a4020bea012c04b2a4e14dc312875b0cee010c0138dab011603b424b805923620a8c0f5912d01ce076c04380250216444a043d09f1dba533c14040838116054a040cb7308be01f2014c03d0051011601e8a7a80873484388829c807b00f40199018807b035c72b842d201100b680c901b0dee3f7a00cc083008612b40168083008a00cc025803d0b021a1c2db8019068200cca3a809b16c653e201ec083008a00f40258064805b1a2c29780330e3614d40bd80830086011401e818d099a0cbc17d802d26f2058406891550101020e01980e4810302f48044077806601c203ac52303cd01c602180e480c714c4aa24061878a0584030404d83ea013200cc5ad0031015618f8250807f0d8c108402f9696073408240218232015200bc8f302e100160028069006600fc00180b10176467c0108007001a0b14a0b8081010a089c0438063019e01d411d8425274e0e542dc802e800b02c48cf80030a9602ec0028009006600fc258829d02320a5c04d80c5001a0b140408077010a005c03a40698066009a002c03f000a0b140064005801a00140019339017602141948014808f0254152403f801a02c48cf803f1abe020a01fc0b1233e000c05d800d004201ac4e1806f019e2b8423089a315da00fc06e4021896202c2001c003121a02c2001c04700d22434001803311fa0d1401086a9053a37f4038828d001228247978a59211901c617d92dd26f201c2034c003006623f4023890d004203f43ac867f05962e8c0bd947513d21b7c17d8c4b00d205240789200808f00840018033041a011a034d0f90b8e02646ac82af0559011e07281c28043011c001800900660084152404780060cdc003815f0019000e00180f3000e0054034800c8083011c1f1400381e60104001804707cd0106079804107b903ce07980f7841a03d601980e503c103ce079829b05f903ce17e85ad0ce623fc0d588f681e31a7c02f4093807a024a077c2b5120103b6019802b0d16338402740e9a7920ebc7f7405985ae06d2012c02500b1039e0128d1e804f009401340e5804a2562071c02507690386012833881b300940de40d7804a039a068c02503dd033e012837880a300940284031804a00c2066c0250615032e012811c8193009432a40c7804a24c2062c0250931028e01280a2817b009432240bb804a267a05cc02524cd001601280048167009449040b1804a1f12052c02515e102760129504812b00949c5408f804a542a046c0251239022e0128c1e810b)))) (q (q (ReplayFast.packedGroup 5 0x16e15382e280b30614000405580220442029cbb70001014600880c0809f0a9c047404d92020002025c2b50001011e0088f08808b0044788404180223cf201fc0111d3900f60088f18807700447a4403180223c32017c33500190086196800c8037004479740179ebe004601980e1002e004417a4017803601dc00b401b806a01a4027801105f5005e03481c2802301a40178011002e008417782ed00ba00d4019819f00761ef44078243053a23f468680970b924eac15b801b21d61cb4651402f802e090c01a8c088043090c01a840d04a617240198119054a0a74010821715fd008605c82fc802f003400b82ef0066004417688fd26f21334358800a802f005c008803504ea08d4010864f0b5a00cc06d402185fa004401a8275046600c200bc00d006a09e40a1827c8023004401a82ef05da005c00293c90042474463b809701d100869e4803518ee06cc0064017802200cc17782ed04860cb401080e902320a742f485ef002e334434f86b10139008601a8ba6802300cc008804700410046008802f05f9004601a827d04ea1724120801101e9005e057801718a100c60198020805f00d40068253081a16b400c90ea804f023c052808d00a20324a56809c804b4af40004023896200344f780311d2200cc506808508c6028c509829d03c20cb44d880a70172031c04f82fd04fa0e3409289d50d1a17a40eb80168003008c006802527f60002012caf7004600340138025067600060008ae6804f2bdc000802f004e2ba2017c023001a0cec0178af6800300fc57d800115ee009e0198023001a0644013803c807f28ac020803f13862b841b28023001a0cd44a88af8808300fc4e181c515c100fe5708023001a024401f8af90636008c02d800c807f17c419f82cd008100c69fd800c804f00c4013403d80962be2013c027005e2b9a013caf9007a270c0138a76807b01ac2318aea806300f4018802f0cba1a2c5778a2b15ce343c431889b0ad22b8201ec0330232008c006833300730bf405c81e08063009457d402f804a2bec0118e91001900960358a2b15d6118c0128af9004f00cc011800d00560a9404a8ae10142270c258833301b100962318023001a0d5457c8ae709620cb4570827b1385008e01c82430046009c0878afb15d6270c1218027004a01bc0119499000a2bdc3a78030804f009c57c4025804e01e41218024804f00bc0138039848612c4011402f848600140178aeb00d62bdc3a9803188c60114515402f8486467c011402780d601bc4e14025921a008e0118001001e01ac0028afb00664064575803d14564a6c1b280bf0a5a20040db84251fb1008e007800d0046) (ReplayFast.packedGroup 4 0xb433640058002002403480110a9600cc0f0800500be0112002c4d1099a358c9c280d1006200fc80c8047007a00b420c817e800303dc00980010066001400382fd26720bd4aa5890d053a08f406182e900ae16d452380550015001e009800e800b00040098033002a4ce400b829d000a001c03f82f5023203ac02d4005802609f40098017002a00142bc802907c50056009800100b2014c02584b1006608c45c0940d009a0032009c001065a0cbc05680208003004c0008033002a00ac10680271ad6020c152402b802600ac00b8033053a0054000823102320bf417a822f001a19cca96807f01d6016c02e402b802a0004013c02f068a0cd46044015800200546b580130da208c4006952d0112263a00dc04f00b9005619a80030089003e206827d001900060009427008a00049dd800f06fe006a000c0010029005e13b8042800303dc00b802b03c203b4019829d008a004c0138001003500ae00b80690022002a00bc03300560784009940d0cf20a741a080d7093601840208017024e091c01d402b805600cca068013053a046417d88cd0d3e0d04683806187c609e4030805c80570ecc07a40138066078406b802b27760f8c87c80428003004c0004027854e009a030c2a70ec50016153800480bb03bc0004049854e4742008c0110091)) (q (ReplayFast.packedGroup 2 0x242d6807b001a09d4019829d000e0112004c0030066046401c400785ea0144327801a800b007c001c03500060cc407b8003004200043b6800905f60cb40248b99004a4eaa001c03301c20004004806900060044019829d0bde17a417d8cd1099a002a001c001001201a401980050d52000c01f8047007a) (q (ReplayFast.packedGroup 1 0xcc0f0838d053a04940ed8679034a2ac4011801d00a202f42618036800f000c00080090b5a00640348064800b00d401981e100e2000c00280010032) (ReplayFast.packedGroup 0 0xd400080070bd2090c00280030012552c8d885ad00d2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33466 : (runProg 6 (evenMask 217) (s33466,get4 s33466 0) p33466).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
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
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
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
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6213 := (m.poolC false [17, 43] [30] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h44 h56 h78 h81 h82 h86 h88 h90 h91 h94 h100 h102 h104 h108 h120
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33466 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3618,(R Z7542 u88 88),(R u1 Z3 1)⟩,⟨(R u15 Z766 15),Z5042,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1912,Z5855,Z1912,Z1912⟩,⟨(R u49 Z2718 49),(R Z6836 u94 94),(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨Z178,Z3800,(R (R (R (R Z7713 u44 44) u94 94) u104 104) u108 108),Z178⟩,⟨(R Z1044 u22 22),(R (R (R Z5187 u56 56) u78 78) u120 120),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2113,Z6147,Z2113,Z2113⟩,⟨Z3005,(R (R Z7011 u44 44) u108 108),Z3005,Z3005⟩⟩,⟨⟨Z375,Z4636,Z375,Z375⟩,⟨Z1344,(R (R Z5599 u91 91) u102 102),Z1344,Z1344⟩,⟨Z2344,(R (R Z6430 u44 44) u108 108),Z2344,Z2344⟩,⟨Z3201,(R (R (R Z7197 u44 44) u82 82) u108 108),Z3201,Z3201⟩⟩,⟨⟨Z602,Z4878,Z602,Z602⟩,⟨Z1624,Z5739,Z1624,Z1624⟩,⟨(R u113 Z2526 113),(R (R Z6676 u44 44) u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3357,(R Z7351 u94 94),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3665,(R Z7564 u88 88),(R u65 Z30 65)⟩,⟨(R Z887 u22 22),(R Z5069 u78 78),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1934,Z5903,Z1934,Z1934⟩,⟨(R (R Z2777 u22 22) u56 56),(R (R Z6869 u44 44) u108 108),(R (R Z2777 u22 22) u56 56),(R (R Z2777 u22 22) u56 56)⟩⟩,⟨⟨(R u1 Z213 1),Z3864,(R Z7750 u104 104),(R u1 Z213 1)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u94 94),(R Z5249 u102 102),(R (R (R u86 Z1126 86) u88 88) u94 94),(R (R (R u86 Z1126 86) u88 88) u94 94)⟩,⟨Z2143,(R Z6202 u82 82),Z2143,Z2143⟩,⟨(R u127 Z3050 127),(R (R (R Z7048 u44 44) u82 82) u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4742 u102 102),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1404,(R Z5636 u91 91),Z1404,Z1404⟩,⟨Z2362,Z6534,Z2362,Z2362⟩,⟨(R u63 Z3235 63),(R (R Z7231 u82 82) u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4902 u56 56) u120 120),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5793 u56 56) u102 102) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2547 49),Z6719,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3439,(R (R Z7383 u44 44) u108 108),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3704,(R Z7645 u104 104),(R u65 Z65 65)⟩,⟨(R (R Z969 u81 81) u91 91),(R (R (R Z5135 u56 56) u78 78) u120 120),(R (R Z969 u81 81) u91 91),(R (R Z969 u81 81) u91 91)⟩,⟨Z1978,(R (R Z6011 u44 44) u108 108),Z1978,Z1978⟩,⟨(R u49 Z2920 49),(R (R (R Z6912 u44 44) u82 82) u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z270 u22 22),(R Z4072 u91 91),(R (R (R Z7798 u44 44) u104 104) u108 108),(R Z270 u22 22)⟩,⟨Z1181,(R Z5283 u102 102),Z1181,Z1181⟩,⟨Z2180,(R Z6230 u82 82),Z2180,Z2180⟩,⟨Z3106,(R Z7124 u94 94),Z3106,Z3106⟩⟩,⟨⟨(R Z483 u26 26),(R Z4767 u78 78),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R Z1445 u91 91),(R (R (R Z5677 u56 56) u102 102) u120 120),(R Z1445 u91 91),(R Z1445 u91 91)⟩,⟨(R (R Z2399 u78 78) u102 102),Z6566,(R (R Z2399 u78 78) u102 102),(R (R Z2399 u78 78) u102 102)⟩,⟨(R u127 Z3258 127),(R Z7255 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z697,Z4936,Z697,Z697⟩,⟨(R Z1788 u36 36),(R (R (R Z5811 u56 56) u102 102) u120 120),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2610 49),(R (R (R Z6759 u44 44) u82 82) u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3498,(R (R Z7479 u44 44) u108 108),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3759,(R (R Z7679 u44 44) u108 108),(R u65 Z129 65)⟩,⟨Z985,(R (R Z5164 u78 78) u102 102),Z985,Z985⟩,⟨Z2039,Z6071,Z2039,Z2039⟩,⟨Z2976,Z6974,Z2976,Z2976⟩⟩,⟨⟨(R u79 Z340 79),Z4508,(R (R (R Z7826 u44 44) u104 104) u108 108),(R u79 Z340 79)⟩,⟨(R Z1260 u26 26),(R (R (R Z5440 u56 56) u91 91) u120 120),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2238 u108 108),(R Z6372 u88 88),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3152 127),(R (R Z7158 u44 44) u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4846 u56 56) u120 120),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1504,(R Z5718 u102 102),Z1504,Z1504⟩,⟨(R Z2479 u44 44),(R (R Z6612 u44 44) u108 108),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3297 127),(R (R (R Z7286 u44 44) u82 82) u108 108),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5009 u56 56) u120 120),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R u100 Z1867 100) u104 104),(R (R Z5832 u56 56) u120 120),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R Z2671 u36 36),(R Z6798 u88 88),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3572,(R (R Z7518 u88 88) u94 94),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3633,(R (R (R (R Z7547 u44 44) u88 88) u104 104) u108 108),(R u1 Z8 1)⟩,⟨(R u79 Z790 79),Z5046,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R Z1920 u102 102),Z5859,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2732 113),Z6842,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u100 Z183 100),Z3817,(R Z7719 u94 94),(R u100 Z183 100)⟩,⟨(R u86 Z1051 86),(R (R (R Z5191 u56 56) u78 78) u120 120),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2121,Z6158,Z2121,Z2121⟩,⟨(R u90 Z3009 90),(R Z7018 u104 104),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z379,(R (R Z4663 u56 56) u120 120),Z379,Z379⟩,⟨Z1355,(R Z5604 u91 91),Z1355,Z1355⟩,⟨Z2349,(R Z6466 u104 104),Z2349,Z2349⟩,⟨Z3211,(R (R Z7205 u82 82) u88 88),Z3211,Z3211⟩⟩,⟨⟨(R Z613 u108 108),Z4885,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1630,(R (R Z5744 u56 56) u120 120),Z1630,Z1630⟩,⟨(R u113 Z2531 113),(R (R Z6682 u44 44) u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3378,Z7356,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3680,(R Z7612 u104 104),(R u1 Z36 1)⟩,⟨Z922,(R Z5090 u78 78),Z922,Z922⟩,⟨Z1938,Z5954,Z1938,Z1938⟩,⟨(R u86 Z2797 86),(R (R Z6876 u44 44) u108 108),(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R u65 Z227 65),Z3874,(R (R Z7754 u44 44) u108 108),(R u65 Z227 65)⟩,⟨Z1130,(R Z5259 u102 102),Z1130,Z1130⟩,⟨Z2153,(R Z6211 u82 82),Z2153,Z2153⟩,⟨Z3071,(R Z7075 u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z440 65),Z4749,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1414,(R (R (R Z5647 u56 56) u91 91) u120 120),Z1414,Z1414⟩,⟨Z2366,Z6539,Z2366,Z2366⟩,⟨(R u63 Z3242 63),(R (R Z7238 u82 82) u94 94),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R Z669 u78 78),(R Z4910 u78 78),(R Z669 u78 78),(R Z669 u78 78)⟩,⟨(R Z1733 u36 36),(R Z5797 u102 102),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2551 49),(R Z6731 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3455,(R (R Z7390 u44 44) u108 108),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3719,(R (R Z7655 u44 44) u108 108),(R Z87 u82 82)⟩,⟨Z973,(R Z5143 u78 78),Z973,Z973⟩,⟨Z2003,Z6022,Z2003,Z2003⟩,⟨(R u113 Z2940 113),(R Z6925 u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u86 Z276 86),(R (R (R Z4180 u56 56) u78 78) u120 120),(R Z7802 u104 104),(R u86 Z276 86)⟩,⟨Z1199,(R (R Z5295 u56 56) u120 120),Z1199,Z1199⟩,⟨(R Z2184 u108 108),(R (R Z6276 u44 44) u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3115,(R (R Z7132 u44 44) u108 108),Z3115,Z3115⟩⟩,⟨⟨(R u90 Z495 90),Z4802,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1454,(R (R Z5690 u56 56) u120 120),Z1454,Z1454⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6578,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3263 127),(R (R (R Z7267 u44 44) u82 82) u108 108),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4983 u91 91),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u100 Z1798 100),(R (R (R Z5815 u56 56) u102 102) u120 120),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2624 113),(R Z6768 u94 94),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3522,(R (R Z7501 u88 88) u94 94),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z146,Z3763,Z7684,Z146⟩,⟨Z989,(R Z5173 u78 78),Z989,Z989⟩,⟨(R (R Z2053 u36 36) u56 56),Z6090,(R (R Z2053 u36 36) u56 56),(R (R Z2053 u36 36) u56 56)⟩,⟨(R Z2989 u26 26),(R Z6982 u94 94),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4541 u56 56) u120 120),(R (R Z7836 u44 44) u108 108),(R u79 Z346 79)⟩,⟨Z1280,Z5463,Z1280,Z1280⟩,⟨Z2300,(R (R (R Z6382 u44 44) u88 88) u108 108),Z2300,Z2300⟩,⟨(R u127 Z3163 127),(R (R Z7166 u44 44) u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z565,Z4852,Z565,Z565⟩,⟨(R (R Z1525 u22 22) u26 26),(R (R (R Z5722 u56 56) u102 102) u120 120),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R Z2503 u108 108),Z6623,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3318,(R (R Z7309 u88 88) u94 94),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z752 79),(R Z5023 u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1871,Z5839,Z1871,Z1871⟩,⟨(R u100 Z2683 100),(R Z6803 u88 88),(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3587,(R Z7523 u88 88),Z3587,Z3587⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3641,(R (R Z7551 u88 88) u104 104),(R u65 Z19 65)⟩,⟨(R u79 Z794 79),(R (R Z5054 u56 56) u120 120),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1926,(R (R Z5863 u56 56) u120 120),Z1926,Z1926⟩,⟨(R u113 Z2743 113),Z6847,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u100 Z187 100),Z3847,(R (R (R Z7726 u44 44) u94 94) u108 108),(R u100 Z187 100)⟩,⟨(R u86 Z1058 86),(R (R Z5238 u91 91) u102 102),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2130,(R (R Z6178 u82 82) u88 88),Z2130,Z2130⟩,⟨Z3018,(R (R Z7027 u44 44) u108 108),Z3018,Z3018⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z4700 u56 56) u120 120),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1364,(R (R Z5621 u91 91) u102 102),Z1364,Z1364⟩,⟨Z2353,Z6486,Z2353,Z2353⟩,⟨Z3220,(R (R (R (R Z7210 u44 44) u82 82) u88 88) u108 108),Z3220,Z3220⟩⟩,⟨⟨(R Z617 u108 108),Z4890,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R Z1655 u94 94),Z5749,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2537 113),(R (R Z6687 u44 44) u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3412,Z7361,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3690,(R (R Z7636 u94 94) u104 104),(R u1 Z40 1)⟩,⟨Z941,(R (R (R Z5118 u78 78) u91 91) u102 102),Z941,Z941⟩,⟨Z1942,(R Z5974 u88 88),Z1942,Z1942⟩,⟨(R u63 Z2826 63),(R Z6884 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z238 65),Z3881,(R (R Z7760 u44 44) u108 108),(R u65 Z238 65)⟩,⟨Z1153,Z5266,Z1153,Z1153⟩,⟨(R Z2160 u44 44),(R (R (R Z6215 u44 44) u82 82) u108 108),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z3089,(R (R Z7088 u88 88) u104 104),Z3089,Z3089⟩⟩,⟨⟨(R u65 Z449 65),(R Z4756 u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u90 Z1433 90),(R Z5654 u102 102),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2375,(R (R Z6550 u44 44) u108 108),Z2375,Z2375⟩,⟨(R u127 Z3250 127),(R (R Z7244 u82 82) u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z689,(R (R (R Z4918 u56 56) u78 78) u120 120),Z689,Z689⟩,⟨(R u100 Z1752 100),(R Z5802 u102 102),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u113 Z2572 113),(R (R Z6743 u44 44) u108 108),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3463,(R Z7410 u88 88),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3735,Z7665,(R u1 Z104 1)⟩,⟨Z977,(R Z5147 u78 78),Z977,Z977⟩,⟨Z2022,(R Z6034 u82 82),Z2022,Z2022⟩,⟨(R u113 Z2952 113),(R (R Z6948 u88 88) u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4241 u56 56) u120 120),(R (R Z7811 u44 44) u108 108),(R u15 Z305 15)⟩,⟨(R (R Z1208 u22 22) u56 56),Z5303,(R (R Z1208 u22 22) u56 56),(R (R Z1208 u22 22) u56 56)⟩,⟨(R Z2188 u108 108),(R (R Z6330 u44 44) u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z3121 u108 108),Z7136,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u90 Z505 90),Z4812,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1471,(R (R Z5699 u56 56) u120 120),Z1471,Z1471⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6586,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3268 63),(R (R Z7274 u82 82) u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4990 u91 91),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1808,(R (R Z5820 u56 56) u120 120),Z1808,Z1808⟩,⟨(R u113 Z2635 113),(R (R Z6774 u44 44) u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3546,(R (R (R Z7507 u44 44) u88 88) u108 108),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z162,Z3771,(R (R (R Z7692 u44 44) u94 94) u108 108),Z162⟩,⟨Z1006,(R Z5177 u78 78),Z1006,Z1006⟩,⟨Z2084,Z6110,Z2084,Z2084⟩,⟨Z2994,(R Z6990 u94 94),Z2994,Z2994⟩⟩,⟨⟨Z359,(R Z4592 u102 102),(R (R Z7845 u44 44) u108 108),Z359⟩,⟨(R u90 Z1324 90),(R (R Z5496 u56 56) u120 120),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2326,(R Z6390 u88 88),Z2326,Z2326⟩,⟨Z3177,(R Z7178 u82 82),Z3177,Z3177⟩⟩,⟨⟨Z586,Z4858,Z586,Z586⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5727,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2510 49),(R (R Z6654 u44 44) u108 108),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3323,(R Z7316 u88 88),Z3323,Z3323⟩⟩,⟨⟨Z758,(R Z5027 u102 102),Z758,Z758⟩,⟨Z1879,Z5845,Z1879,Z1879⟩,⟨(R u100 Z2693 100),(R Z6822 u104 104),(R u100 Z2693 100),(R u100 Z2693 100)⟩,⟨Z3596,(R Z7527 u88 88),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3647,(R (R (R Z7559 u44 44) u88 88) u108 108),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5062 u78 78),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1930,(R (R Z5870 u56 56) u120 120),Z1930,Z1930⟩,⟨Z2753,(R Z6865 u104 104),Z2753,Z2753⟩⟩,⟨⟨(R u1 Z199 1),Z3858,Z7745,(R u1 Z199 1)⟩,⟨(R u86 Z1112 86),(R (R (R Z5244 u56 56) u91 91) u120 120),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2135,(R (R Z6190 u82 82) u94 94),Z2135,Z2135⟩,⟨(R u63 Z3036 63),Z7032,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (R Z4728 u56 56) u120 120),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1400,(R Z5626 u91 91),Z1400,Z1400⟩,⟨Z2358,(R (R Z6506 u94 94) u104 104),Z2358,Z2358⟩,⟨(R Z3227 u94 94),(R (R Z7214 u82 82) u88 88),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4895 u56 56) u120 120),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5789 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2543 49),Z6703,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3432,(R Z7379 u104 104),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3697,(R Z7640 u94 94),(R u1 Z44 1)⟩,⟨(R (R Z964 u81 81) u91 91),(R Z5127 u78 78),(R (R Z964 u81 81) u91 91),(R (R Z964 u81 81) u91 91)⟩,⟨Z1946,Z5994,Z1946,Z1946⟩,⟨(R u127 Z2850 127),(R (R Z6903 u82 82) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z249,Z3984,Z7765,Z249⟩,⟨(R Z1176 u88 88),(R Z5279 u102 102),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2170,(R Z6220 u82 82),Z2170,Z2170⟩,⟨(R Z3096 u44 44),(R Z7100 u104 104),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z459,(R Z4762 u78 78),Z459,Z459⟩,⟨Z1437,Z5661,Z1437,Z1437⟩,⟨(R Z2395 u102 102),Z6557,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u127 Z3254 127),(R Z7249 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z693,Z4926,Z693,Z693⟩,⟨Z1783,(R Z5807 u102 102),Z1783,Z1783⟩,⟨Z2594,(R Z6752 u82 82),Z2594,Z2594⟩,⟨Z3491,(R (R Z7448 u44 44) u108 108),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3741,(R Z7670 u104 104),(R u65 Z118 65)⟩,⟨Z981,(R (R Z5160 u78 78) u102 102),Z981,Z981⟩,⟨(R Z2028 u104 104),Z6062,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2958 113),(R Z6955 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4428 u91 91),(R Z7821 u104 104),(R u79 Z328 79)⟩,⟨Z1254,Z5309,Z1254,Z1254⟩,⟨Z2229,(R Z6354 u88 88),Z2229,Z2229⟩,⟨(R u63 Z3127 63),(R (R (R Z7153 u44 44) u104 104) u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4836 u91 91),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1496 u94 94),(R (R Z5705 u56 56) u120 120),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2475 u44 44),Z6607,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u127 Z3291 127),(R (R (R Z7278 u44 44) u82 82) u108 108),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z5003 u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u100 Z1854 100),Z5827,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2656,(R (R Z6788 u44 44) u108 108),Z2656,Z2656⟩,⟨Z3553,(R (R Z7512 u88 88) u94 94),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z173,Z3794,(R (R (R Z7700 u44 44) u94 94) u108 108),Z173⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z5181 u78 78),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2108,Z6131,Z2108,Z2108⟩,⟨(R u90 Z3001 90),Z6997,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨Z369,(R (R (R Z4612 u56 56) u102 102) u120 120),Z369,Z369⟩,⟨(R u90 (R Z1338 u82 82) 90),(R (R Z5506 u56 56) u120 120),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨Z2338,Z6402,Z2338,Z2338⟩,⟨Z3196,(R Z7185 u82 82),Z3196,Z3196⟩⟩,⟨⟨(R Z590 u44 44),(R Z4871 u102 102),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5735 u56 56) u120 120),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2518 49),Z6666,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3327,(R Z7343 u94 94),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z5033 u56 56) u120 120),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1894,(R (R Z5850 u56 56) u120 120),Z1894,Z1894⟩,⟨(R u49 Z2706 49),(R Z6829 u94 94),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3614,(R (R Z7532 u88 88) u104 104),Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3619,(R Z7544 u88 88),(R u1 Z4 1)⟩,⟨(R u15 Z767 15),Z5043,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1913,Z5856,Z1913,Z1913⟩,⟨(R u49 Z2719 49),(R Z6837 u94 94),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z179,Z3810,(R (R Z7714 u94 94) u104 104),Z179⟩,⟨(R Z1045 u22 22),(R Z5188 u78 78),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2115,(R (R Z6150 u44 44) u108 108),Z2115,Z2115⟩,⟨(R u90 Z3006 90),Z7012,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z376,(R (R Z4640 u56 56) u120 120),Z376,Z376⟩,⟨Z1345,(R Z5600 u91 91),Z1345,Z1345⟩,⟨Z2345,Z6438,Z2345,Z2345⟩,⟨Z3203,(R (R Z7202 u82 82) u88 88),Z3203,Z3203⟩⟩,⟨⟨Z605,(R (R Z4880 u56 56) u120 120),Z605,Z605⟩,⟨Z1627,(R (R Z5740 u56 56) u120 120),Z1627,Z1627⟩,⟨(R u113 Z2527 113),(R (R Z6678 u44 44) u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3359,(R Z7352 u94 94),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3672,(R (R Z7573 u44 44) u108 108),(R u65 Z32 65)⟩,⟨(R Z888 u26 26),(R (R (R Z5070 u56 56) u78 78) u120 120),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1935,(R Z5911 u94 94),Z1935,Z1935⟩,⟨(R Z2778 u22 22),Z6873,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u65 Z221 65),Z3866,(R Z7751 u104 104),(R u65 Z221 65)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),Z5254,(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨Z2144,(R Z6203 u82 82),Z2144,Z2144⟩,⟨(R u127 Z3056 127),Z7058,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4745,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1411,(R Z5639 u91 91),Z1411,Z1411⟩,⟨Z2363,Z6535,Z2363,Z2363⟩,⟨(R u63 Z3237 63),(R (R (R Z7233 u44 44) u82 82) u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4903,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5794 u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2548 49),(R Z6720 u94 94),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3451,Z7387,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3706,(R (R Z7647 u44 44) u108 108),(R u65 Z66 65)⟩,⟨Z970,(R Z5136 u78 78),Z970,Z970⟩,⟨Z1981,(R (R Z6012 u44 44) u108 108),Z1981,Z1981⟩,⟨(R u49 Z2921 49),(R Z6913 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z271 u22 22),Z4080,(R Z7799 u104 104),(R Z271 u22 22)⟩,⟨Z1187,(R Z5284 u102 102),Z1187,Z1187⟩,⟨Z2181,Z6256,Z2181,Z2181⟩,⟨Z3108,Z7129,Z3108,Z3108⟩⟩,⟨⟨(R Z484 u26 26),Z4773,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1447,(R Z5678 u102 102),Z1447,Z1447⟩,⟨(R (R Z2400 u78 78) u102 102),Z6568,(R (R Z2400 u78 78) u102 102),(R (R Z2400 u78 78) u102 102)⟩,⟨(R u127 Z3259 127),(R Z7256 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4963 u56 56) u120 120),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1789 u36 36),(R Z5812 u102 102),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2621 113),(R Z6760 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3505,(R (R Z7482 u44 44) u108 108),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3760,(R (R Z7680 u44 44) u108 108),(R u65 Z130 65)⟩,⟨Z986,(R Z5166 u78 78),Z986,Z986⟩,⟨Z2045,(R (R Z6082 u44 44) u108 108),Z2045,Z2045⟩,⟨Z2977,(R Z6975 u104 104),Z2977,Z2977⟩⟩,⟨⟨(R u79 Z341 79),Z4511,(R Z7828 u104 104),(R u79 Z341 79)⟩,⟨(R u90 Z1267 90),(R (R Z5451 u56 56) u120 120),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R Z2240 u108 108),(R (R Z6374 u88 88) u104 104),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3153 127),Z7159,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4847,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1510,(R Z5719 u102 102),Z1510,Z1510⟩,⟨Z2496,Z6615,Z2496,Z2496⟩,⟨(R u127 Z3300 127),(R Z7290 u82 82),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z748 79),Z5010,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R u100 Z1868 100) u108 108),Z5833,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R (R Z2673 u36 36) u56 56),(R (R Z6799 u88 88) u104 104),(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,⟨Z3575,(R (R Z7519 u88 88) u94 94),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3635,(R (R Z7548 u88 88) u104 104),(R u1 Z9 1)⟩,⟨(R u79 Z791 79),Z5047,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z1922 u102 102),(R (R Z5860 u56 56) u120 120),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2733 113),(R (R Z6843 u44 44) u108 108),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z184,Z3823,(R (R (R Z7723 u44 44) u94 94) u108 108),Z184⟩,⟨(R u86 Z1052 86),(R Z5192 u78 78),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2122,Z6162,Z2122,Z2122⟩,⟨(R u90 Z3010 90),(R Z7020 u104 104),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨Z380,Z4668,Z380,Z380⟩,⟨Z1356,(R (R (R Z5605 u56 56) u91 91) u120 120),Z1356,Z1356⟩,⟨Z2350,(R (R Z6473 u44 44) u108 108),Z2350,Z2350⟩,⟨Z3214,(R (R Z7206 u82 82) u88 88),Z3214,Z3214⟩⟩,⟨⟨(R Z614 u108 108),(R (R Z4886 u56 56) u120 120),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1631,Z5746,Z1631,Z1631⟩,⟨(R u113 Z2532 113),(R (R Z6683 u44 44) u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3380,(R (R Z7357 u44 44) u108 108),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3684,(R (R (R Z7613 u44 44) u104 104) u108 108),(R u1 Z37 1)⟩,⟨Z926,(R (R (R Z5099 u56 56) u78 78) u120 120),Z926,Z926⟩,⟨Z1939,Z5958,Z1939,Z1939⟩,⟨(R (R Z2800 u102 102) u120 120),(R (R Z6877 u44 44) u108 108),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨(R u65 Z232 65),Z3875,Z7755,(R u65 Z232 65)⟩,⟨Z1132,Z5261,Z1132,Z1132⟩,⟨Z2154,(R Z6212 u82 82),Z2154,Z2154⟩,⟨Z3080,(R Z7083 u88 88),Z3080,Z3080⟩⟩,⟨⟨(R u65 Z441 65),(R Z4751 u78 78),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1415 u26 26),(R Z5648 u91 91),(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨Z2367,Z6540,Z2367,Z2367⟩,⟨(R u63 Z3247 63),(R (R Z7240 u82 82) u94 94),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z685,(R (R Z4912 u78 78) u102 102),Z685,Z685⟩,⟨(R Z1735 u36 36),(R Z5798 u102 102),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2568 113),(R Z6734 u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3456,(R (R Z7391 u44 44) u108 108),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z88,Z3722,(R Z7660 u104 104),Z88⟩,⟨Z974,(R Z5144 u78 78),Z974,Z974⟩,⟨Z2015,Z6026,Z2015,Z2015⟩,⟨(R u113 Z2943 113),(R (R Z6927 u44 44) u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u86 Z285 86),(R Z4184 u78 78),(R (R Z7803 u44 44) u108 108),(R u86 Z285 86)⟩,⟨(R Z1203 u22 22),Z5296,(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R Z2185 u108 108),Z6310,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z3118 u108 108),Z7133,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u90 Z499 90),Z4809,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1455,Z5691,Z1455,Z1455⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6582 u44 44) u108 108),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3264,(R Z7270 u82 82),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z731 15),(R Z4987 u91 91),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u100 Z1799 100),(R Z5816 u102 102),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2632 113),Z6769,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3525,(R Z7502 u88 88),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z152,Z3764,Z7687,Z152⟩,⟨Z990,(R Z5174 u78 78),Z990,Z990⟩,⟨(R (R Z2055 u36 36) u56 56),Z6095,(R (R Z2055 u36 36) u56 56),(R (R Z2055 u36 36) u56 56)⟩,⟨(R Z2990 u26 26),(R Z6984 u94 94),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z349,(R (R Z4543 u56 56) u120 120),Z7839,Z349⟩,⟨(R (R Z1287 u81 81) u91 91),(R (R (R Z5478 u56 56) u102 102) u120 120),(R (R Z1287 u81 81) u91 91),(R (R Z1287 u81 81) u91 91)⟩,⟨Z2301,(R (R (R Z6383 u44 44) u88 88) u108 108),Z2301,Z2301⟩,⟨(R u127 Z3164 127),Z7169,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z568,Z4853,Z568,Z568⟩,⟨(R (R Z1526 u22 22) u26 26),(R Z5723 u102 102),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R Z2504 u104 104),(R (R (R Z6634 u44 44) u104 104) u108 108),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3319,(R Z7310 u88 88),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z754 79),(R Z5024 u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1873,(R (R Z5840 u56 56) u120 120),Z1873,Z1873⟩,⟨(R u100 Z2687 100),(R Z6804 u88 88),(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3589,(R (R Z7524 u88 88) u104 104),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3642,(R (R (R Z7552 u44 44) u88 88) u108 108),(R u65 Z20 65)⟩,⟨(R Z810 u78 78),(R (R Z5055 u56 56) u120 120),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1927,Z5864,Z1927,Z1927⟩,⟨(R u113 Z2744 113),(R Z6856 u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z188,Z3848,(R (R Z7736 u44 44) u108 108),Z188⟩,⟨Z1063,(R Z5240 u91 91),Z1063,Z1063⟩,⟨Z2131,(R Z6182 u82 82),Z2131,Z2131⟩,⟨(R u63 Z3024 63),(R (R Z7028 u44 44) u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4704,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1366,(R (R (R (R Z5622 u56 56) u91 91) u102 102) u120 120),Z1366,Z1366⟩,⟨Z2355,Z6490,Z2355,Z2355⟩,⟨Z3224,(R (R Z7211 u82 82) u88 88),Z3224,Z3224⟩⟩,⟨⟨Z618,(R (R Z4891 u56 56) u120 120),Z618,Z618⟩,⟨(R (R Z1656 u88 88) u94 94),(R (R Z5750 u56 56) u120 120),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u113 (R Z2540 u81 81) 113),(R (R Z6688 u44 44) u108 108),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3417,(R Z7370 u104 104),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3691,(R Z7637 u94 94),(R u1 Z41 1)⟩,⟨Z949,(R (R Z5119 u78 78) u91 91),Z949,Z949⟩,⟨Z1943,Z5978,Z1943,Z1943⟩,⟨(R u127 Z2846 127),(R Z6887 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3883,(R (R Z7761 u44 44) u108 108),(R u65 Z239 65)⟩,⟨Z1154,Z5267,Z1154,Z1154⟩,⟨Z2167,(R (R (R Z6216 u44 44) u82 82) u108 108),Z2167,Z2167⟩,⟨Z3093,(R (R (R Z7090 u44 44) u88 88) u108 108),Z3093,Z3093⟩⟩,⟨⟨(R u65 Z450 65),(R Z4757 u78 78),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u90 Z1434 90),Z5656,(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨Z2377,(R (R Z6551 u44 44) u108 108),Z2377,Z2377⟩,⟨(R u127 Z3251 127),(R (R Z7245 u82 82) u94 94),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z690,(R Z4919 u78 78),Z690,Z690⟩,⟨(R u100 Z1753 100),(R Z5803 u102 102),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2573 113),Z6747,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3465,(R (R Z7429 u44 44) u108 108),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3737,(R Z7667 u104 104),(R u65 Z115 65)⟩,⟨Z978,(R (R Z5157 u78 78) u102 102),Z978,Z978⟩,⟨(R Z2024 u104 104),(R Z6035 u82 82),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2953 113),(R Z6949 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4243 u56 56) u120 120),Z7815,(R u15 Z308 15)⟩,⟨Z1235,(R (R Z5304 u56 56) u120 120),Z1235,Z1235⟩,⟨Z2189,(R (R Z6331 u44 44) u108 108),Z2189,Z2189⟩,⟨(R Z3122 u108 108),(R Z7145 u104 104),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4827 u91 91),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1490,(R (R Z5702 u56 56) u120 120),Z1490,Z1490⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6594,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3270 63),(R (R Z7275 u82 82) u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z737 15),Z4991,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1817,Z5824,Z1817,Z1817⟩,⟨(R u113 Z2636 113),Z6775,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3547,(R Z7508 u88 88),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3773,(R Z7693 u94 94),(R Z164 u36 36)⟩,⟨Z1016,(R Z5178 u78 78),Z1016,Z1016⟩,⟨Z2096,(R Z6114 u88 88),Z2096,Z2096⟩,⟨(R u90 Z2995 90),Z6993,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨Z363,(R Z4596 u102 102),(R (R Z7846 u44 44) u108 108),Z363⟩,⟨(R u90 Z1330 90),Z5499,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2327,(R Z6395 u88 88),Z2327,Z2327⟩,⟨Z3183,(R (R Z7181 u82 82) u104 104),Z3183,Z3183⟩⟩,⟨⟨(R Z587 u44 44),(R Z4868 u102 102),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5729 u56 56) u120 120),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2511 49),(R (R Z6655 u44 44) u108 108),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3324,(R Z7317 u88 88),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z759 15),(R Z5028 u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1881,(R (R Z5847 u56 56) u120 120),Z1881,Z1881⟩,⟨(R Z2695 u120 120),(R (R Z6824 u44 44) u108 108),(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3598,(R Z7528 u88 88),Z3598,Z3598⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3649,(R (R (R Z7560 u44 44) u88 88) u108 108),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z5064 u78 78) u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1931,Z5871,Z1931,Z1931⟩,⟨Z2761,(R Z6866 u104 104),Z2761,Z2761⟩⟩,⟨⟨(R u1 Z200 1),Z3860,Z7746,(R u1 Z200 1)⟩,⟨(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94),(R Z5245 u91 91),(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94)⟩,⟨Z2136,(R Z6194 u82 82),Z2136,Z2136⟩,⟨(R u63 Z3037 63),Z7033,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z406,(R Z4733 u78 78),Z406,Z406⟩,⟨Z1401,(R Z5630 u91 91),Z1401,Z1401⟩,⟨Z2359,(R (R (R Z6514 u44 44) u94 94) u108 108),Z2359,Z2359⟩,⟨(R Z3228 u94 94),(R (R Z7220 u82 82) u104 104),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4898 u56 56) u120 120),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5790 u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2544 49),Z6706,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3433,(R Z7380 u104 104),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3699,(R Z7641 u94 94),(R u1 Z45 1)⟩,⟨(R (R Z965 u81 81) u91 91),(R (R Z5129 u78 78) u102 102),(R (R Z965 u81 81) u91 91),(R (R Z965 u81 81) u91 91)⟩,⟨Z1947,Z5998,Z1947,Z1947⟩,⟨(R u127 Z2852 127),(R Z6907 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z256,Z3992,Z7766,Z256⟩,⟨(R Z1177 u88 88),(R Z5280 u102 102),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2171,(R Z6222 u82 82),Z2171,Z2171⟩,⟨(R Z3097 u44 44),(R (R Z7113 u44 44) u108 108),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z460,(R Z4764 u78 78),Z460,Z460⟩,⟨Z1438,Z5662,Z1438,Z1438⟩,⟨(R (R Z2396 u78 78) u102 102),Z6558,(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,⟨(R u127 Z3255 127),(R (R Z7250 u82 82) u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z694,(R Z4928 u102 102),Z694,Z694⟩,⟨Z1785,(R (R (R Z5808 u56 56) u102 102) u120 120),Z1785,Z1785⟩,⟨(R u49 Z2595 49),(R (R Z6753 u82 82) u94 94),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3493,Z7450,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3745,(R Z7671 u104 104),(R u65 Z126 65)⟩,⟨Z982,(R (R Z5161 u78 78) u102 102),Z982,Z982⟩,⟨Z2029,Z6063,Z2029,Z2029⟩,⟨Z2961,(R Z6957 u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z331 79),(R Z4464 u91 91),(R (R (R Z7823 u44 44) u104 104) u108 108),(R u79 Z331 79)⟩,⟨(R Z1256 u26 26),(R (R Z5310 u56 56) u120 120),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2230,(R (R Z6358 u88 88) u94 94),Z2230,Z2230⟩,⟨(R u63 Z3128 63),(R Z7154 u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4838,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1497 u94 94),(R (R Z5706 u56 56) u120 120),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2476 u44 44),Z6608,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u127 Z3293 127),(R (R (R Z7283 u44 44) u82 82) u108 108),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z744 79),Z5004,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u100 Z1860 100),(R (R Z5829 u56 56) u120 120),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2662,(R Z6794 u88 88),Z2662,Z2662⟩,⟨Z3557,(R (R (R Z7515 u88 88) u94 94) u104 104),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3795,(R (R Z7705 u94 94) u104 104),(R u100 Z174 100)⟩,⟨(R Z1021 u88 88),(R Z5182 u78 78),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2109,Z6134,Z2109,Z2109⟩,⟨Z3002,Z6998,Z3002,Z3002⟩⟩,⟨⟨Z372,(R Z4615 u102 102),Z372,Z372⟩,⟨(R (R u90 (R Z1339 u82 82) 90) u94 94),(R (R Z5507 u56 56) u120 120),(R (R u90 (R Z1339 u82 82) 90) u94 94),(R (R u90 (R Z1339 u82 82) 90) u94 94)⟩,⟨Z2339,Z6410,Z2339,Z2339⟩,⟨Z3197,(R (R Z7188 u82 82) u88 88),Z3197,Z3197⟩⟩,⟨⟨(R Z591 u44 44),(R (R (R Z4873 u56 56) u102 102) u120 120),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5736,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2521 49),Z6670,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3328,(R (R (R Z7348 u44 44) u94 94) u108 108),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z763 15),Z5034,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1896,(R (R Z5851 u56 56) u120 120),Z1896,Z1896⟩,⟨(R u49 Z2707 49),(R (R Z6832 u94 94) u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3615,(R (R (R Z7534 u44 44) u88 88) u108 108),Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3620,(R Z7545 u88 88),(R u1 Z5 1)⟩,⟨(R u15 Z768 15),(R (R Z5044 u56 56) u120 120),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1918 u102 102),(R (R Z5857 u56 56) u120 120),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2727 113),(R Z6838 u94 94),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u100 Z180 100),Z3811,(R (R Z7716 u94 94) u104 104),(R u100 Z180 100)⟩,⟨(R Z1046 u22 22),(R Z5189 u78 78),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2116,(R (R Z6151 u44 44) u108 108),Z2116,Z2116⟩,⟨(R u90 Z3007 90),Z7014,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨Z377,Z4644,Z377,Z377⟩,⟨Z1349,(R Z5601 u91 91),Z1349,Z1349⟩,⟨Z2347,(R Z6451 u94 94),Z2347,Z2347⟩,⟨Z3208,(R (R Z7203 u82 82) u88 88),Z3208,Z3208⟩⟩,⟨⟨Z608,Z4881,Z608,Z608⟩,⟨Z1628,Z5741,Z1628,Z1628⟩,⟨(R u113 Z2528 113),(R (R Z6679 u44 44) u108 108),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3372,Z7354,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3675,(R Z7590 u104 104),(R (R u65 Z34 65) u81 81)⟩,⟨(R (R Z889 u22 22) u26 26),(R Z5071 u78 78),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z1936,Z5931,Z1936,Z1936⟩,⟨(R (R Z2779 u22 22) u56 56),(R (R Z6874 u44 44) u108 108),(R (R Z2779 u22 22) u56 56),(R (R Z2779 u22 22) u56 56)⟩⟩,⟨⟨(R u65 Z225 65),Z3868,(R Z7752 u104 104),(R u65 Z225 65)⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94),(R (R Z5255 u56 56) u120 120),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94)⟩,⟨Z2145,(R Z6204 u82 82),Z2145,Z2145⟩,⟨(R u127 Z3061 127),Z7062,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4747,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1412,(R (R (R Z5640 u56 56) u91 91) u120 120),Z1412,Z1412⟩,⟨Z2364,Z6536,Z2364,Z2364⟩,⟨(R u63 Z3239 63),(R Z7234 u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4908 u78 78) u91 91),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5795 u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2549 49),Z6721,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3452,(R (R Z7388 u44 44) u108 108),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3707,Z7648,(R u65 Z68 65)⟩,⟨Z971,(R (R Z5139 u78 78) u102 102),Z971,Z971⟩,⟨Z2001,Z6014,Z2001,Z2001⟩,⟨(R u49 Z2929 49),(R Z6914 u82 82),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R Z272 u22 22),Z4116,(R Z7800 u104 104),(R Z272 u22 22)⟩,⟨Z1188,(R (R Z5289 u56 56) u120 120),Z1188,Z1188⟩,⟨Z2182,(R (R Z6274 u44 44) u108 108),Z2182,Z2182⟩,⟨Z3110,(R Z7130 u104 104),Z3110,Z3110⟩⟩,⟨⟨(R u90 Z488 90),Z4780,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1452,Z5681,Z1452,Z1452⟩,⟨Z2401,Z6570,Z2401,Z2401⟩,⟨(R u127 Z3260 127),(R (R (R Z7260 u44 44) u82 82) u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4980 u91 91),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u100 Z1796 100),(R Z5813 u102 102),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2622 113),(R Z6761 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3517,(R Z7491 u88 88),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z139,Z3761,(R (R Z7681 u44 44) u108 108),Z139⟩,⟨Z987,(R Z5167 u78 78),Z987,Z987⟩,⟨(R (R Z2051 u36 36) u56 56),(R (R Z6083 u44 44) u108 108),(R (R Z2051 u36 36) u56 56),(R (R Z2051 u36 36) u56 56)⟩,⟨(R Z2987 u26 26),(R (R Z6977 u44 44) u108 108),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4520 u102 102),(R Z7830 u104 104),(R u79 Z343 79)⟩,⟨(R u90 Z1268 90),Z5453,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2241,(R Z6378 u88 88),Z2241,Z2241⟩,⟨(R u127 Z3154 127),Z7162,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4848,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1516,(R Z5720 u102 102),Z1516,Z1516⟩,⟨(R (R Z2501 u104 104) u108 108),Z6616,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨(R Z3316 u120 120),(R Z7292 u82 82),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨(R u79 Z749 79),Z5011,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u108 108),(R (R Z5835 u56 56) u120 120),(R (R (R u100 Z1869 100) u104 104) u108 108),(R (R (R u100 Z1869 100) u104 104) u108 108)⟩,⟨(R u100 Z2681 100),(R (R (R Z6801 u44 44) u88 88) u108 108),(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3578,(R (R Z7521 u88 88) u94 94),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3637,(R (R Z7549 u88 88) u104 104),(R u1 Z12 1)⟩,⟨(R u79 Z792 79),(R (R Z5051 u56 56) u120 120),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1923,(R (R Z5861 u56 56) u120 120),Z1923,Z1923⟩,⟨(R u113 Z2738 113),Z6845,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u100 Z185 100),Z3830,(R (R (R Z7724 u44 44) u94 94) u108 108),(R u100 Z185 100)⟩,⟨(R u86 Z1053 86),(R (R Z5219 u56 56) u120 120),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2125,Z6163,Z2125,Z2125⟩,⟨(R u90 Z3011 90),(R Z7021 u104 104),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨Z390,Z4680,Z390,Z390⟩,⟨Z1362,(R Z5606 u91 91),Z1362,Z1362⟩,⟨Z2351,(R (R Z6474 u44 44) u108 108),Z2351,Z2351⟩,⟨Z3215,(R (R Z7207 u82 82) u88 88),Z3215,Z3215⟩⟩,⟨⟨(R Z615 u108 108),Z4887,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R (R Z1653 u88 88) u94 94),(R (R Z5747 u56 56) u120 120),(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R u113 Z2534 113),(R (R Z6684 u44 44) u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3395,Z7359,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3686,(R Z7614 u104 104),(R u1 Z38 1)⟩,⟨Z935,(R (R Z5115 u78 78) u91 91),Z935,Z935⟩,⟨Z1940,(R Z5962 u82 82),Z1940,Z1940⟩,⟨Z2806,Z6878,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z233 65),Z3879,Z7758,(R u65 Z233 65)⟩,⟨Z1136,Z5264,Z1136,Z1136⟩,⟨Z2155,(R (R (R Z6213 u44 44) u82 82) u108 108),Z2155,Z2155⟩,⟨Z3082,(R (R Z7084 u88 88) u94 94),Z3082,Z3082⟩⟩,⟨⟨(R u65 Z446 65),(R Z4753 u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 Z1431 90),(R (R (R Z5650 u56 56) u91 91) u120 120),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨Z2368,Z6548,Z2368,Z2368⟩,⟨(R u127 Z3248 127),(R (R (R Z7241 u82 82) u94 94) u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z686,(R Z4915 u78 78),Z686,Z686⟩,⟨(R Z1736 u36 36),(R (R (R Z5799 u56 56) u102 102) u120 120),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2569 113),Z6738,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3458,(R Z7401 u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3724,(R (R Z7662 u44 44) u108 108),(R u1 Z91 1)⟩,⟨Z975,(R (R (R Z5145 u56 56) u78 78) u120 120),Z975,Z975⟩,⟨Z2016,Z6030,Z2016,Z2016⟩,⟨(R u113 Z2946 113),Z6929,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z4196,(R (R Z7808 u44 44) u108 108),(R (R Z295 u78 78) u102 102)⟩,⟨(R (R Z1204 u22 22) u56 56),Z5299,(R (R Z1204 u22 22) u56 56),(R (R Z1204 u22 22) u56 56)⟩,⟨(R Z2186 u108 108),Z6314,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3119,Z7134,Z3119,Z3119⟩⟩,⟨⟨Z500,(R (R Z4810 u56 56) u120 120),Z500,Z500⟩,⟨Z1456,Z5692,Z1456,Z1456⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6583 u44 44) u108 108),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3265 63),(R (R Z7272 u82 82) u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z732 15),(R (R (R Z4988 u56 56) u91 91) u120 120),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u100 Z1800 100),Z5817,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2633 113),Z6771,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3536,(R (R Z7505 u88 88) u104 104),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z153,Z3765,(R Z7689 u94 94),Z153⟩,⟨Z1004,(R (R (R Z5175 u56 56) u78 78) u120 120),Z1004,Z1004⟩,⟨(R (R Z2056 u36 36) u56 56),(R Z6102 u82 82),(R (R Z2056 u36 36) u56 56),(R (R Z2056 u36 36) u56 56)⟩,⟨(R Z2991 u26 26),(R (R Z6985 u94 94) u104 104),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z353,(R (R Z4544 u56 56) u120 120),(R (R Z7843 u44 44) u108 108),Z353⟩,⟨(R u90 Z1317 90),(R (R Z5485 u56 56) u120 120),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2318,(R (R (R Z6384 u44 44) u88 88) u108 108),Z2318,Z2318⟩,⟨(R u127 Z3165 127),(R (R Z7174 u82 82) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z576,(R (R Z4856 u56 56) u120 120),Z576,Z576⟩,⟨Z1553,(R Z5724 u102 102),Z1553,Z1553⟩,⟨(R (R Z2505 u104 104) u108 108),(R (R (R Z6635 u44 44) u104 104) u108 108),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3320,(R Z7311 u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z755 79),(R Z5025 u102 102),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1874,Z5843,Z1874,Z1874⟩,⟨Z2688,(R Z6805 u88 88),Z2688,Z2688⟩,⟨Z3593,(R Z7525 u88 88),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3644,(R (R (R Z7557 u44 44) u88 88) u108 108),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z5060 u78 78) u91 91),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1928,Z5865,Z1928,Z1928⟩,⟨(R u113 Z2745 113),(R (R Z6858 u44 44) u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z194,Z3849,(R Z7741 u104 104),Z194⟩,⟨Z1065,(R Z5241 u91 91),Z1065,Z1065⟩,⟨Z2133,(R Z6184 u82 82),Z2133,Z2133⟩,⟨(R u63 Z3025 63),(R (R Z7029 u44 44) u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R Z4712 u56 56) u120 120),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1394,(R (R Z5623 u91 91) u102 102),Z1394,Z1394⟩,⟨Z2356,(R Z6494 u94 94),Z2356,Z2356⟩,⟨(R Z3225 u94 94),(R (R Z7212 u82 82) u88 88),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u15 Z619 15),Z4892,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1657 u88 88),(R (R Z5751 u56 56) u120 120),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2541,Z6694,Z2541,Z2541⟩,⟨Z3418,Z7375,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3694,(R (R (R Z7638 u44 44) u94 94) u108 108),(R u1 Z42 1)⟩,⟨Z950,(R (R (R (R Z5124 u56 56) u78 78) u91 91) u120 120),Z950,Z950⟩,⟨Z1944,Z5982,Z1944,Z1944⟩,⟨(R u127 Z2847 127),(R Z6894 u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z244,Z3885,(R (R Z7762 u44 44) u108 108),Z244⟩,⟨Z1167,(R Z5277 u102 102),Z1167,Z1167⟩,⟨Z2168,(R Z6218 u82 82),Z2168,Z2168⟩,⟨(R Z3094 u44 44),(R Z7091 u88 88),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4759 u78 78) u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u90 Z1435 90),Z5657,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨Z2380,(R (R Z6552 u44 44) u108 108),Z2380,Z2380⟩,⟨(R u127 Z3252 127),(R (R Z7246 u82 82) u94 94),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z691,(R Z4920 u78 78),Z691,Z691⟩,⟨(R Z1763 u102 102),(R (R (R Z5804 u56 56) u102 102) u120 120),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2575 113),(R Z6748 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3488,(R Z7434 u94 94),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3738,(R (R (R Z7668 u44 44) u104 104) u108 108),(R u65 Z116 65)⟩,⟨Z979,(R (R Z5158 u78 78) u102 102),Z979,Z979⟩,⟨(R Z2025 u104 104),Z6042,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2955 113),(R (R Z6952 u88 88) u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4244 u56 56) u120 120),(R (R (R Z7818 u44 44) u104 104) u108 108),(R u15 Z309 15)⟩,⟨Z1248,(R (R Z5307 u56 56) u120 120),Z1248,Z1248⟩,⟨(R Z2212 u44 44),(R (R Z6332 u44 44) u108 108),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3123 u108 108),(R (R Z7147 u44 44) u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z512,(R Z4834 u91 91),Z512,Z512⟩,⟨(R Z1494 u94 94),Z5703,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6598,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3271 63),(R (R Z7276 u82 82) u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4999 u56 56) u120 120),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u100 Z1847 100),(R (R Z5825 u56 56) u120 120),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2645,Z6776,Z2645,Z2645⟩,⟨Z3550,(R Z7509 u88 88),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3774,(R Z7695 u94 94),(R Z165 u36 36)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z5179 u78 78),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2104,(R Z6115 u88 88),Z2104,Z2104⟩,⟨Z2997,(R Z6994 u104 104),Z2997,Z2997⟩⟩,⟨⟨Z365,(R Z4608 u102 102),Z365,Z365⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u94 94),(R (R Z5500 u56 56) u120 120),(R (R u90 (R Z1335 u82 82) 90) u94 94),(R (R u90 (R Z1335 u82 82) 90) u94 94)⟩,⟨Z2329,(R Z6396 u88 88),Z2329,Z2329⟩,⟨Z3194,(R (R (R Z7183 u44 44) u82 82) u108 108),Z3194,Z3194⟩⟩,⟨⟨(R Z588 u44 44),(R Z4869 u102 102),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5730,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2514 49),(R (R Z6656 u44 44) u108 108),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3325,(R (R Z7338 u44 44) u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z760 15),Z5030,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1892,Z5848,Z1892,Z1892⟩,⟨Z2700,Z6825,Z2700,Z2700⟩,⟨Z3602,(R Z7529 u88 88),Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3661,(R Z7561 u88 88),(R u65 Z27 65)⟩,⟨(R (R Z885 u22 22) u26 26),(R Z5066 u78 78),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z1932,(R (R Z5872 u56 56) u120 120),Z1932,Z1932⟩,⟨(R (R Z2775 u22 22) u56 56),(R Z6867 u104 104),(R (R Z2775 u22 22) u56 56),(R (R Z2775 u22 22) u56 56)⟩⟩,⟨⟨(R u1 Z201 1),Z3861,(R Z7748 u104 104),(R u1 Z201 1)⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94),(R Z5246 u91 91),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94)⟩,⟨Z2141,(R Z6196 u82 82),Z2141,Z2141⟩,⟨(R u127 Z3045 127),(R (R Z7039 u82 82) u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4738 u91 91),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1402,(R Z5631 u91 91),Z1402,Z1402⟩,⟨Z2360,(R (R (R Z6515 u44 44) u94 94) u108 108),Z2360,Z2360⟩,⟨(R Z3229 u94 94),(R (R (R Z7222 u44 44) u82 82) u108 108),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u15 Z634 15),Z4899,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5791 u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2545 49),Z6713,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3434,(R Z7381 u104 104),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3701,(R Z7642 u94 94),(R u65 Z62 65)⟩,⟨(R Z966 u81 81),(R Z5131 u78 78),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z1948,Z6006,Z1948,Z1948⟩,⟨(R Z2855 u120 120),(R Z6909 u82 82),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z258,Z4024,Z7768,Z258⟩,⟨(R Z1179 u88 88),(R Z5281 u102 102),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2172,(R Z6226 u82 82),Z2172,Z2172⟩,⟨Z3099,(R (R Z7121 u94 94) u104 104),Z3099,Z3099⟩⟩,⟨⟨Z470,(R (R (R Z4765 u56 56) u78 78) u120 120),Z470,Z470⟩,⟨Z1439,(R Z5673 u102 102),Z1439,Z1439⟩,⟨(R Z2397 u78 78),Z6559,(R Z2397 u78 78),(R Z2397 u78 78)⟩,⟨(R u127 Z3256 127),(R (R (R Z7252 u44 44) u82 82) u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z695,(R (R Z4934 u56 56) u120 120),Z695,Z695⟩,⟨(R Z1786 u36 36),(R Z5809 u102 102),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2597 49),(R Z6754 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3495,(R (R (R Z7469 u44 44) u104 104) u108 108),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3756,(R (R Z7673 u44 44) u108 108),(R u65 Z127 65)⟩,⟨Z983,(R (R (R (R Z5162 u56 56) u78 78) u102 102) u120 120),Z983,Z983⟩,⟨Z2032,Z6066,Z2032,Z2032⟩,⟨Z2965,(R Z6958 u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z334 79),(R Z4480 u102 102),(R (R (R Z7824 u44 44) u104 104) u108 108),(R u79 Z334 79)⟩,⟨(R Z1257 u26 26),(R (R Z5311 u56 56) u120 120),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R Z2236 u108 108),(R Z6362 u88 88),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3140 63),(R Z7156 u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4840 u102 102),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1499,Z5707,Z1499,Z1499⟩,⟨(R Z2477 u44 44),(R (R Z6610 u44 44) u108 108),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3294 127),(R (R (R Z7284 u44 44) u82 82) u108 108),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z745 79),Z5006,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u108 108),Z5830,(R (R (R u100 Z1865 100) u104 104) u108 108),(R (R (R u100 Z1865 100) u104 104) u108 108)⟩,⟨(R Z2669 u56 56),(R (R Z6795 u88 88) u94 94),(R Z2669 u56 56),(R Z2669 u56 56)⟩,⟨Z3559,(R (R Z7516 u88 88) u94 94),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3797,(R (R (R Z7707 u44 44) u94 94) u108 108),(R u100 Z176 100)⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z5183 u78 78),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2110,Z6138,Z2110,Z2110⟩,⟨Z3003,Z6999,Z3003,Z3003⟩⟩,⟨⟨Z373,(R Z4616 u102 102),Z373,Z373⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u94 94),(R (R Z5589 u91 91) u102 102),(R (R u90 (R Z1340 u82 82) 90) u94 94),(R (R u90 (R Z1340 u82 82) 90) u94 94)⟩,⟨Z2342,Z6414,Z2342,Z2342⟩,⟨Z3199,(R Z7192 u82 82),Z3199,Z3199⟩⟩,⟨⟨Z593,(R Z4875 u102 102),Z593,Z593⟩,⟨Z1606,Z5737,Z1606,Z1606⟩,⟨(R u49 Z2524 49),(R (R Z6674 u44 44) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3351,(R Z7349 u94 94),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z5039 u56 56) u120 120),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1897,Z5853,Z1897,Z1897⟩,⟨(R u49 Z2712 49),(R (R (R Z6834 u44 44) u94 94) u108 108),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3616,(R (R Z7539 u88 88) u104 104),Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3632,(R (R Z7546 u88 88) u104 104),(R u1 Z6 1)⟩,⟨(R u79 Z789 79),Z5045,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R Z1919 u102 102),Z5858,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2731 113),(R Z6841 u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u100 Z182 100),Z3813,(R (R (R Z7718 u44 44) u94 94) u108 108),(R u100 Z182 100)⟩,⟨(R Z1048 u22 22),(R (R (R Z5190 u56 56) u78 78) u120 120),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2119,(R (R Z6152 u44 44) u108 108),Z2119,Z2119⟩,⟨Z3008,(R (R (R Z7017 u44 44) u104 104) u108 108),Z3008,Z3008⟩⟩,⟨⟨Z378,(R (R Z4661 u56 56) u120 120),Z378,Z378⟩,⟨Z1350,(R Z5602 u91 91),Z1350,Z1350⟩,⟨Z2348,Z6454,Z2348,Z2348⟩,⟨Z3209,(R (R (R Z7204 u82 82) u88 88) u94 94),Z3209,Z3209⟩⟩,⟨⟨Z612,Z4883,Z612,Z612⟩,⟨Z1629,Z5742,Z1629,Z1629⟩,⟨(R u113 Z2530 113),(R (R Z6680 u44 44) u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3375,(R Z7355 u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z35,Z3677,(R (R Z7592 u44 44) u108 108),Z35⟩,⟨Z917,(R Z5072 u78 78),Z917,Z917⟩,⟨Z1937,(R (R Z5935 u44 44) u108 108),Z1937,Z1937⟩,⟨(R u86 Z2788 86),(R (R Z6875 u44 44) u108 108),(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R u65 Z226 65),Z3873,(R Z7753 u104 104),(R u65 Z226 65)⟩,⟨Z1129,Z5257,Z1129,Z1129⟩,⟨Z2146,(R Z6210 u82 82),Z2146,Z2146⟩,⟨(R Z3068 u91 91),Z7067,(R Z3068 u91 91),(R Z3068 u91 91)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4748 u56 56) u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1413,(R Z5643 u91 91),Z1413,Z1413⟩,⟨Z2365,Z6538,Z2365,Z2365⟩,⟨(R u63 Z3241 63),(R Z7235 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4909 u78 78),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1712,(R Z5796 u102 102),Z1712,Z1712⟩,⟨(R u49 Z2550 49),(R (R Z6726 u44 44) u108 108),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3454,(R (R Z7389 u44 44) u108 108),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3716,Z7650,(R u65 Z70 65)⟩,⟨Z972,(R Z5141 u78 78),Z972,Z972⟩,⟨Z2002,Z6018,Z2002,Z2002⟩,⟨(R u49 Z2932 49),Z6922,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z273 u22 22),(R (R Z4156 u78 78) u102 102),(R Z7801 u104 104),(R Z273 u22 22)⟩,⟨Z1190,Z5293,Z1190,Z1190⟩,⟨(R Z2183 u108 108),(R (R Z6275 u44 44) u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3112,Z7131,Z3112,Z3112⟩⟩,⟨⟨Z489,(R (R Z4781 u56 56) u120 120),Z489,Z489⟩,⟨Z1453,Z5689,Z1453,Z1453⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6571,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3261 127),(R (R Z7265 u82 82) u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4982 u91 91) u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u100 Z1797 100),(R (R (R Z5814 u56 56) u102 102) u120 120),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2623 113),(R Z6762 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3521,(R (R (R Z7496 u44 44) u88 88) u108 108),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z141,Z3762,Z7683,Z141⟩,⟨Z988,(R (R (R Z5169 u56 56) u78 78) u120 120),Z988,Z988⟩,⟨(R Z2052 u36 36),(R (R Z6084 u44 44) u108 108),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R Z2988 u26 26),Z6978,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u79 Z344 79),Z4532,(R (R Z7833 u44 44) u108 108),(R u79 Z344 79)⟩,⟨(R u90 Z1271 90),(R (R Z5461 u56 56) u120 120),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2295,(R Z6379 u88 88),Z2295,Z2295⟩,⟨(R u127 Z3162 127),(R (R Z7163 u44 44) u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z562 u91 91),(R Z4850 u102 102),(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R (R Z1522 u22 22) u26 26),(R Z5721 u102 102),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R (R Z2502 u104 104) u108 108),Z6622,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨Z3317,(R Z7308 u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z751 79),(R Z5021 u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u108 108),(R (R Z5836 u56 56) u120 120),(R (R (R u100 Z1870 100) u104 104) u108 108),(R (R (R u100 Z1870 100) u104 104) u108 108)⟩,⟨Z2682,(R Z6802 u88 88),Z2682,Z2682⟩,⟨Z3579,(R Z7522 u88 88),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3639,(R (R Z7550 u88 88) u104 104),(R u1 Z18 1)⟩,⟨(R u79 Z793 79),Z5052,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1925,Z5862,Z1925,Z1925⟩,⟨(R u113 Z2739 113),Z6846,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u100 Z186 100),Z3842,(R (R (R Z7725 u44 44) u94 94) u108 108),(R u100 Z186 100)⟩,⟨(R u86 Z1057 86),(R Z5236 u91 91),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2128,(R Z6174 u82 82),Z2128,Z2128⟩,⟨Z3012,Z7023,Z3012,Z3012⟩⟩,⟨⟨(R Z400 u88 88),Z4696,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1363,(R Z5607 u91 91),Z1363,Z1363⟩,⟨Z2352,(R (R Z6476 u44 44) u108 108),Z2352,Z2352⟩,⟨Z3217,(R (R (R Z7208 u82 82) u88 88) u104 104),Z3217,Z3217⟩⟩,⟨⟨(R Z616 u108 108),Z4889,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R (R Z1654 u88 88) u94 94),Z5748,(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u113 Z2535 113),(R (R Z6686 u44 44) u108 108),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3397,Z7360,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3689,(R Z7633 u94 94),(R u1 Z39 1)⟩,⟨Z940,(R (R Z5116 u78 78) u91 91),Z940,Z940⟩,⟨Z1941,Z5970,Z1941,Z1941⟩,⟨(R u63 Z2824 63),Z6881,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u65 Z237 65),Z3880,(R (R Z7759 u44 44) u108 108),(R u65 Z237 65)⟩,⟨Z1141,(R (R Z5265 u56 56) u120 120),Z1141,Z1141⟩,⟨Z2156,(R (R (R Z6214 u44 44) u82 82) u108 108),Z2156,Z2156⟩,⟨Z3086,(R Z7085 u88 88),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4755 u78 78) u91 91),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u90 Z1432 90),(R (R (R Z5651 u56 56) u91 91) u120 120),(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨Z2369,(R (R Z6549 u44 44) u108 108),Z2369,Z2369⟩,⟨(R u127 Z3249 127),(R (R (R (R Z7243 u44 44) u82 82) u94 94) u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z688,(R Z4917 u78 78),Z688,Z688⟩,⟨Z1737,(R Z5801 u102 102),Z1737,Z1737⟩,⟨(R u113 Z2570 113),Z6742,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3460,(R (R (R Z7406 u44 44) u88 88) u108 108),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3733,Z7663,(R u1 Z92 1)⟩,⟨Z976,(R Z5146 u78 78),Z976,Z976⟩,⟨Z2019,Z6031,Z2019,Z2019⟩,⟨(R u113 Z2947 113),(R Z6947 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z300,Z4224,(R (R Z7810 u44 44) u108 108),Z300⟩,⟨(R (R Z1205 u22 22) u56 56),(R (R Z5300 u56 56) u120 120),(R (R Z1205 u22 22) u56 56),(R (R Z1205 u22 22) u56 56)⟩,⟨Z2187,Z6318,Z2187,Z2187⟩,⟨(R Z3120 u108 108),Z7135,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u90 Z501 90),Z4811,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1470,Z5694,Z1470,Z1470⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6584 u44 44) u108 108),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3267 63),(R (R (R (R Z7273 u44 44) u82 82) u104 104) u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4989 u91 91),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u100 Z1801 100),Z5818,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u113 Z2634 113),(R Z6772 u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3545,(R Z7506 u88 88),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z158,Z3767,(R (R Z7690 u94 94) u104 104),Z158⟩,⟨Z1005,(R Z5176 u78 78),Z1005,Z1005⟩,⟨Z2083,(R Z6103 u82 82),Z2083,Z2083⟩,⟨Z2992,(R (R (R Z6987 u44 44) u94 94) u108 108),Z2992,Z2992⟩⟩,⟨⟨Z356,Z4548,(R (R Z7844 u44 44) u108 108),Z356⟩,⟨(R u90 Z1318 90),(R (R Z5491 u56 56) u120 120),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2319,(R Z6386 u88 88),Z2319,Z2319⟩,⟨(R u127 Z3166 127),(R (R Z7177 u82 82) u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z579,Z4857,Z579,Z579⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5726,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2509 49),(R (R (R Z6636 u44 44) u104 104) u108 108),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3322,(R (R (R Z7315 u44 44) u88 88) u108 108),Z3322,Z3322⟩⟩,⟨⟨(R u79 Z757 79),(R (R (R Z5026 u56 56) u102 102) u120 120),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1875,(R (R Z5844 u56 56) u120 120),Z1875,Z1875⟩,⟨(R u100 Z2689 100),(R Z6818 u94 94),(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3595,(R (R (R Z7526 u44 44) u88 88) u108 108),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3645,(R (R (R Z7558 u44 44) u88 88) u108 108),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5061 u78 78),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1929,(R (R Z5869 u56 56) u120 120),Z1929,Z1929⟩,⟨Z2750,(R (R (R Z6864 u44 44) u104 104) u108 108),Z2750,Z2750⟩⟩,⟨⟨(R u1 Z195 1),Z3854,(R (R Z7743 u44 44) u108 108),(R u1 Z195 1)⟩,⟨(R Z1075 u81 81),(R Z5243 u91 91),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2134,(R Z6186 u82 82),Z2134,Z2134⟩,⟨(R u63 Z3031 63),(R (R Z7030 u44 44) u108 108),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4716,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1399,(R (R Z5624 u91 91) u102 102),Z1399,Z1399⟩,⟨Z2357,(R Z6498 u94 94),Z2357,Z2357⟩,⟨(R Z3226 u94 94),(R (R Z7213 u82 82) u88 88),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u15 Z620 15),Z4893,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5752,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2542 49),Z6695,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3420,(R (R (R Z7378 u44 44) u104 104) u108 108),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3696,(R Z7639 u94 94),(R u1 Z43 1)⟩,⟨Z953,(R (R Z5125 u78 78) u91 91),Z953,Z953⟩,⟨Z1945,Z5990,Z1945,Z1945⟩,⟨(R u127 Z2849 127),(R Z6901 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z247,Z3886,Z7764,Z247⟩,⟨Z1168,(R Z5278 u102 102),Z1168,Z1168⟩,⟨Z2169,(R Z6219 u82 82),Z2169,Z2169⟩,⟨(R Z3095 u44 44),(R Z7094 u88 88),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z455,(R Z4761 u78 78),Z455,Z455⟩,⟨(R u90 Z1436 90),(R (R Z5660 u56 56) u120 120),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2386,Z6555,Z2386,Z2386⟩,⟨(R u127 Z3253 127),(R (R Z7247 u82 82) u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z692,(R Z4924 u91 91),Z692,Z692⟩,⟨Z1765,(R Z5806 u102 102),Z1765,Z1765⟩,⟨(R Z2593 u82 82),(R (R Z6750 u82 82) u88 88),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3489,(R Z7446 u104 104),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3739,(R Z7669 u104 104),(R u65 Z117 65)⟩,⟨Z980,(R (R Z5159 u78 78) u102 102),Z980,Z980⟩,⟨(R Z2027 u104 104),Z6050,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2956 113),(R (R (R Z6954 u44 44) u88 88) u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4360 u56 56) u120 120),(R Z7819 u104 104),(R u15 Z320 15)⟩,⟨Z1251,Z5308,Z1251,Z1251⟩,⟨(R Z2214 u44 44),(R Z6350 u88 88),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3126 63),(R Z7152 u104 104),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z518 15),(R (R (R Z4835 u56 56) u91 91) u120 120),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1495 u94 94),Z5704,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2454,(R Z6602 u104 104),Z2454,Z2454⟩,⟨(R u63 Z3274 63),(R (R Z7277 u82 82) u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z742 79),Z5001,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u100 Z1848 100),Z5826,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2647,(R Z6779 u88 88),Z2647,Z2647⟩,⟨Z3551,(R Z7511 u88 88),Z3551,Z3551⟩⟩⟩,⟨⟨⟨Z172,Z3793,(R Z7696 u94 94),Z172⟩,⟨(R (R Z1018 u82 82) u88 88),(R (R (R Z5180 u56 56) u78 78) u120 120),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2107,Z6130,Z2107,Z2107⟩,⟨(R u90 Z2998 90),(R (R Z6996 u44 44) u108 108),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z366,(R (R (R Z4611 u56 56) u102 102) u120 120),Z366,Z366⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u94 94),(R (R Z5503 u56 56) u120 120),(R (R u90 (R Z1336 u82 82) 90) u94 94),(R (R u90 (R Z1336 u82 82) 90) u94 94)⟩,⟨Z2330,(R Z6398 u88 88),Z2330,Z2330⟩,⟨Z3195,(R Z7184 u82 82),Z3195,Z3195⟩⟩,⟨⟨(R Z589 u44 44),(R Z4870 u102 102),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5734,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2515 49),Z6662,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3326,Z7340,Z3326,Z3326⟩⟩,⟨⟨(R u15 Z761 15),Z5031,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1893,Z5849,Z1893,Z1893⟩,⟨(R u49 Z2705 49),Z6826,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3613,(R Z7530 u88 88),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3663,(R Z7563 u88 88),(R u65 Z28 65)⟩,⟨(R (R Z886 u22 22) u26 26),(R Z5068 u78 78),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z1933,(R Z5899 u88 88),Z1933,Z1933⟩,⟨(R (R Z2776 u22 22) u56 56),(R Z6868 u104 104),(R (R Z2776 u22 22) u56 56),(R (R Z2776 u22 22) u56 56)⟩⟩,⟨⟨(R u1 Z207 1),Z3863,(R (R (R Z7749 u44 44) u104 104) u108 108),(R u1 Z207 1)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),Z5247,(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨Z2142,(R Z6198 u82 82),Z2142,Z2142⟩,⟨(R u127 Z3049 127),(R (R Z7046 u82 82) u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4740,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1403,(R (R (R Z5635 u56 56) u91 91) u120 120),Z1403,Z1403⟩,⟨Z2361,(R Z6519 u94 94),Z2361,Z2361⟩,⟨(R u63 Z3233 63),(R (R Z7227 u82 82) u94 94),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4901 u56 56) u120 120),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5792 u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2546 49),(R Z6714 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3437,(R Z7382 u104 104),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3703,Z7644,(R u65 Z63 65)⟩,⟨(R (R Z967 u81 81) u91 91),(R Z5134 u78 78),(R (R Z967 u81 81) u91 91),(R (R Z967 u81 81) u91 91)⟩,⟨Z1977,(R (R Z6010 u44 44) u108 108),Z1977,Z1977⟩,⟨Z2912,(R (R Z6910 u82 82) u104 104),Z2912,Z2912⟩⟩,⟨⟨Z262,(R (R Z4040 u56 56) u120 120),(R Z7797 u104 104),Z262⟩,⟨(R Z1180 u88 88),(R (R (R Z5282 u56 56) u102 102) u120 120),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2179,(R Z6227 u82 82),Z2179,Z2179⟩,⟨Z3101,(R (R (R Z7123 u44 44) u94 94) u108 108),Z3101,Z3101⟩⟩,⟨⟨Z472,(R Z4766 u78 78),Z472,Z472⟩,⟨Z1440,(R Z5676 u102 102),Z1440,Z1440⟩,⟨(R (R Z2398 u78 78) u102 102),Z6563,(R (R Z2398 u78 78) u102 102),(R (R Z2398 u78 78) u102 102)⟩,⟨(R u127 Z3257 127),(R Z7254 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z696,Z4935,Z696,Z696⟩,⟨(R Z1787 u36 36),(R Z5810 u102 102),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2598 49),(R (R Z6757 u82 82) u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3496,(R Z7470 u104 104),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3758,(R (R Z7678 u44 44) u108 108),(R u65 Z128 65)⟩,⟨Z984,(R (R Z5163 u78 78) u102 102),Z984,Z984⟩,⟨Z2034,Z6070,Z2034,Z2034⟩,⟨Z2966,Z6972,Z2966,Z2966⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4504 u56 56) u120 120),(R (R (R Z7825 u44 44) u104 104) u108 108),(R u79 Z335 79)⟩,⟨(R Z1259 u26 26),(R (R Z5434 u91 91) u102 102),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R Z2237 u108 108),(R Z6371 u88 88),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3151 127),(R Z7157 u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z543 79),Z4842,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1503,(R Z5717 u102 102),Z1503,Z1503⟩,⟨Z2478,(R (R Z6611 u44 44) u108 108),Z2478,Z2478⟩,⟨(R u127 Z3296 127),(R (R (R Z7285 u44 44) u82 82) u108 108),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z746 79),Z5008,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),Z5831,(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,⟨(R (R Z2670 u36 36) u56 56),(R Z6796 u88 88),(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,⟨Z3561,(R (R (R (R Z7517 u44 44) u88 88) u94 94) u108 108),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3799,(R Z7708 u94 94),(R u100 Z177 100)⟩,⟨Z1023,(R Z5186 u78 78),Z1023,Z1023⟩,⟨Z2112,Z6139,Z2112,Z2112⟩,⟨(R u90 Z3004 90),(R Z7009 u104 104),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z374,(R Z4620 u102 102),Z374,Z374⟩,⟨Z1343,(R (R (R Z5595 u56 56) u91 91) u120 120),Z1343,Z1343⟩,⟨Z2343,Z6418,Z2343,Z2343⟩,⟨Z3200,(R (R Z7195 u82 82) u104 104),Z3200,Z3200⟩⟩,⟨⟨Z599,Z4877,Z599,Z599⟩,⟨Z1617,Z5738,Z1617,Z1617⟩,⟨(R u113 Z2525 113),(R (R Z6675 u44 44) u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3352,(R Z7350 u94 94),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z765 15),Z5040,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1911,(R (R Z5854 u56 56) u120 120),Z1911,Z1911⟩,⟨(R u49 Z2713 49),(R Z6835 u94 94),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3617,(R (R (R Z7541 u44 44) u88 88) u108 108),Z3617,Z3617⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33466 ok33466)
