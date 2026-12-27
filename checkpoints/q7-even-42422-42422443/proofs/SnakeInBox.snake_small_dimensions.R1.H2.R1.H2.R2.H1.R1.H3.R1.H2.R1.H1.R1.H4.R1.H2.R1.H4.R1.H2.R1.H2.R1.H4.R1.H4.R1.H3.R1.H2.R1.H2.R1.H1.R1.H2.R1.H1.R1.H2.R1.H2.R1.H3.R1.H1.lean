import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s36147 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424599) (lf 108856349163556) (lf 57349)) (node (lf 352291) (lf 1116971880478343184) (lf 972888583340376132) (lf 352291)) (node (lf 1974479) (lf 9150666016837537234984) (lf 1974479) (lf 1974479)) (node (lf 7718199347) (lf 74770012209160) (lf 7718199347) (lf 7718199347))) (node (node (lf 92918464454789) (lf 734172510832263184) (lf 1099008059235991588) (lf 92918464454789)) (node (lf 8633913991695749628042) (lf 963849491537641488) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1761367) (lf 1135002771931267118) (lf 1761367) (lf 1761367)) (node (lf 141303956283609) (lf 972885280778911752) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10035244966473436856328) (lf 878304192388087836) (lf 14496006192) (lf 10035244966473436856328)) (node (lf 93696104730989123407855638) (lf 113256140750872) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827031) (lf 1098953083654496264) (lf 1827031) (lf 1827031)) (node (lf 2105567) (lf 118756651532300) (lf 2105567) (lf 2105567))) (node (node (lf 12550643867) (lf 95668451147822) (lf 891813885987225656) (lf 12550643867)) (node (lf 1630403) (lf 954848889352650780) (lf 1630403) (lf 1630403)) (node (lf 7315742763) (lf 107758515421244) (lf 7315742763) (lf 7315742763)) (node (lf 3211559) (lf 7305739396888977145876) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597575) (lf 3162467) (lf 1098976173398310948) (lf 1597575)) (node (lf 100617059360903) (lf 6715371526736136437776) (lf 9002956972751445442630) (lf 100617059360903)) (node (lf 133605361361107) (lf 1135007173199233078) (lf 133605361361107) (lf 133605361361107)) (node (lf 8121131093) (lf 747672311913824264) (lf 8121131093) (lf 8121131093))) (node (node (lf 11476885643) (lf 107212048171024) (lf 118758396723238) (lf 11476885643)) (node (lf 130853629149350) (lf 963856087935844376) (lf 130853629149350) (lf 130853629149350)) (node (lf 136354006221012) (lf 9298276005921082507318) (lf 136354006221012) (lf 136354006221012)) (node (lf 16980599019) (lf 118756383457288) (lf 16980599019) (lf 16980599019))) (node (node (lf 12013723795) (lf 878301994170105896) (lf 108858631045168) (lf 12013723795)) (node (lf 3825655833) (lf 138546787385368) (lf 3825655833) (lf 3825655833)) (node (lf 1876131) (lf 81370236092436) (lf 1876131) (lf 1876131)) (node (lf 17249018097) (lf 990868890815528972) (lf 17249018097) (lf 17249018097))) (node (node (lf 51131384569869) (lf 927848738104918074) (lf 7748542339243313807416) (lf 51131384569869)) (node (lf 127008023109831) (lf 819749701456150568) (lf 127008023109831) (lf 127008023109831)) (node (lf 1639378441399517284) (lf 990900776048754758) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3326257) (lf 1098959680723976212) (lf 3326257) (lf 3326257)))) (node (node (node (lf 4630683653) (lf 3482023) (lf 6979813412) (lf 4630683653)) (node (lf 57728185999399) (lf 981879286431170576) (lf 990910679370924114) (lf 57728185999399)) (node (lf 64327135158293) (lf 119858310938714) (lf 64327135158293) (lf 64327135158293)) (node (lf 2023543) (lf 945830694041813000) (lf 2023543) (lf 2023543))) (node (node (lf 86321394720901) (lf 107214061027352) (lf 909820588183748650) (lf 86321394720901)) (node (lf 133603213598867) (lf 1116985074618007576) (lf 133603213598867) (lf 133603213598867)) (node (lf 9224371956933029675162) (lf 963886874932985940) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672658419804) (lf 76969035464716) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 116558702747794) (lf 1135014319756378152) (lf 134148204068912) (lf 116558702747794)) (node (lf 94902964506261946789871642) (lf 783720903631814684) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 7047258149) (lf 107758515421220) (lf 7047258149) (lf 7047258149)) (node (lf 3260685) (lf 1098959680723779604) (lf 3260685) (lf 3260685))) (node (node (lf 990878240020267148) (lf 116561319559252) (lf 1098979471933636664) (lf 990878240020267148)) (node (lf 12175256455500754599946) (lf 9150368779262130241576) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7584211051) (lf 14496366687) (lf 7584211051) (lf 7584211051)) (node (lf 3178821) (lf 9002956945263654748180) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13355786375) (lf 3473789) (lf 990902974870536228) (lf 13355786375)) (node (lf 101166412513416) (lf 7822239221555506102288) (lf 101166412513416) (lf 101166412513416)) (node (lf 134704470319253) (lf 837765194645454894) (lf 134704470319253) (lf 134704470319253)) (node (lf 16577781943) (lf 7453313342881852227592) (lf 16577781943) (lf 16577781943))) (node (node (lf 11745239183) (lf 13087014936) (lf 1098971775352242218) (lf 11745239183)) (node (lf 4094107685) (lf 954858784151683096) (lf 4094107685) (lf 4094107685)) (node (lf 12839492374438441861148) (lf 1117024657037197408) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1139548161054703836) (lf 118756651433996) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 963870385950048390) (lf 13087637600) (lf 891810589734125618) (lf 963870385950048390)) (node (lf 1423205656064114716) (lf 783712103512260636) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 16577781959) (lf 107758515421232) (lf 16577781959) (lf 16577781959)) (node (lf 3391773) (lf 118757188304916) (lf 3391773) (lf 3391773))) (node (node (lf 1269903) (lf 1117024662070427760) (lf 115455700910140) (lf 1269903)) (node (lf 1613965) (lf 7896161319033439420456) (lf 1613965) (lf 1613965)) (node (lf 62129856913457) (lf 972854494452875272) (lf 62129856913457) (lf 62129856913457)) (node (lf 3293515) (lf 909818389160312868) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 155655) (lf 3178845) (lf 120952453464100) (lf 155655)) (node (lf 1466531) (lf 6420169578360718196752) (lf 9002956971651933814852) (lf 1466531)) (node (lf 1728595) (lf 837765199745728558) (lf 1728595) (lf 1728595)) (node (lf 16443662515) (lf 882780298319003656) (lf 16443662515) (lf 16443662515))) (node (node (lf 92368171745412) (lf 878294295977984016) (lf 118758396264486) (lf 92368171745412)) (node (lf 129753983303820) (lf 1116971880478933008) (lf 129753983303820) (lf 129753983303820)) (node (lf 119311441748119) (lf 7822257256844736544822) (lf 119311441748119) (lf 119311441748119)) (node (lf 1153058410315284696) (lf 9002893888271801679880) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 88520417976457) (lf 981891931620196380) (lf 134148203708464) (lf 88520417976457)) (node (lf 135802102669491) (lf 116554675683352) (lf 135802102669491) (lf 135802102669491)) (node (lf 12987084341976450695200) (lf 801717705861644300) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1958111) (lf 7305793435686459179020) (lf 1958111) (lf 1958111))) (node (node (lf 12550627467) (lf 1116999921649516590) (lf 101162049568824) (lf 12550627467)) (node (lf 6778691653) (lf 963856088607408156) (lf 6778691653) (lf 6778691653)) (node (lf 15906726091) (lf 129749620613180) (lf 15906726091) (lf 15906726091)) (node (lf 3424553) (lf 8117396136133673811988) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1335443) (lf 3342691) (lf 945857082320945188) (lf 1335443)) (node (lf 8486285992611741450374) (lf 7895963147455695224848) (lf 1098997069622706246) (lf 8486285992611741450374)) (node (lf 133605092909203) (lf 1116994973712973882) (lf 133605092909203) (lf 133605092909203)) (node (lf 136905641320661) (lf 7231889363602151653384) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1155085) (lf 1135014318145765392) (lf 93462515286058) (lf 1155085)) (node (lf 26941189333009) (lf 1116978477548142616) (lf 26941189333009) (lf 26941189333009)) (node (lf 1794139) (lf 9298140900131284402234) (lf 1794139) (lf 1794139)) (node (lf 16846315707) (lf 9003001974662858768392) (lf 16846315707) (lf 16846315707))) (node (node (lf 14161436819) (lf 954855485616971816) (lf 111057654333488) (lf 14161436819)) (node (lf 66524279136281) (lf 774711505353768988) (lf 66524279136281) (lf 66524279136281)) (node (lf 1892515) (lf 882786897200971796) (lf 1892515) (lf 1892515)) (node (lf 3187075) (lf 9003074034455920082956) (lf 3187075) (lf 3187075))) (node (node (lf 85837127663781805736280076) (lf 107214866743354) (lf 9002920936257845018680) (lf 85837127663781805736280076)) (node (lf 1035941177349128326) (lf 963864889532268584) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16980484331) (lf 945866978798223434) (lf 16980484331) (lf 16980484331)) (node (lf 3408183) (lf 8117450179329202356244) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13221568645) (lf 3252619) (lf 945863679390810148) (lf 13221568645)) (node (lf 57727649128485) (lf 1135001673762045968) (lf 9003074072938827055186) (lf 57727649128485)) (node (lf 64327135043605) (lf 131952938975328) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121147447) (lf 1062924286098276360) (lf 8121147447) (lf 8121147447))) (node (node (lf 11611021453) (lf 107214866432024) (lf 972885283060613162) (lf 11611021453)) (node (lf 1089973376418857106) (lf 102266124582936) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 53332555817045) (lf 1080980466318442580) (lf 53332555817045) (lf 53332555817045)) (node (lf 114852675792886373586534460) (lf 990868890009763852) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1237015) (lf 107214598930486) (lf 9002839868166017318962) (lf 1237015)) (node (lf 94905178124557991190806554) (lf 954857689472204828) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 7852564549) (lf 14496292900) (lf 7852564549) (lf 7852564549)) (node (lf 3440913) (lf 972868788909555732) (lf 3440913) (lf 3440913))) (node (node (lf 778273) (lf 117660831187030) (lf 118760409694268) (lf 778273)) (node (lf 15772278987) (lf 8855256902879259574312) (lf 15772278987) (lf 15772278987)) (node (lf 16175194347) (lf 1062970465587028060) (lf 16175194347) (lf 16175194347)) (node (lf 3342661) (lf 1098997066267262996) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13355901063) (lf 3383707) (lf 990907372917112868) (lf 13355901063)) (node (lf 10994736874783047434250) (lf 9297978747454954586128) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 134704738771141) (lf 7822347324439237607470) (lf 134704738771141) (lf 134704738771141)) (node (lf 66528440295481) (lf 828737105206640648) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 11745222791) (lf 136352529055768) (lf 97863514603568) (lf 11745222791)) (node (lf 7852204069) (lf 1116988373152940056) (lf 7852204069) (lf 7852204069)) (node (lf 16980353243) (lf 630578720997998600) (lf 16980353243) (lf 16980353243)) (node (lf 1056879) (lf 972875385442549772) (lf 1056879) (lf 1056879))) (node (node (lf 10330428900450345598996) (lf 131954482970736) (lf 972892980178993202) (lf 10330428900450345598996)) (node (lf 17248493729) (lf 6863008536317934354460) (lf 17248493729) (lf 17248493729)) (node (lf 7584161895) (lf 134148203995184) (lf 7584161895) (lf 7584161895)) (node (lf 3359007) (lf 1098959680723877908) (lf 3359007) (lf 3359007))) (node (node (lf 2214830105) (lf 702640708586242064) (lf 129756868476988) (lf 2214830105)) (node (lf 15906414733) (lf 9150539916047970631720) (lf 15906414733) (lf 15906414733)) (node (lf 13577312605488510992432) (lf 666607514057605128) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 3457359) (lf 1062940778772611108) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1106053) (lf 3318163) (lf 828760191729549348) (lf 1106053)) (node (lf 30239724216359) (lf 7822122127965194256400) (lf 1098997069488488516) (lf 30239724216359)) (node (lf 102158438020456222141603906) (lf 95669055127598) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16846315699) (lf 990866690986508296) (lf 16846315699) (lf 16846315699))) (node (node (lf 1006739467) (lf 107213927612432) (lf 9002812839971183280166) (lf 1006739467)) (node (lf 26941189349415) (lf 9298275985030361579536) (lf 26941189349415) (lf 26941189349415)) (node (lf 9076798002144061571270) (lf 8855392018564662329398) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1153058410315055288) (lf 8707754990291166740488) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 720655664502898824) (lf 1080953531236483100) (lf 118760409694256) (lf 720655664502898824)) (node (lf 135801968418983) (lf 117654187327512) (lf 135801968418983) (lf 135801968418983)) (node (lf 876647) (lf 891789698409218060) (lf 876647) (lf 876647)) (node (lf 8658067569) (lf 972886380558991372) (lf 8658067569) (lf 8658067569))) (node (node (lf 1286173) (lf 954870335600754742) (lf 7453367412465659838520) (lf 1286173)) (node (lf 1026937276495052932) (lf 9298140883638609985564) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16846250187) (lf 118760409915460) (lf 16846250187) (lf 16846250187)) (node (lf 3326251) (lf 882786895388966932) (lf 3326251) (lf 3326251)))) (node (node (node (lf 872488965) (lf 3195245) (lf 1062950674377408548) (lf 872488965)) (node (lf 26940786663461) (lf 9150341744470226436112) (lf 9003074066341757288518) (lf 26940786663461)) (node (lf 8929206032956583854226) (lf 981901278542774356) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 136905641205973) (lf 765686710423339016) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1206973497100812292) (lf 92361661374488) (lf 990885382684278826) (lf 1206973497100812292)) (node (lf 1369121227842846736) (lf 819747494782369816) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 67626072629275) (lf 954876377143345230) (lf 67626072629275) (lf 67626072629275)) (node (lf 2072701) (lf 6789068428839538032652) (lf 2072701) (lf 2072701))) (node (node (lf 46731190542357) (lf 92369916264488) (lf 1098993765584617520) (lf 46731190542357)) (node (lf 66524279021593) (lf 7600815248872875294748) (lf 66524279021593) (lf 66524279021593)) (node (lf 1990851) (lf 990873288258060308) (lf 1990851) (lf 1990851)) (node (lf 3285391) (lf 81367887282196) (lf 3285391) (lf 3285391))) (node (node (lf 121506572230805) (lf 1116999922454822970) (lf 8707809059874974351416) (lf 121506572230805)) (node (lf 4765294601) (lf 1116987276863143976) (lf 4765294601) (lf 4765294601)) (node (lf 16980517101) (lf 1062960569982378058) (lf 16980517101) (lf 16980517101)) (node (lf 3359035) (lf 891794097059708948) (lf 3359035) (lf 3359035)))) (node (node (node (lf 882786900221427845) (lf 3506553) (lf 1062957271447273508) (lf 882786900221427845)) (node (lf 31339370061833) (lf 7822203192758487072784) (lf 129756868477032) (lf 31339370061833)) (node (lf 121510599237843) (lf 1135039059036438640) (lf 121510599237843) (lf 121510599237843)) (node (lf 7986667575) (lf 7305712368694143107080) (lf 7986667575) (lf 7986667575))) (node (node (lf 6346382602072256233604) (lf 116553869975576) (lf 891806191687614506) (lf 6346382602072256233604)) (node (lf 3825623061) (lf 119858310889496) (lf 3825623061) (lf 3825623061)) (node (lf 51133398294557) (lf 981902372954128470) (lf 51133398294557) (lf 51133398294557)) (node (lf 141304224719085) (lf 747674510937079820) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 5838675991) (lf 116559775957027) (lf 97863514685490) (lf 5838675991)) (node (lf 137451504287914) (lf 1080958479038808092) (lf 137451504287914) (lf 137451504287914)) (node (lf 15906676933) (lf 134148203995172) (lf 15906676933) (lf 15906676933)) (node (lf 3178773) (lf 7453250299084138692628) (lf 3178773) (lf 3178773))) (node (node (lf 188431) (lf 1080983768276009050) (lf 1098986069003108412) (lf 188431)) (node (lf 129207314800843) (lf 837761896110571560) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943823) (lf 1099008059235991647) (lf 16040943823) (lf 16040943823)) (node (lf 3293511) (lf 1062930883168501780) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1677795335) (lf 3539327) (lf 14496366628) (lf 1677795335)) (node (lf 129204361732267) (lf 8855274904083629555728) (lf 129204361732267) (lf 129204361732267)) (node (lf 121510330671253) (lf 954858784957300782) (lf 121510330671253) (lf 121510330671253)) (node (lf 113643749955258445950943288) (lf 909801896486076424) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 9346855575561) (lf 878294296783290396) (lf 882806686598234160) (lf 9346855575561)) (node (lf 7852236821) (lf 100062001020952) (lf 7852236821) (lf 7852236821)) (node (lf 139103053717661) (lf 74773166522376) (lf 139103053717661) (lf 139103053717661)) (node (lf 1007711) (lf 828739301277106188) (lf 1007711) (lf 1007711))) (node (node (lf 1269787) (lf 136352529481848) (lf 1062968271261499442) (lf 1269787)) (node (lf 2097312) (lf 9150404801462079504412) (lf 2097312) (lf 2097312)) (node (lf 66528037642281) (lf 97863514972210) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522847) (lf 7305712375291212873748) (lf 3522847) (lf 3522847))) (node (node (lf 6509830169) (lf 819734300642705424) (lf 1098999263142838332) (lf 6509830169)) (node (lf 43435743043599) (lf 9298122875837170237480) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175194349) (lf 666607515668217864) (lf 16175194349) (lf 16175194349)) (node (lf 3227987) (lf 909820588183601188) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 1597573) (lf 3473761) (lf 118759201587236) (lf 1597573)) (node (lf 96218610196615) (lf 9150287701274697891856) (lf 1062957271447568452) (lf 96218610196615)) (node (lf 102158438020456222074355730) (lf 954863188104085558) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 68727597867123) (lf 747672308155727880) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 9597722763) (lf 837759150552727568) (lf 91266444918822) (lf 9597722763)) (node (lf 91277957943849737030778894) (lf 819740897712504856) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 9076798001593970114710) (lf 1116992771199860790) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389615707) (lf 8117513223126915891208) (lf 8389615707) (lf 8389615707))) (node (node (lf 10134659219) (lf 1135014318951071772) (lf 1098986069003108400) (lf 10134659219)) (node (lf 1107986675685179542) (lf 1117012562409111576) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1892581) (lf 990868890211549196) (lf 1892581) (lf 1892581)) (node (lf 8657969249) (lf 972892977628856332) (lf 8657969249) (lf 8657969249))) (node (node (lf 51129505521677) (lf 1080971125167358006) (lf 8707746009480191049784) (lf 51129505521677)) (node (lf 6912925767) (lf 9150666010240467468316) (lf 6912925767) (lf 6912925767)) (node (lf 68727060930667) (lf 1098986069003329604) (lf 68727060930667) (lf 68727060930667)) (node (lf 3506479) (lf 118757188403220) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1409392645) (lf 3285391) (lf 111055640952868) (lf 1409392645)) (node (lf 31339370061863) (lf 837764098355052560) (lf 990902975675990090) (lf 31339370061863)) (node (lf 64327672045651) (lf 1135023665873649748) (lf 64327672045651) (lf 64327672045651)) (node (lf 1135043461982863572) (lf 74770817613832) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 86321394720907) (lf 11544059928) (lf 972875387455815722) (lf 86321394720907)) (node (lf 1466419) (lf 963862685005709336) (lf 1466419) (lf 1466419)) (node (lf 138003542139091) (lf 981897974907617358) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727329366109) (lf 666609717644263436) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 117108525670547) (lf 1116985074618007587) (lf 120953259130928) (lf 117108525670547)) (node (lf 16711622825) (lf 756690505747988508) (lf 16711622825) (lf 16711622825)) (node (lf 1876069) (lf 91265840758820) (lf 1876069) (lf 1876069)) (node (lf 3260681) (lf 118757188206612) (lf 3260681) (lf 3260681))) (node (node (lf 720662262378037388) (lf 1117005970372755534) (lf 1098997068683182136) (lf 720662262378037388)) (node (lf 180326886834184) (lf 7600842277067709333544) (lf 180326886834184) (lf 180326886834184)) (node (lf 15906676909) (lf 115455701016658) (lf 15906676909) (lf 15906676909)) (node (lf 3522875) (lf 9002920916466635718676) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4765048839) (lf 3375485) (lf 108858631045156) (lf 4765048839)) (node (lf 89464347826477860678582280) (lf 8855220860888101011472) (lf 1098999263142936668) (lf 89464347826477860678582280)) (node (lf 134705007206611) (lf 8855256906177794457646) (lf 134705007206611) (lf 134705007206611)) (node (lf 16712130743) (lf 9002812823478508863496) (lf 16712130743) (lf 16712130743))) (node (node (lf 5301739535) (lf 117658683621400) (lf 8707773023381373927466) (lf 5301739535)) (node (lf 7852236851) (lf 138550008840216) (lf 7852236851) (lf 7852236851)) (node (lf 68725987057693) (lf 1117012562409160794) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445872513900345131228) (lf 801717702841729036) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14429642899) (lf 119859855065178) (lf 972885283597484082) (lf 14429642899)) (node (lf 4094124061) (lf 6862972507520915324956) (lf 4094124061) (lf 4094124061)) (node (lf 7047274535) (lf 91266445205542) (lf 7047274535) (lf 7047274535)) (node (lf 3473689) (lf 828743699055116308) (lf 3473689) (lf 3473689))) (node (node (lf 1319063) (lf 136352529055840) (lf 118760812396604) (lf 1319063)) (node (lf 1941707) (lf 7822347321140702724136) (lf 1941707) (lf 1941707)) (node (lf 16040714415) (lf 6789032397843495747592) (lf 16040714415) (lf 16040714415)) (node (lf 3162443) (lf 828753594659684388) (lf 3162443) (lf 3162443)))) (node (node (node (lf 2751602697) (lf 79167186206736) (lf 1062970465587003428) (lf 2751602697)) (node (lf 129205167055019) (lf 954842292282884112) (lf 129205167055019) (lf 129205167055019)) (node (lf 8117540287063797563540) (lf 981880382721572910) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 13872528070710125199416) (lf 74773770502152) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 26940249612301) (lf 107213927710748) (lf 990893079265738800) (lf 26940249612301)) (node (lf 1499191) (lf 927843783054671896) (lf 1499191) (lf 1499191)) (node (lf 778331) (lf 118756383383560) (lf 778331) (lf 778331)) (node (lf 115457138689183988937637950) (lf 8117396131735627300876) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 6107144219) (lf 878301994572759086) (lf 9003001997752602951730) (lf 6107144219)) (node (lf 581699) (lf 9297996768450533867548) (lf 581699) (lf 581699)) (node (lf 1925227) (lf 891813887665029176) (lf 1925227) (lf 1925227)) (node (lf 3260709) (lf 8707664924895688933396) (lf 3260709) (lf 3260709))) (node (node (lf 1319057) (lf 963849490866044944) (lf 972886384317087812) (lf 1319057)) (node (lf 16040714443) (lf 9298140890235679752232) (lf 16040714443) (lf 16040714443)) (node (lf 7852679251) (lf 8117233999950018412552) (lf 7852679251) (lf 7852679251)) (node (lf 3391829) (lf 97859890708516) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 90117) (lf 3490135) (lf 111055640854564) (lf 90117)) (node (lf 417827) (lf 1134986279256260624) (lf 909834883848290372) (lf 417827)) (node (lf 1695889) (lf 9298239969427482083368) (lf 1695889) (lf 1695889)) (node (lf 16577896691) (lf 801715503818375176) (lf 16577896691) (lf 16577896691))) (node (node (lf 756683911430455428) (lf 878287698908119056) (lf 7453250308979743342630) (lf 756683911430455428)) (node (lf 130303739125901) (lf 981863890047156240) (lf 130303739125901) (lf 130303739125901)) (node (lf 12618104422856248672278) (lf 9150666020136072118318) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 141303956283577) (lf 8117450172732132589576) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 79724190736521) (lf 927848736091652124) (lf 120952453562416) (lf 79724190736521)) (node (lf 93696104730989123407757334) (lf 1080977167783411736) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827023) (lf 666609717040283660) (lf 1827023) (lf 1827023)) (node (lf 2056439) (lf 990868890009960460) (lf 2056439) (lf 2056439))) (node (node (lf 14698127515) (lf 107214061436974) (lf 909828284765143096) (lf 14698127515)) (node (lf 1663171) (lf 8855392004271011168284) (lf 1663171) (lf 1663171)) (node (lf 7181262891) (lf 111057050353724) (lf 7181262891) (lf 7181262891)) (node (lf 3227943) (lf 7453313349478921994260) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1204363) (lf 3228003) (lf 101159096746020) (lf 1204363)) (node (lf 127005875364007) (lf 6862945479326081286160) (lf 990910678565617734) (lf 127005875364007)) (node (lf 120410819158163) (lf 954865387127341114) (lf 120410819158163) (lf 120410819158163)) (node (lf 8389566549) (lf 8707610875103090622472) (lf 8389566549) (lf 8389566549))) (node (node (lf 13624369291) (lf 1080953530431176720) (lf 1062940778773151782) (lf 13624369291)) (node (lf 130853629149326) (lf 981870486713761816) (lf 130853629149326) (lf 130853629149326)) (node (lf 136354006221012) (lf 927843784262795322) (lf 136354006221012) (lf 136354006221012)) (node (lf 16980599003) (lf 1062968268442927112) (lf 16980599003) (lf 16980599003))) (node (node (lf 14161207443) (lf 837761900606865448) (lf 1062958370958917680) (lf 14161207443)) (node (lf 8120639543) (lf 1117024657037197336) (lf 8120639543) (lf 8120639543)) (node (lf 1925351) (lf 81370236190740) (lf 1925351) (lf 1925351)) (node (lf 2105593) (lf 8707854071681992327180) (lf 2105593) (lf 2105593))) (node (node (lf 85835946946058649289785356) (lf 954870335869190202) (lf 972888582535069752) (lf 85835946946058649289785356)) (node (lf 118211393151111) (lf 837764099965665320) (lf 118211393151111) (lf 118211393151111)) (node (lf 1639378441600868452) (lf 108858631249990) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3391797) (lf 7305793440084505690132) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4630814725) (lf 3506545) (lf 129749620326436) (lf 4630814725)) (node (lf 57727112241161) (lf 94567664451600) (lf 1098997070428012626) (lf 57727112241161)) (node (lf 64327672045637) (lf 1080983768879988826) (lf 64327672045637) (lf 64327672045637)) (node (lf 8121147507) (lf 118756382998536) (lf 8121147507) (lf 8121147507))) (node (node (lf 9731940485) (lf 100059182293016) (lf 93465468174378) (lf 9731940485)) (node (lf 837769598262853778) (lf 1134999473395925016) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 9224371956933029609626) (lf 8855401042256591503444) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114852675792889672658419772) (lf 828739301008506892) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 116558232961156) (lf 95669055676462) (lf 1099008059235991600) (lf 116558232961156)) (node (lf 94905178124558541550665770) (lf 819749700650844188) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 7852630117) (lf 108858027065380) (lf 7852630117) (lf 7852630117)) (node (lf 3293453) (lf 747678905225494548) (lf 3293453) (lf 3293453))) (node (node (lf 990879889489035404) (lf 1117009268907638868) (lf 9003074058645175894072) (lf 990879889489035404)) (node (lf 12175328513094792527882) (lf 9297942731852075089960) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7584211023) (lf 129756868477023) (lf 7584211023) (lf 7584211023)) (node (lf 3227973) (lf 990910675210174484) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11208351879) (lf 3506557) (lf 111057654333476) (lf 11208351879)) (node (lf 101166412513416) (lf 819734303461523472) (lf 101166412513416) (lf 101166412513416)) (node (lf 121510599237829) (lf 8855274920576303972398) (lf 121510599237829) (lf 121510599237829)) (node (lf 16577650871) (lf 7748461248061741924360) (lf 16577650871) (lf 16577650871))) (node (node (lf 13892722831) (lf 131952334995480) (lf 97860561813552) (lf 13892722831)) (node (lf 4094107669) (lf 981880382318559256) (lf 4094107669) (lf 4094107669)) (node (lf 14832853205) (lf 1135039055815114848) (lf 14832853205) (lf 14832853205)) (node (lf 1153060609204256988) (lf 990868890009862156) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 31337759285257) (lf 131952938975267) (lf 9002902918560800620594) (lf 31337759285257)) (node (lf 516155) (lf 8855220867485170778140) (lf 516155) (lf 516155)) (node (lf 16577781927) (lf 108858027065392) (lf 16577781927) (lf 16577781927)) (node (lf 3440925) (lf 990873288056373268) (lf 3440925) (lf 3440925))) (node (node (lf 1237135) (lf 1135039060579942512) (lf 1098993765584617532) (lf 1237135)) (node (lf 1941725) (lf 8043735271623384268840) (lf 1941725) (lf 1941725)) (node (lf 62129722695729) (lf 8117197971152999383048) (lf 62129722695729) (lf 62129722695729)) (node (lf 3342667) (lf 118758396182564) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 155659) (lf 3244381) (lf 6979715108) (lf 155659)) (node (lf 2751766533) (lf 6715317483540607893520) (lf 990910678431400004) (lf 2751766533)) (node (lf 50033618231379) (lf 927837192293302318) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880275) (lf 891787497707962376) (lf 16577880275) (lf 16577880275))) (node (node (lf 92368641532038) (lf 94567663951888) (lf 91266444820518) (lf 92368641532038)) (node (lf 129753983303820) (lf 1134986279256850448) (lf 129753983303820) (lf 129753983303820)) (node (lf 135804250415303) (lf 837769592691966006) (lf 135804250415303) (lf 135804250415303)) (node (lf 1153058410315284664) (lf 972886380290555912) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 9731940489) (lf 85768349704220) (lf 891820483057057840) (lf 9731940489)) (node (lf 101717107859607) (lf 1080980466318344216) (lf 101717107859607) (lf 101717107859607)) (node (lf 12987084341976450695200) (lf 828739303625916428) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1153058960071049438) (lf 972885281047347212) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 14698111115) (lf 1135002774548742190) (lf 1062950674377441336) (lf 14698111115)) (node (lf 11953940565910645915652) (lf 981870487116922908) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15906726059) (lf 891820484734795844) (lf 15906726059) (lf 15906726059)) (node (lf 3162411) (lf 828743702276407316) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597587) (lf 3211625) (lf 118759604289572) (lf 1597587)) (node (lf 8486322021408760414342) (lf 8043537100045640073232) (lf 990900776652734534) (lf 8486322021408760414342)) (node (lf 8929206034056162730178) (lf 113261241172046) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 139104664576213) (lf 7305676339897124077576) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 15944059559947) (lf 85764256006168) (lf 882798990016774186) (lf 15944059559947)) (node (lf 62125695688745) (lf 1134992876326060056) (lf 62125695688745) (lf 62125695688745)) (node (lf 51133398278219) (lf 1080966172667281466) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846250203) (lf 1062924286098735112) (lf 16846250203) (lf 16846250203))) (node (node (lf 1220629) (lf 963877533915988008) (lf 1098989367538040880) (lf 1220629)) (node (lf 3825541145) (lf 6420223628153316507676) (lf 3825541145) (lf 3825541145)) (node (lf 1990891) (lf 891794096455729172) (lf 1990891) (lf 1990891)) (node (lf 3219847) (lf 81367081975828) (lf 3219847) (lf 3219847))) (node (node (lf 85837127663780156267462668) (lf 1080966176089964602) (lf 972892980581646392) (lf 85837127663780156267462668)) (node (lf 1035945575395639430) (lf 981879288041783336) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906726061) (lf 118760812568650) (lf 15906726061) (lf 15906726061)) (node (lf 3424567) (lf 882786897804951572) (lf 3424567) (lf 3424567)))) (node (node (node (lf 10000375941) (lf 3375481) (lf 118760409694244) (lf 10000375941)) (node (lf 31338833158153) (lf 6715398548333900709904) (lf 120960775422044) (lf 31338833158153)) (node (lf 12544308438262509879316) (lf 136350985551968) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 7986896983) (lf 1098953083654111240) (lf 7986896983) (lf 7986896983))) (node (node (lf 10537246853) (lf 113254932439064) (lf 882798992432857130) (lf 10537246853)) (node (lf 8929061901273685835922) (lf 113261241024536) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 68725987057755) (lf 1135023662652194900) (lf 68725987057755) (lf 68725987057755)) (node (lf 139105067245805) (lf 76972793561100) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1677910035) (lf 102266125443130) (lf 882803388063383602) (lf 1677910035)) (node (lf 102816351084699) (lf 963864888726962204) (lf 102816351084699) (lf 102816351084699)) (node (lf 7852564517) (lf 120952655151140) (lf 7852564517) (lf 7852564517)) (node (lf 3457297) (lf 9002758786880050085908) (lf 3457297) (lf 3457297))) (node (node (lf 221207) (lf 1135024766928781398) (lf 990899676335603772) (lf 221207)) (node (lf 13893197963) (lf 9150404808059149271080) (lf 13893197963) (lf 13893197963)) (node (lf 16175194343) (lf 1098999263142862940) (lf 16175194343) (lf 16175194343)) (node (lf 3162439) (lf 990873288862040084) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13356032135) (lf 3441023) (lf 1062964968028782628) (lf 13356032135)) (node (lf 10994736881380117200906) (lf 7600896307069098344464) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 119311307415701) (lf 927837187193028654) (lf 119311307415701) (lf 119311307415701)) (node (lf 66528306077753) (lf 8707691939896383438856) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 13892706439) (lf 138549404860440) (lf 1062947375842476080) (lf 13892706439)) (node (lf 7852204053) (lf 1135002771930857496) (lf 7852204053) (lf 7852204053)) (node (lf 14832853149) (lf 666607518017028104) (lf 14832853149) (lf 14832853149)) (node (lf 1056863) (lf 801717706465624076) (lf 1056863) (lf 1056863))) (node (node (lf 10330428896601853558792) (lf 136350985551907) (lf 9002956961756329164850) (lf 10330428896601853558792)) (node (lf 1507488) (lf 7822239228152575868956) (lf 1507488) (lf 1507488)) (node (lf 8121032807) (lf 882803389875388466) (lf 8121032807) (lf 8121032807)) (node (lf 3408159) (lf 6789203541226405904404) (lf 3408159) (lf 3408159))) (node (node (lf 2214830097) (lf 756683904919994384) (lf 134154915053628) (lf 2214830097)) (node (lf 15906611341) (lf 9298113868637915480104) (lf 15906611341) (lf 15906611341)) (node (lf 13577380161132323242032) (lf 666607514862911496) (lf 13577380161132323242032) (lf 13577380161132323242032)) (node (lf 3490127) (lf 1098969576328445988) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1138821) (lf 3375457) (lf 97860561813540) (lf 1138821)) (node (lf 88859811084653856798556166) (lf 8043483056850111528976) (lf 990899677141106756) (lf 88859811084653856798556166)) (node (lf 102157552558725185994768402) (lf 1080959579624177710) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16309182643) (lf 74773770305544) (lf 16309182643) (lf 16309182643))) (node (node (lf 2885787659) (lf 783715955024183312) (lf 972878685722312742) (lf 2885787659)) (node (lf 26941189349391) (lf 756690501989793816) (lf 26941189349391) (lf 26941189349391)) (node (lf 8191327264458147414166) (lf 963870382258569270) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1153058410180837560) (lf 9002902895471056437256) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 3422724115) (lf 1080971123422527516) (lf 990899676335603760) (lf 3422724115)) (node (lf 828762948696850582) (lf 1080981565829988376) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 942183) (lf 909804096918732812) (lf 942183) (lf 942183)) (node (lf 8658067553) (lf 891789699013197836) (lf 8658067553) (lf 8658067553))) (node (node (lf 15944730714125) (lf 981891933365026870) (lf 972885284000137272) (lf 15944730714125)) (node (lf 1630279) (lf 1080949679992864796) (lf 1630279) (lf 1630279)) (node (lf 16846250155) (lf 990899676537126980) (lf 16846250155) (lf 16846250155)) (node (lf 3359023) (lf 891794094777925652) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1409359877) (lf 3244397) (lf 1098979471933243428) (lf 1409359877)) (node (lf 31338833174565) (lf 9297915697060171284496) (lf 990910678834053194) (lf 31338833174565)) (node (lf 8929206034056095482002) (lf 116559776055380) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104664461525) (lf 8707628889501600137224) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1206980094371930122) (lf 92363473354776) (lf 93465468076074) (lf 1206980094371930122)) (node (lf 1369155862660497448) (lf 837761893560287256) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 104576584825608357357961242) (lf 8855392031758801862734) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727732084845) (lf 666609714691473420) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 5704458261) (lf 107213658783784) (lf 14496366640) (lf 5704458261)) (node (lf 12416639145) (lf 7822176177757792567324) (lf 12416639145) (lf 12416639145)) (node (lf 1990819) (lf 81370840555540) (lf 1990819) (lf 1990819)) (node (lf 3293443) (lf 882786895388770324) (lf 3293443) (lf 3293443))) (node (node (lf 88521223348365) (lf 1135014320964337722) (lf 990910677626093624) (lf 88521223348365)) (node (lf 7047012361) (lf 1135001675372658728) (lf 7047012361) (lf 7047012361)) (node (lf 139104396091565) (lf 1098989367538212938) (lf 139104396091565) (lf 139104396091565)) (node (lf 3391803) (lf 9002902902068126203924) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1105927) (lf 3539321) (lf 1098986069003108388) (lf 1105927)) (node (lf 57728186064937) (lf 7895990169053459496976) (lf 134154915053672) (lf 57728186064937)) (node (lf 119311307530437) (lf 1135043457082949752) (lf 119311307530437) (lf 119311307530437)) (node (lf 16712130803) (lf 972875385174114312) (lf 16712130803) (lf 16712130803))) (node (node (lf 1171471) (lf 116559171977240) (lf 8707755008982864412714) (lf 1171471)) (node (lf 7852204083) (lf 11543511064) (lf 7852204083) (lf 7852204083)) (node (lf 68725718605853) (lf 1080981565830070358) (lf 68725718605853) (lf 68725718605853)) (node (lf 141304224719069) (lf 765688905688498188) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 3691175955) (lf 116559775957059) (lf 1062947375842558002) (lf 3691175955)) (node (lf 137451504287898) (lf 1116987276057837596) (lf 137451504287898) (lf 137451504287898)) (node (lf 16443547845) (lf 882796792805621798) (lf 16443547845) (lf 16443547845)) (node (lf 3375385) (lf 972870987932844052) (lf 3375385) (lf 3375385))) (node (node (lf 778255) (lf 1117012567442522202) (lf 118760543928380) (lf 778255)) (node (lf 8634058124478159274122) (lf 8855274917277769089064) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943791) (lf 5460866824533992112136) (lf 16040943791) (lf 16040943791)) (node (lf 3424585) (lf 1098959680724336660) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1677795333) (lf 92369916026920) (lf 129756868476964) (lf 1677795333)) (node (lf 102815948431499) (lf 9150422809263519252496) (lf 102815948431499) (lf 102815948431499)) (node (lf 134705007206549) (lf 8855392014166615818286) (lf 134705007206549) (lf 134705007206549)) (node (lf 13872528070710259515448) (lf 945830694041911304) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 26939175854093) (lf 94568469258268) (lf 891813885987192880) (lf 26939175854093)) (node (lf 7852040213) (lf 1080963973643681816) (lf 7852040213) (lf 7852040213)) (node (lf 16980353181) (lf 882780300131205128) (lf 16980353181) (lf 16980353181)) (node (lf 1007679) (lf 7231952416195958210572) (lf 1007679) (lf 1007679))) (node (node (lf 1946378259) (lf 138550009159804) (lf 1098997068280528946) (lf 1946378259)) (node (lf 17181376672) (lf 9297978754052024352796) (lf 17181376672) (lf 17181376672)) (node (lf 7584161833) (lf 1098976173398417458) (lf 7584161833) (lf 7584161833)) (node (lf 3178789) (lf 7748434233061047418900) (lf 3178789) (lf 3178789))) (node (node (lf 6509830161) (lf 837748699420622864) (lf 129749620686908) (lf 6509830161)) (node (lf 12322920488879339945998) (lf 981877084186689576) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 17248952557) (lf 7231790284410349322248) (lf 17248952557) (lf 17248952557)) (node (lf 3277139) (lf 990885382684229668) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1138823) (lf 3490145) (lf 990889780730806308) (lf 1138823)) (node (lf 127005338443943) (lf 9297861653864642740240) (lf 1098986069003403332) (lf 127005338443943)) (node (lf 120410953392339) (lf 100067101638710) (lf 120410953392339) (lf 120410953392339)) (node (lf 68727597867109) (lf 6789149491433807593480) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10403029131) (lf 954870333050617872) (lf 972885282792177702) (lf 10403029131)) (node (lf 96218744414351) (lf 837755296490422296) (lf 96218744414351) (lf 96218744414351)) (node (lf 136903762043093) (lf 1135007169977778230) (lf 136903762043093) (lf 136903762043093)) (node (lf 8389615675) (lf 945830695518486536) (lf 8389615675) (lf 8389615675))) (node (node (lf 10403094675) (lf 94569275613224) (lf 909835981346619440) (lf 10403094675)) (node (lf 1107986125593821334) (lf 1135026961187029016) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1925349) (lf 76972794044428) (lf 1925349) (lf 1925349)) (node (lf 17249050873) (lf 990910674673303564) (lf 17249050873) (lf 17249050873))) (node (node (lf 33537050976269) (lf 1116999922186387510) (lf 972886383511781432) (lf 33537050976269)) (node (lf 5839052807) (lf 9298239962830412316700) (lf 5839052807) (lf 5839052807)) (node (lf 68727060930661) (lf 909835982755938374) (lf 68727060930661) (lf 68727060930661)) (node (lf 3178801) (lf 990873288056471572) (lf 3178801) (lf 3178801)))) (node (node (node (lf 2483134469) (lf 3375473) (lf 115454224334884) (lf 2483134469)) (node (lf 26940786663433) (lf 927836090902626320) (lf 1062960569982451786) (lf 26940786663433)) (node (lf 51132995624981) (lf 117659287683158) (lf 51132995624981) (lf 51132995624981)) (node (lf 1117027414004498644) (lf 882780298319101960) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 9731940491) (lf 11543273496) (lf 9002812842170206535722) (lf 9731940491)) (node (lf 3959873587) (lf 981877083783626776) (lf 3959873587) (lf 3959873587)) (node (lf 138003407855819) (lf 1080977167783559246) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727329366077) (lf 8707529812508821061644) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 117108525670533) (lf 1116985077504344104) (lf 1062970465587003440) (lf 117108525670533)) (node (lf 136351858475176) (lf 8855193845887406506012) (lf 136351858475176) (lf 136351858475176)) (node (lf 7315726437) (lf 6375735332) (lf 7315726437) (lf 7315726437)) (node (lf 3293449) (lf 990873288056274964) (lf 3293449) (lf 3293449))) (node (node (lf 8117288054694580748428) (lf 1135020368882270286) (lf 990893080071340088) (lf 8117288054694580748428)) (node (lf 1663051) (lf 7822203205952626606120) (lf 1663051) (lf 1663051)) (node (lf 16980484269) (lf 1062964968028889170) (lf 16980484269) (lf 16980484269)) (node (lf 3277117) (lf 972892978165727252) (lf 3277117) (lf 3277117)))) (node (node (node (lf 9597689991) (lf 3391869) (lf 1062958370958917668) (lf 9597689991)) (node (lf 101716168335497) (lf 9150368766067990708240) (lf 9003074078436385194076) (lf 101716168335497)) (node (lf 121510330785941) (lf 9150404811357684154414) (lf 121510330785941) (lf 121510330785941)) (node (lf 16577880279) (lf 828737102253850632) (lf 16577880279) (lf 16577880279))) (node (node (lf 5301985295) (lf 117660831105048) (lf 9002920928561263624234) (lf 5301985295)) (node (lf 3422855189) (lf 819750793317302296) (lf 3422855189) (lf 3422855189)) (node (lf 68725718556701) (lf 1135026961187078234) (lf 68725718556701) (lf 68725718556701)) (node (lf 1153060609606975724) (lf 76969840869388) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 12282159239) (lf 11543511075) (lf 882803390479368242) (lf 12282159239)) (node (lf 8389107771) (lf 7600842270470639566876) (lf 8389107771) (lf 8389107771)) (node (lf 6912794663) (lf 1098969576328912934) (lf 6912794663) (lf 6912794663)) (node (lf 3490073) (lf 81367887380500) (lf 3490073) (lf 3490073))) (node (node (lf 1319055) (lf 138549404860512) (lf 990902974870536252) (lf 1319055)) (node (lf 1663117) (lf 927833888658145320) (lf 1663117) (lf 1663117)) (node (lf 8855513644349823500462) (lf 630578718649188360) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3195211) (lf 91263491948580) (lf 3195211) (lf 3195211)))) (node (node (node (lf 2751668233) (lf 89619861536784) (lf 1098999263142838308) (lf 2751668233)) (node (lf 8633913991695816810658) (lf 8855391997673941401616) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 9002984002601856041108) (lf 9150566940944269787182) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 136905775554777) (lf 1062924286098374664) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10035172900632860393480) (lf 783715955829489692) (lf 101162049536048) (lf 10035172900632860393480)) (node (lf 31339772796967) (lf 954865381221548056) (lf 31339772796967) (lf 31339772796967)) (node (lf 778327) (lf 990866691188293640) (lf 778327) (lf 778327)) (node (lf 2105595) (lf 8707691942095406694412) (lf 2105595) (lf 2105595))) (node (node (lf 6107389979) (lf 837765199141748782) (lf 1098976173398753330) (lf 6107389979)) (node (lf 614467) (lf 927827291588378652) (lf 614467) (lf 614467)) (node (lf 7449976939) (lf 909828286174543928) (lf 7449976939) (lf 7449976939)) (node (lf 3309861) (lf 9002812830075578630164) (lf 3309861) (lf 3309861))) (node (node (lf 1335331) (lf 981863889643962384) (lf 8117459212916736180292) (lf 1335331)) (node (lf 16040714439) (lf 1080956277062631464) (lf 16040714439) (lf 16040714439)) (node (lf 7852679219) (lf 666607518621007880) (lf 7852679219) (lf 7852679219)) (node (lf 3424597) (lf 101158828245028) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 155653) (lf 3359067) (lf 115454224236580) (lf 155653)) (node (lf 1368227) (lf 6198808649475800924176) (lf 972892981386952772) (lf 1368227)) (node (lf 1974417) (lf 9298275998224501112872) (lf 1974417) (lf 1974417)) (node (lf 16846332147) (lf 828737101985251336) (lf 16846332147) (lf 16846332147))) (node (node (lf 79174032212100) (lf 756683904920084496) (lf 91263492030502) (lf 79174032212100)) (node (lf 11611226252) (lf 9298140877041540218896) (lf 11611226252) (lf 11611226252)) (node (lf 12618104422856248573974) (lf 9298239972726016966702) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 136905641107641) (lf 882780300735184904) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 9731956877) (lf 954870333855924252) (lf 6979813424) (lf 9731956877)) (node (lf 101717107957927) (lf 1117005965339246616) (lf 101717107957927) (lf 101717107957927)) (node (lf 1585337444088922204) (lf 76972189581324) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 2056431) (lf 76972793757708) (lf 2056431) (lf 2056431))) (node (node (lf 12550627475) (lf 1080959579020197934) (lf 118759604322360) (lf 12550627475)) (node (lf 1728707) (lf 9150539909450900865052) (lf 1728707) (lf 1728707)) (node (lf 16040960235) (lf 14496292924) (lf 16040960235) (lf 16040960235)) (node (lf 3260711) (lf 7748461254658811691028) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1335435) (lf 3260771) (lf 882806686598234148) (lf 1335435)) (node (lf 6715398561535624495238) (lf 7600815242275805528080) (lf 118760544206918) (lf 6715398561535624495238)) (node (lf 133605361377491) (lf 102266124894266) (lf 133605361377491) (lf 133605361377491)) (node (lf 112434676557187077582389332) (lf 9002758780282980319240) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 13624500363) (lf 1116982327450206224) (lf 1098969576328986662) (lf 13624500363)) (node (lf 130853629116558) (lf 85768349646872) (lf 130853629116558) (lf 130853629116558)) (node (lf 16644776150) (lf 954865382027067450) (lf 16644776150) (lf 16644776150)) (node (lf 16980598971) (lf 1098997065461956616) (lf 16980598971) (lf 16980598971))) (node (node (lf 12013756563) (lf 878304193193394216) (lf 1098987168514752560) (lf 12013756563)) (node (lf 31339772715033) (lf 1135039055815114776) (lf 31339772715033) (lf 31339772715033)) (node (lf 1990887) (lf 801722103908155412) (lf 1990887) (lf 1990887)) (node (lf 2105585) (lf 1062926485121990668) (lf 2105585) (lf 2105585))) (node (node (lf 85837127537679366701088780) (lf 963877535123947578) (lf 8117477220718175928376) (lf 85837127537679366701088780)) (node (lf 1035945575865442498) (lf 927836092513239080) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 139104396091627) (lf 1062958370959122502) (lf 139104396091627) (lf 139104396091627)) (node (lf 3424565) (lf 7748515297854340235284) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9463472261) (lf 3539313) (lf 134148203708452) (lf 9463472261)) (node (lf 31339370061861) (lf 1080958478233501712) (lf 9003002015344788996178) (lf 31339370061861)) (node (lf 51132995510293) (lf 1117012565899018330) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121147495) (lf 990866690986606600) (lf 8121147495) (lf 8121147495))) (node (node (lf 95118293082253) (lf 100060054863896) (lf 7305793452179133595690) (lf 95118293082253)) (node (lf 1089973376620322978) (lf 95669054717976) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 9224371956382669815962) (lf 981901273442500692) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792889672658288700) (lf 76969840771084) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 954848892909928580) (lf 107214062059566) (lf 828760191998033970) (lf 954848892909928580)) (node (lf 94905178124558541550665754) (lf 837764099160358940) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7315693637) (lf 111057050353700) (lf 7315693637) (lf 7315693637)) (node (lf 3326221) (lf 6789149498030877360148) (lf 3326221) (lf 3326221))) (node (node (lf 270363) (lf 1135023667417153620) (lf 891820483057057852) (lf 270363)) (node (lf 12175328519691862294538) (lf 7822239234749645635624) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7584210991) (lf 134154915053663) (lf 7584210991) (lf 7584210991)) (node (lf 3260741) (lf 118757188763668) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13355835527) (lf 3539325) (lf 1062960569982205988) (lf 13355835527)) (node (lf 12349415560) (lf 8855256889685120040976) (lf 12349415560) (lf 12349415560)) (node (lf 134705007239381) (lf 9150422825756193669166) (lf 134705007239381) (lf 134705007239381)) (node (lf 2039929) (lf 972878683709046792) (lf 2039929) (lf 2039929))) (node (node (lf 11745222795) (lf 131954482479128) (lf 882803388063301680) (lf 11745222795)) (node (lf 7852236857) (lf 95663954444312) (lf 7852236857) (lf 7852236857)) (node (lf 139103053766869) (lf 1135043453861691488) (lf 139103053766869) (lf 139103053766869)) (node (lf 1056891) (lf 76972793659404) (lf 1056891) (lf 1056891))) (node (node (lf 84626873552489231146975240) (lf 131952939393136) (lf 972888582132416562) (lf 84626873552489231146975240)) (node (lf 516151) (lf 9150368772665060474908) (lf 516151) (lf 516151)) (node (lf 15503777959) (lf 120952655151152) (lf 15503777959) (lf 15503777959)) (node (lf 3490077) (lf 81370840170516) (lf 3490077) (lf 3490077))) (node (node (lf 999887088542466190) (lf 1135043456478969976) (lf 120960775323708) (lf 999887088542466190)) (node (lf 1810573) (lf 954855486422417448) (lf 1810573) (lf 1810573)) (node (lf 70926084186161) (lf 630578721601978376) (lf 70926084186161) (lf 70926084186161)) (node (lf 3359055) (lf 990883183660941348) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 286739) (lf 3277149) (lf 129749620228132) (lf 286739)) (node (lf 10773348921001831055364) (lf 6862891436130552741904) (lf 118760409989188) (lf 10773348921001831055364)) (node (lf 63228026216531) (lf 954858790057574446) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577880243) (lf 909801896485879816) (lf 16577880243) (lf 16577880243))) (node (node (lf 92368641532036) (lf 94568939913232) (lf 801731997163995174) (lf 92368641532036)) (node (lf 15839109260) (lf 9150666003643397701648) (lf 15839109260) (lf 15839109260)) (node (lf 119311441649815) (lf 927841585239539766) (lf 119311441649815) (lf 119311441649815)) (node (lf 9445854497302812229816) (lf 8117459179931387346952) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10805715085) (lf 89620667432988) (lf 909834881834975280) (lf 10805715085)) (node (lf 135802102669479) (lf 1117009263874179096) (lf 135802102669479) (lf 135802102669479)) (node (lf 1585337444088922144) (lf 76972189777932) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2105473) (lf 882782499758440460) (lf 2105473) (lf 2105473))) (node (node (lf 14698373275) (lf 878304194132918326) (lf 1098979471933276216) (lf 14698373275)) (node (lf 15369674949) (lf 8855419025868775440412) (lf 15369674949) (lf 15369674949)) (node (lf 16040943819) (lf 909834883244310596) (lf 16040943819) (lf 16040943819)) (node (lf 3244331) (lf 8707691946493453205524) (lf 3244331) (lf 3244331)))) (node (node (node (lf 7158066364012550996100) (lf 3260777) (lf 990893079265738788) (lf 7158066364012550996100)) (node (lf 8486322024707295297670) (lf 756683908678221840) (lf 1062958370959196230) (lf 8486322024707295297670)) (node (lf 8043744303020015894674) (lf 1080977171810222158) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 139104933028069) (lf 7453250292487068925960) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 15944059559941) (lf 85766403489816) (lf 909820588183650346) (lf 15944059559941)) (node (lf 62125695688721) (lf 94569274605592) (lf 62125695688721) (lf 62125695688721)) (node (lf 67626206978123) (lf 1135009369001033786) (lf 67626206978123) (lf 67626206978123)) (node (lf 16846250171) (lf 1098953083654569992) (lf 16846250171) (lf 16846250171))) (node (node (lf 1946329107) (lf 981877088682983464) (lf 990907372917112880) (lf 1946329107)) (node (lf 8120639529) (lf 6715371533333206204444) (lf 8120639529) (lf 8120639529)) (node (lf 1925315) (lf 909808494965243924) (lf 1925315) (lf 1925315)) (node (lf 3227907) (lf 801722100888141844) (lf 3227907) (lf 3227907))) (node (node (lf 85837127663781805736230924) (lf 1080971125435793466) (lf 8117513249515194957880) (lf 85837127663781805736230924)) (node (lf 8486466157489704943750) (lf 94569275064360) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 139104396091621) (lf 990902975072010314) (lf 139104396091621) (lf 139104396091621)) (node (lf 3506487) (lf 9002893894868871446548) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13221601413) (lf 3424633) (lf 990899676335603748) (lf 13221601413)) (node (lf 57728185999397) (lf 6862972500923845558288) (lf 1062970472834891868) (lf 57728185999397)) (node (lf 12544308434414017740820) (lf 138550008840288) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 7986896951) (lf 801715504489578504) (lf 7986896951) (lf 7986896951))) (node (node (lf 11610988677) (lf 113254932701208) (lf 8707746001783609655338) (lf 11610988677)) (node (lf 4094107699) (lf 116559775957016) (lf 4094107699) (lf 4094107699)) (node (lf 53332555816989) (lf 9150666041026793046100) (lf 53332555816989) (lf 53332555816989)) (node (lf 139105067245789) (lf 1062926485121433612) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1677910023) (lf 107214867365946) (lf 118759201669170) (lf 1677910023)) (node (lf 138001260109995) (lf 981879287236476956) (lf 138001260109995) (lf 138001260109995)) (node (lf 6778560549) (lf 6980100132) (lf 6778560549) (lf 6778560549)) (node (lf 3490065) (lf 765693303735009300) (lf 3490065) (lf 3490065))) (node (node (lf 221199) (lf 119857706958938) (lf 107759119401020) (lf 221199)) (node (lf 15772377291) (lf 9297978760649094119464) (lf 15772377291) (lf 15772377291)) (node (lf 16175194319) (lf 129749620686943) (lf 16175194319) (lf 16175194319)) (node (lf 3211591) (lf 8707854076080038838292) (lf 3211591) (lf 3211591)))) (node (node (node (lf 7305658333200028598407) (lf 3473791) (lf 1098993765584617508) (lf 7305658333200028598407)) (node (lf 102816082665643) (lf 7822257235954015617040) (lf 102816082665643) (lf 102816082665643)) (node (lf 134704738771093) (lf 9150512897748741242926) (lf 134704738771093) (lf 134704738771093)) (node (lf 70926621024313) (lf 882780298319200264) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 13892968591) (lf 138551552344088) (lf 1098976173398310960) (lf 13892968591)) (node (lf 4093943829) (lf 837769590141796376) (lf 4093943829) (lf 4093943829)) (node (lf 16980353237) (lf 74773166325768) (lf 16980353237) (lf 16980353237)) (node (lf 1007735) (lf 8707664920497642422284) (lf 1007735) (lf 1007735))) (node (node (lf 10330428900450345598984) (lf 136350985904248) (lf 990910677223440434) (lf 10330428900450345598984)) (node (lf 2097336) (lf 819740900531290140) (lf 2097336) (lf 2097336)) (node (lf 7047258153) (lf 909824987639660594) (lf 7047258153) (lf 7047258153)) (node (lf 3440927) (lf 801722101559345172) (lf 3440927) (lf 3440927))) (node (node (lf 6509830173) (lf 94567663861776) (lf 120953259130940) (lf 6509830173)) (node (lf 1062970471896088716) (lf 963862685677174824) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 13577380161132323209264) (lf 6567707497755597504520) (lf 13577380161132323209264) (lf 13577380161132323209264)) (node (lf 3539279) (lf 93461709930532) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1204357) (lf 3408225) (lf 882803388063301668) (lf 1204357)) (node (lf 88859811120682653817520134) (lf 702640713149677584) (lf 8707854102468317904964) (lf 88859811120682653817520134)) (node (lf 102158438002440724053245970) (lf 1116988376643207214) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 9224480056519836713138) (lf 1062924286098178056) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5033271307) (lf 819744752043212816) (lf 828753597881057318) (lf 5033271307)) (node (lf 91277957943850287122169870) (lf 94568469200920) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 9076798002144061571222) (lf 981884780768084022) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056315) (lf 909801898499457032) (lf 2056315) (lf 2056315))) (node (node (lf 5570207763) (lf 1116982328255512604) (lf 107759119401008) (lf 5570207763)) (node (lf 1107986675685277862) (lf 1135024762163740696) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 942187) (lf 945832893937762316) (lf 942187) (lf 942187)) (node (lf 8658034801) (lf 8707754992490189996044) (lf 8658034801) (lf 8658034801))) (node (node (lf 33537051025421) (lf 107214598307894) (lf 8117450199120411656248) (lf 33537051025421)) (node (lf 5839118407) (lf 1116978477548699676) (lf 5839118407) (lf 5839118407)) (node (lf 15772246187) (lf 107759119622212) (lf 15772246187) (lf 15772246187)) (node (lf 3440943) (lf 909808493555843092) (lf 3440943) (lf 3440943)))) (node (node (node (lf 2483101701) (lf 3309933) (lf 107756703416356) (lf 2483101701)) (node (lf 22542605918217) (lf 783720902826508304) (lf 118760812642378) (lf 22542605918217)) (node (lf 1744981) (lf 1080980470345105492) (lf 1744981) (lf 1744981)) (node (lf 9298276040563618513108) (lf 801715503818473480) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1206980094170578948) (lf 107213658325016) (lf 801734196187250730) (lf 1206980094170578948)) (node (lf 11216124826914795094032) (lf 927833887449874456) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 104576584825608357357895706) (lf 9298113889528636407886) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727732019293) (lf 972858892767887372) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 5704491029) (lf 1080956280485314600) (lf 129756868476976) (lf 5704491029)) (node (lf 16711622839) (lf 7895963154052764991516) (lf 16711622839) (lf 16711622839)) (node (lf 1597603) (lf 1062930883168428052) (lf 1597603) (lf 1597603)) (node (lf 3318163) (lf 891794094777729044) (lf 3318163) (lf 3318163))) (node (node (lf 121506840682645) (lf 113260637192270) (lf 118759604682808) (lf 121506840682645)) (node (lf 7046995977) (lf 6715398561528040243240) (lf 7046995977) (lf 7046995977)) (node (lf 16175177901) (lf 118761349439570) (lf 16175177901) (lf 16175177901)) (node (lf 3440955) (lf 972888580119150612) (lf 3440955) (lf 3440955)))) (node (node (node (lf 2617319431) (lf 3187075) (lf 118760543928356) (lf 2617319431)) (node (lf 57727649128457) (lf 8043564121643404345360) (lf 1099008065946943596) (lf 57727649128457)) (node (lf 134704738771155) (lf 7822239238048180518958) (lf 134704738771155) (lf 134704738771155)) (node (lf 16712130791) (lf 8117369107938839773192) (lf 16712130791) (lf 16712130791))) (node (node (lf 1140973579) (lf 116553870237720) (lf 972888581595545642) (lf 1140973579)) (node (lf 4094058533) (lf 131952938975256) (lf 4094058533) (lf 4094058533)) (node (lf 68725987057749) (lf 1135024762163822678) (lf 68725987057749) (lf 68725987057749)) (node (lf 141304224653533) (lf 7453250294686092181516) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 5838921751) (lf 117659288232022) (lf 1098976173398392882) (lf 5838921751)) (node (lf 137451504222362) (lf 1135001674567352348) (lf 137451504222362) (lf 137451504222362)) (node (lf 134156258156740) (lf 891803992060379174) (lf 134156258156740) (lf 134156258156740)) (node (lf 3408153) (lf 9002776801278559600660) (lf 3408153) (lf 3408153))) (node (node (lf 86441664369572614215221262) (lf 1135026965952036954) (lf 990900775847247932) (lf 86441664369572614215221262)) (node (lf 1663173) (lf 9150422822457658785832) (lf 1663173) (lf 1663173)) (node (lf 16040911055) (lf 6124949611188743929864) (lf 16040911055) (lf 16040911055)) (node (lf 3457353) (lf 9003074038853966594068) (lf 3457353) (lf 3457353)))) (node (node (node (lf 22541666230281) (lf 13087014947) (lf 134154915053604) (lf 22541666230281)) (node (lf 129205167038635) (lf 927820694518611984) (lf 129205167038635) (lf 129205167038635)) (node (lf 134704470204565) (lf 9150539919346505515054) (lf 134704470204565) (lf 134704470204565)) (node (lf 13872496543863466164280) (lf 118756383096840) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 26939175854089) (lf 94568940011548) (lf 945857082320945200) (lf 26939175854089)) (node (lf 11363716799950966112276) (lf 1116992771199516696) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 1135028616763703452) (lf 909801897895477256) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 974959) (lf 7748461250260765179916) (lf 974959) (lf 974959))) (node (node (lf 1946378251) (lf 138551552737404) (lf 990889781536456754) (lf 1946378251)) (node (lf 1597507) (lf 837755299040804892) (lf 1597507) (lf 1597507)) (node (lf 8121032745) (lf 1098976173398679602) (lf 8121032745) (lf 8121032745)) (node (lf 3195173) (lf 972875385979420692) (lf 3195173) (lf 3195173))) (node (node (lf 10805813393) (lf 927820693310210064) (lf 134148204068924) (lf 10805813393)) (node (lf 12322920488879339913230) (lf 8855419032465845207080) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 140753663541484) (lf 7305577260705321746440) (lf 140753663541484) (lf 140753663541484)) (node (lf 3293523) (lf 93465468026916) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 1204359) (lf 3514795) (lf 97863514603556) (lf 1204359)) (node (lf 100616656707719) (lf 774711504548462608) (lf 9003074065242245660740) (lf 100616656707719)) (node (lf 133605092925651) (lf 1080963977670688822) (lf 133605092925651) (lf 133605092925651)) (node (lf 68727597867093) (lf 747672308961034248) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 11476770955) (lf 963877532305375248) (lf 882796793409601574) (lf 11476770955)) (node (lf 131403384971431) (lf 927827290380009496) (lf 131403384971431) (lf 131403384971431)) (node (lf 136354006221012) (lf 9150666024534118629430) (lf 136354006221012) (lf 136354006221012)) (node (lf 8255135803) (lf 9002956938666584981512) (lf 8255135803) (lf 8255135803))) (node (node (lf 12013707411) (lf 107213927809064) (lf 118760543928368) (lf 12013707411)) (node (lf 1515577) (lf 131948912312344) (lf 1515577) (lf 1515577)) (node (lf 1990885) (lf 1062926485121916940) (lf 1990885) (lf 1990885)) (node (lf 17249050865) (lf 118756651892748) (lf 17249050865) (lf 17249050865))) (node (node (lf 51129237020685) (lf 1135007172595253302) (lf 8117459206319666413624) (lf 51129237020685)) (node (lf 56630687948871) (lf 9298275991627431346204) (lf 56630687948871) (lf 56630687948871)) (node (lf 1639371844329750628) (lf 945864779774967878) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3211569) (lf 81370840268820) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4630618117) (lf 3408241) (lf 14496006180) (lf 4630618117)) (node (lf 57727649128487) (lf 954857688666898448) (lf 1098989367538286666) (lf 57727649128487)) (node (lf 64327135158341) (lf 1080981569856733270) (lf 64327135158341) (lf 64327135158341)) (node (lf 1135041812513980628) (lf 891787497708060680) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10537246859) (lf 13087637528) (lf 7453313361573549899818) (lf 10537246859)) (node (lf 102816619585683) (lf 92365419511832) (lf 102816619585683) (lf 102816619585683)) (node (lf 9224371956933029675210) (lf 1117005965339394126) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727329235005) (lf 9002677717688710758412) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 85771907383428) (lf 1116985074618228776) (lf 1098999263142838320) (lf 85771907383428)) (node (lf 1531963) (lf 9150341751067296202780) (lf 1531963) (lf 1531963)) (node (lf 7852597349) (lf 4228349988) (lf 7852597349) (lf 7852597349)) (node (lf 3178765) (lf 81370840072212) (lf 3178765) (lf 3178765))) (node (node (lf 990879889489084564) (lf 963886881576763476) (lf 8707854095871248138296) (lf 990879889489084564)) (node (lf 58829979639883) (lf 783718700582027304) (lf 58829979639883) (lf 58829979639883)) (node (lf 9298240007368016167084) (lf 1098993765584724050) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3350935) (lf 8117513229723985657876) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10134560903) (lf 3416479) (lf 1098987168514752548) (lf 10134560903)) (node (lf 12349415590) (lf 9297942718657935556624) (lf 1099008059235991656) (lf 12349415590)) (node (lf 134704470319301) (lf 9297978763947629002798) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577880247) (lf 7231952413996934955016) (lf 16577880247) (lf 16577880247))) (node (node (lf 9731956875) (lf 119859854393368) (lf 118758665158698) (lf 9731956875)) (node (lf 7852154917) (lf 837765192095219736) (lf 7852154917) (lf 7852154917)) (node (lf 12839492374438441861204) (lf 9298239996915272777818) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1153060609606975708) (lf 882782497342357516) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 14429642887) (lf 11544060000) (lf 9002893911361545863218) (lf 14429642887)) (node (lf 68723570860061) (lf 7822203199355556839452) (lf 68723570860061) (lf 68723570860061)) (node (lf 16040911047) (lf 1098971775352168490) (lf 16040911047) (lf 16040911047)) (node (lf 3522841) (lf 882786895388868628) (lf 3522841) (lf 3522841))) (node (node (lf 1826977) (lf 138551552344160) (lf 111057654333500) (lf 1826977)) (node (lf 1810629) (lf 9150512894450206359592) (lf 1810629) (lf 1810629)) (node (lf 1974385) (lf 7231754255613330292744) (lf 1974385) (lf 1974385)) (node (lf 3244363) (lf 882796790993436708) (lf 3244363) (lf 3244363)))) (node (node (node (lf 79790579942186610048679940) (lf 79169333690384) (lf 129749620686884) (lf 79790579942186610048679940)) (node (lf 8633859947400709554314) (lf 9150539902853831098384) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 9003002017000365523092) (lf 1080959575597514798) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136905775554745) (lf 1098953083654209544) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10035244966473436872716) (lf 819744752848519196) (lf 1098979471933243440) (lf 10035244966473436872716)) (node (lf 93694038668630720082395158) (lf 102261024309272) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 778319) (lf 74773770788872) (lf 778319) (lf 778319)) (node (lf 2105591) (lf 9002839847275296391180) (lf 2105591) (lf 2105591))) (node (node (lf 10537361555) (lf 963877534318641198) (lf 9003074055346641010738) (lf 10537361555)) (node (lf 680003) (lf 7896161312436369653788) (lf 680003) (lf 680003)) (node (lf 8255283307) (lf 122610043519032) (lf 8255283307) (lf 8255283307)) (node (lf 3326245) (lf 828743699323617300) (lf 3326245) (lf 3326245))) (node (node (lf 303139) (lf 79171279847440) (lf 8707755023276515573828) (lf 303139)) (node (lf 13893165199) (lf 1116985074618466344) (lf 13893165199) (lf 13893165199)) (node (lf 7986896979) (lf 9002677715489687502856) (lf 7986896979) (lf 7986896979)) (node (lf 3359063) (lf 4026925092) (lf 3359063) (lf 3359063)))))) (node (node (node (node (node (lf 90119) (lf 3391835) (lf 14495907876) (lf 90119)) (node (lf 1400995) (lf 774704907478597648) (lf 8117513256112264724548) (lf 1400995)) (node (lf 16107815056) (lf 819750801236213806) (lf 16107815056) (lf 16107815056)) (node (lf 16443662547) (lf 74770817515528) (lf 16443662547) (lf 16443662547))) (node (node (lf 756683911430455428) (lf 756694357259911184) (lf 882796790993518630) (lf 756683911430455428)) (node (lf 15839109290) (lf 1080943082923098128) (lf 15839109290) (lf 15839109290)) (node (lf 119311441748167) (lf 9298276001523035996206) (lf 119311441748167) (lf 119311441748167)) (node (lf 141303956054201) (lf 8707745983091911983112) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 9731956873) (lf 963877533110681628) (lf 129749620326448) (lf 9731956873)) (node (lf 101717107957911) (lf 981901273039798296) (lf 101717107957911) (lf 101717107957911)) (node (lf 1585320401457348640) (lf 76972189679628) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 2023663) (lf 1062926485121630220) (lf 2023663) (lf 2023663))) (node (node (lf 14698111123) (lf 1116988376039227438) (lf 990893079265771576) (lf 14698111123)) (node (lf 1613893) (lf 9298113862040845713436) (lf 1613893) (lf 1613893)) (node (lf 16846266603) (lf 120952655151164) (lf 16846266603) (lf 16846266603)) (node (lf 3309863) (lf 972878684514353172) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597579) (lf 3309923) (lf 909828284765110308) (lf 1597579)) (node (lf 8486322024707362447522) (lf 7822176171160722800656) (lf 1062968272603676742) (lf 8486322024707362447522)) (node (lf 120410953375891) (lf 1080966176693944378) (lf 120410953375891) (lf 120410953375891)) (node (lf 139104933028083) (lf 765686706665242632) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 7453250302387237781643) (lf 1116999919636250640) (lf 9003074048749571244070) (lf 7453250302387237781643)) (node (lf 1071952929991475342) (lf 1080949679992307736) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16644776148) (lf 981886979791339578) (lf 16644776148) (lf 16644776148)) (node (lf 16846315739) (lf 990866691792273416) (lf 16846315739) (lf 16846315739))) (node (node (lf 14161240211) (lf 954855485616750627) (lf 118760812396592) (lf 14161240211)) (node (lf 66524279136297) (lf 1135043453861691416) (lf 66524279136297) (lf 66524279136297)) (node (lf 1892547) (lf 81370236289044) (lf 1892547) (lf 1892547)) (node (lf 3162371) (lf 1098955282677825548) (lf 3162371) (lf 3162371))) (node (node (lf 85837127663781805736280084) (lf 981891933633462330) (lf 8707773031077955321912) (lf 85837127663781805736280084)) (node (lf 963883583311200390) (lf 954857690277511208) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16175177963) (lf 1098987168514957382) (lf 16175177963) (lf 16175177963)) (node (lf 3359031) (lf 972885281584218132) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10000343173) (lf 3277173) (lf 891820483057057828) (lf 10000343173)) (node (lf 26940786647049) (lf 1116987275252531216) (lf 1062964968028962898) (lf 26940786647049)) (node (lf 64327672045589) (lf 1135026964408533082) (lf 64327672045589) (lf 64327672045589)) (node (lf 8121147479) (lf 74773770403848) (lf 8121147479) (lf 8121147479))) (node (node (lf 10537279629) (lf 107214597963800) (lf 7453367404769078444074) (lf 10537279629)) (node (lf 1089971177395601554) (lf 100067101294616) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1810525) (lf 9298140914424935563348) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672121417788) (lf 118756651335692) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 116558702747780) (lf 100067102187574) (lf 828760194950823986) (lf 116558702747780)) (node (lf 94905178124558541550600218) (lf 927836091707932700) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7315693605) (lf 115455096930340) (lf 7315693605) (lf 7315693605)) (node (lf 3375377) (lf 747678906030800916) (lf 3375377) (lf 3375377))) (node (node (lf 270359) (lf 981902379597906006) (lf 945863679390810172) (lf 270359)) (node (lf 14698537163) (lf 819747497601056808) (lf 14698537163) (lf 14698537163)) (node (lf 7449731119) (lf 120953259155548) (lf 7449731119) (lf 7449731119)) (node (lf 3293509) (lf 1062968269248233492) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11208417415) (lf 3359103) (lf 118761349333028) (lf 11208417415)) (node (lf 1400875) (lf 9150404794865009737744) (lf 1400875) (lf 1400875)) (node (lf 121510599237781) (lf 9297996778346138517550) (lf 121510599237781) (lf 121510599237781)) (node (lf 66528440393833) (lf 8117396129536604045320) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 13892706443) (lf 136350381572120) (lf 909824986230177840) (lf 13892706443)) (node (lf 3825508373) (lf 1080959575597105176) (lf 3825508373) (lf 3825508373)) (node (lf 121510733455517) (lf 9298276037806919712880) (lf 121510733455517) (lf 121510733455517)) (node (lf 1056887) (lf 1098955282677366796) (lf 1056887) (lf 1056887))) (node (node (lf 10330320810210796666888) (lf 131952938975299) (lf 9002920932959310135346) (lf 10330320810210796666888)) (node (lf 516143) (lf 9297942725255005323292) (lf 516143) (lf 516143)) (node (lf 1108016365720617126) (lf 129749620613168) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3522845) (lf 1062930883168043028) (lf 3522845) (lf 3522845))) (node (node (lf 1318945) (lf 1135043458626453624) (lf 14496366652) (lf 1318945)) (node (lf 1941645) (lf 8855392010868080934952) (lf 1941645) (lf 1941645)) (node (lf 13577380161132323242088) (lf 8707493781512778776584) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3440975) (lf 91266444738596) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293533) (lf 134148203610148) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 7600761199080276983824) (lf 1062968272469459012) (lf 1368103)) (node (lf 50033618214931) (lf 963865989312331822) (lf 50033618214931) (lf 50033618214931)) (node (lf 16846315731) (lf 118756382900232) (lf 16846315731) (lf 16846315731))) (node (node (lf 1138699) (lf 94567664214032) (lf 8707664934791293583398) (lf 1138699)) (node (lf 1433647) (lf 9298239956233342550032) (lf 1433647) (lf 1433647)) (node (lf 118211661586583) (lf 954863183003811894) (lf 118211661586583) (lf 118211661586583)) (node (lf 1121531563521802424) (lf 891787499989942280) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10805715081) (lf 107212853477404) (lf 945863679390810160) (lf 10805715081)) (node (lf 100617327796375) (lf 1135023662652096536) (lf 100617327796375) (lf 100617327796375)) (node (lf 876645) (lf 882782499154460684) (lf 876645) (lf 876645)) (node (lf 8658067577) (lf 8707745985290935238668) (lf 8658067577) (lf 8658067577))) (node (node (lf 8043618171440365453450) (lf 927848737836482614) (lf 7305793459875714990136) (lf 8043618171440365453450)) (node (lf 15369543813) (lf 9150566931048665137180) (lf 15369543813) (lf 15369543813)) (node (lf 16040943787) (lf 945863680263340100) (lf 16040943787) (lf 16040943787)) (node (lf 3309867) (lf 9002839851673342902292) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1089541) (lf 3178861) (lf 101162049536036) (lf 1089541)) (node (lf 1384489) (lf 8855193839290336739344) (lf 1098987168515031110) (lf 1384489)) (node (lf 8929188018558074372242) (lf 963886880033259604) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104933028053) (lf 972870987127537672) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 9887580933094851559428) (lf 107212852920344) (lf 118758664699946) (lf 9887580933094851559428)) (node (lf 62125695639569) (lf 783718697226534936) (lf 62125695639569) (lf 62125695639569)) (node (lf 51133398212635) (lf 9298276008120105762874) (lf 51133398212635) (lf 51133398212635)) (node (lf 16846119099) (lf 666609713886167052) (lf 16846119099) (lf 16846119099))) (node (node (lf 1946361877) (lf 981891932425502760) (lf 115455700910128) (lf 1946361877)) (node (lf 8120639513) (lf 6862945485923151052828) (lf 8120639513) (lf 8120639513)) (node (lf 1925283) (lf 945837291984273428) (lf 1925283) (lf 1925283)) (node (lf 3252619) (lf 828743699055018004) (lf 3252619) (lf 3252619))) (node (node (lf 86322065875085) (lf 1116994973108994106) (lf 945857083797553208) (lf 86322065875085)) (node (lf 7047012421) (lf 1080958479844114472) (lf 7047012421) (lf 7047012421)) (node (lf 16175177957) (lf 111057654505546) (lf 16175177957) (lf 16175177957)) (node (lf 3522871) (lf 972886381095862292) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13221666949) (lf 3449251) (lf 107759119400996) (lf 13221666949)) (node (lf 57727112224777) (lf 7600842263873569800208) (lf 1098999269853921372) (lf 57727112224777)) (node (lf 12544308438262509764628) (lf 1117024660526923888) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 7986798647) (lf 7231925392399170682888) (lf 7986798647) (lf 7986798647))) (node (node (lf 11611119757) (lf 113262784528408) (lf 7453376411968333201450) (lf 11611119757)) (node (lf 3825623077) (lf 117659287601176) (lf 3825623077) (lf 3825623077)) (node (lf 68725718605909) (lf 9298239993616737894484) (lf 68725718605909) (lf 68725718605909)) (node (lf 139105067180253) (lf 972868788372684812) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 3691192343) (lf 113262785298510) (lf 990889780730888242) (lf 3691192343)) (node (lf 102816283967642) (lf 94568469757980) (lf 102816283967642) (lf 102816283967642)) (node (lf 16443613413) (lf 129749620613156) (lf 16443613413) (lf 16443613413)) (node (lf 3522833) (lf 765693304540315668) (lf 3522833) (lf 3522833))) (node (node (lf 778267) (lf 119859854442586) (lf 1062957271447273532) (lf 778267)) (node (lf 14698504331) (lf 7822257249148155150376) (lf 14698504331) (lf 14698504331)) (node (lf 16175194287) (lf 134148204068959) (lf 16175194287) (lf 16175194287)) (node (lf 3227975) (lf 9003001981259928535060) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1122313) (lf 3506559) (lf 120960775323684) (lf 1122313)) (node (lf 96218878664843) (lf 837748701971038224) (lf 96218878664843) (lf 96218878664843)) (node (lf 134705007206597) (lf 7896161322331974303790) (lf 134705007206597) (lf 134705007206597)) (node (lf 13872528070710259515496) (lf 891787497708158984) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1187857) (lf 756694358065217564) (lf 101159096746032) (lf 1187857)) (node (lf 7852236837) (lf 954863182198259736) (lf 7852236837) (lf 7852236837)) (node (lf 14832803997) (lf 828737104602660872) (lf 14832803997) (lf 14832803997)) (node (lf 1007727) (lf 9002812825677532119052) (lf 1007727) (lf 1007727))) (node (node (lf 10330428900450345582600) (lf 136350985551939) (lf 118759202029618) (lf 10330428900450345582600)) (node (lf 17181376672) (lf 8855256896282189807644) (lf 17181376672) (lf 17181376672)) (node (lf 8121098345) (lf 118759201955890) (lf 8121098345) (lf 8121098345)) (node (lf 3490079) (lf 7231925398996240449556) (lf 3490079) (lf 3490079))) (node (node (lf 2214797329) (lf 783705503086870544) (lf 1062970465587003452) (lf 2214797329)) (node (lf 1695823) (lf 8855401018067335692328) (lf 1695823) (lf 1695823)) (node (lf 13577380161132188991536) (lf 6789068426640514777096) (lf 13577380161132188991536) (lf 13577380161132188991536)) (node (lf 3162451) (lf 93462515236900) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1335429) (lf 3440993) (lf 891810587452260388) (lf 1335429)) (node (lf 100617059377319) (lf 8855139796094808195088) (lf 9003002007648207601732) (lf 100617059377319)) (node (lf 102158438020455122562727954) (lf 1135002775152721966) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 2007157) (lf 1098953083654012936) (lf 2007157) (lf 2007157))) (node (node (lf 5033517067) (lf 878301992559493136) (lf 118758396362790) (lf 5033517067)) (node (lf 91277957943850287122137102) (lf 783712100156669976) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 9076798002144061472918) (lf 1080963973644025910) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8389615731) (lf 8707773004689676255240) (lf 8389615731) (lf 8389615731))) (node (node (lf 5570453523) (lf 1116999920441557020) (lf 1062957271447273520) (lf 5570453523)) (node (lf 1107986675685277846) (lf 119853210615832) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 106994141370981130044981282) (lf 118756651819020) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658034785) (lf 909804097522712588) (lf 8658034785) (lf 8658034785))) (node (node (lf 51129237069837) (lf 1080963977066709046) (lf 882806689014251576) (lf 51129237069837)) (node (lf 6912860231) (lf 1134992876326617116) (lf 6912860231) (lf 6912860231)) (node (lf 1941613) (lf 1062957271447494724) (lf 1941613) (lf 1941613)) (node (lf 3457327) (lf 945837291111677972) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4630585349) (lf 3342701) (lf 108856349261860) (lf 4630585349)) (node (lf 57727112241189) (lf 819749699845537808) (lf 1098997069891141706) (lf 57727112241189)) (node (lf 51132995625029) (lf 1117009267364134996) (lf 51132995625029) (lf 51132995625029)) (node (lf 1135043461982863588) (lf 828737101985349640) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1206980094371930116) (lf 11543011352) (lf 7453286339975785627690) (lf 1206980094371930116)) (node (lf 1369155862660448272) (lf 954855485616750616) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 104576584825607806998102042) (lf 963883576398102606) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 70926889492573) (lf 8117234002149041668108) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 83418980732527781374738436) (lf 1080971124227833896) (lf 134154915053616) (lf 83418980732527781374738436)) (node (lf 136901614297257) (lf 8043537106642709839900) (lf 136901614297257) (lf 136901614297257)) (node (lf 8929278100447367282850) (lf 1098959680724262932) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3211529) (lf 945837291111481364) (lf 3211529) (lf 3211529))) (node (node (lf 121506572181645) (lf 113262784675918) (lf 1062968271664152632) (lf 121506572181645)) (node (lf 180326886850568) (lf 6862972514117985091624) (lf 180326886850568) (lf 180326886850568)) (node (lf 16980484325) (lf 990907373118521426) (lf 16980484325) (lf 16980484325)) (node (lf 3506491) (lf 8707773011286746021908) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4764803079) (lf 3219847) (lf 990900775847247908) (lf 4764803079)) (node (lf 57728185999369) (lf 783705506442493968) (lf 1062970465587101788) (lf 57728185999369)) (node (lf 119311307530389) (lf 819750796135940142) (lf 119311307530389) (lf 119311307530389)) (node (lf 16712130775) (lf 801715507442368520) (lf 16712130775) (lf 16712130775))) (node (node (lf 3154255887) (lf 116561319460888) (lf 909820590197129258) (lf 3154255887)) (node (lf 4094058517) (lf 136350985551896) (lf 4094058517) (lf 4094058517)) (node (lf 53332555767837) (lf 1080983764853325914) (lf 53332555767837) (lf 53332555767837)) (node (lf 139104664527069) (lf 765688909446594572) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 12282159251) (lf 117660831809622) (lf 7305793456577180106802) (lf 12282159251)) (node (lf 1126002723126591642) (lf 6715398554930970476572) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 7047274567) (lf 909818390569893926) (lf 7047274567) (lf 7047274567)) (node (lf 3424537) (lf 801722100888240148) (lf 3424537) (lf 3424537))) (node (node (lf 1319067) (lf 131954482479200) (lf 108858631045180) (lf 1319067)) (node (lf 1810635) (lf 9297996775047603634216) (lf 1810635) (lf 1810635)) (node (lf 16040911023) (lf 630578717843881992) (lf 16040911023) (lf 16040911023)) (node (lf 3490121) (lf 91262686642212) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1677860873) (lf 136352529055779) (lf 120953259130916) (lf 1677860873)) (node (lf 102816082649227) (lf 8855364976076177129488) (lf 102816082649227) (lf 102816082649227)) (node (lf 9003002018649834406084) (lf 9298113871936450363438) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13872528070710259417144) (lf 990866690986704904) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 26939175837705) (lf 94568469520412) (lf 118759604289584) (lf 26939175837705)) (node (lf 11363716799950965997588) (lf 1135007169977434136) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 794719) (lf 945830694914506760) (lf 794719) (lf 794719)) (node (lf 909407) (lf 972878683977482252) (lf 909407) (lf 909407))) (node (node (lf 3959660571) (lf 819750800632234030) (lf 8707854092572713254962) (lf 3959660571)) (node (lf 565315) (lf 9150422815860589019164) (lf 565315) (lf 565315)) (node (lf 108807751488355205487820840) (lf 882806688410271800) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3227941) (lf 801722104512135188) (lf 3227941) (lf 3227941))) (node (node (lf 1319069) (lf 954842291477086224) (lf 1099008059235991612) (lf 1319069)) (node (lf 13893198023) (lf 9150566937645734903848) (lf 13893198023) (lf 13893198023)) (node (lf 1990771) (lf 972858892499451912) (lf 1990771) (lf 1990771)) (node (lf 3342675) (lf 1062942977795899428) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1335431) (lf 3539297) (lf 1062947375842476068) (lf 1335431)) (node (lf 127005875314855) (lf 6420223621556246741008) (lf 972888583474593862) (lf 127005875314855)) (node (lf 118211795902611) (lf 1116992774689718326) (lf 118211795902611) (lf 118211795902611)) (node (lf 8389599349) (lf 972868788104249352) (lf 8389599349) (lf 8389599349))) (node (node (lf 11476787339) (lf 981891930814890000) (lf 909818391173873702) (lf 11476787339)) (node (lf 96218677297294) (lf 954848888546885656) (lf 96218677297294) (lf 96218677297294)) (node (lf 14564376788) (lf 9298239977124063477814) (lf 14564376788) (lf 14564376788)) (node (lf 16980599027) (lf 990910674404868104) (lf 16980599027) (lf 16980599027))) (node (node (lf 14161191059) (lf 783718705078321192) (lf 990900775847247920) (lf 14161191059)) (node (lf 3825655849) (lf 136347495694360) (lf 3825655849) (lf 3825655849)) (node (lf 1876163) (lf 1098955282677751820) (lf 1876163) (lf 1876163)) (node (lf 2105597) (lf 1098997065730392076) (lf 2105597) (lf 2105597))) (node (node (lf 51131384569877) (lf 1135014320695902262) (lf 891813888269008952) (lf 51131384569877)) (node (lf 98531217821735768159698950) (lf 783720904437121064) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1639378441600868458) (lf 118760544133190) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3244337) (lf 1062930883168141332) (lf 3244337) (lf 3244337)))) (node (node (node (lf 2483200005) (lf 3457393) (lf 120952453562404) (lf 2483200005)) (node (lf 31338833174537) (lf 963864887921655824) (lf 9003074068540780544074) (lf 31338833174537)) (node (lf 46734814781461) (lf 1135024765385277526) (lf 46734814781461) (lf 46734814781461)) (node (lf 1135043461982748884) (lf 909801896485978120) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 11610988683) (lf 95668450738200) (lf 972878685990748202) (lf 11610988683)) (node (lf 133603213631667) (lf 1080956277062172696) (lf 133603213631667) (lf 133603213631667)) (node (lf 8191345281055680184474) (lf 1135020364117311566) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68726792364093) (lf 747674506507878412) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 954848892909928580) (lf 1134999476013858856) (lf 129749620686896) (lf 954848892909928580)) (node (lf 33539064487979) (lf 9297915703657241051164) (lf 33539064487979) (lf 33539064487979)) (node (lf 7047258181) (lf 6375833636) (lf 7047258181) (lf 7047258181)) (node (lf 3244301) (lf 1062930883167944724) (lf 3244301) (lf 3244301))) (node (node (lf 990879889489084556) (lf 981901280086278228) (lf 9003002001051137835064) (lf 990879889489084556)) (node (lf 12175328519692063694914) (lf 8855220874082240544808) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1957999) (lf 120960775348316) (lf 1957999) (lf 1957999)) (node (lf 3547567) (lf 8707809040083765051412) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208302727) (lf 3441021) (lf 118760812396580) (lf 11208302727)) (node (lf 11342758024) (lf 6863008529720864587792) (lf 11342758024) (lf 11342758024)) (node (lf 117112149942421) (lf 7822257252446690033710) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577781975) (lf 7305739390291907379208) (lf 16577781975) (lf 16577781975))) (node (node (lf 9731956871) (lf 10939531288) (lf 1062942977796407338) (lf 9731956871)) (node (lf 7852154901) (lf 927837185984806936) (lf 7852154901) (lf 7852154901)) (node (lf 12839366271999406669852) (lf 9298276025712291807322) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1153060609606910172) (lf 891789696731316236) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 14429905047) (lf 11543511107) (lf 972886383109128242) (lf 14429905047)) (node (lf 8389107741) (lf 7895990175650529263644) (lf 8389107741) (lf 8389107741)) (node (lf 16040911015) (lf 101161445556272) (lf 16040911015) (lf 16040911015)) (node (lf 3375389) (lf 891794094777827348) (lf 3375389) (lf 3375389))) (node (node (lf 1269911) (lf 1117024659922944112) (lf 1098989367538040892) (lf 1269911)) (node (lf 1941701) (lf 9298086847040151207976) (lf 1941701) (lf 1941701)) (node (lf 62129856946225) (lf 7305541231908302716936) (lf 62129856946225) (lf 62129856946225)) (node (lf 3260747) (lf 891803990382395428) (lf 3260747) (lf 3260747)))) (node (node (node (lf 92918464454791) (lf 107212047581200) (lf 134148204068900) (lf 92918464454791)) (node (lf 8633913990596238000266) (lf 9298113855443775946768) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 9003002018649834291348) (lf 1116988373153349678) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 136905775325369) (lf 7748515291257270468616) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10035244966473436872712) (lf 878301993364799516) (lf 107756703416368) (lf 10035244966473436872712)) (node (lf 93696104730989123407855654) (lf 1116994970222805016) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1827035) (lf 1062924286098661384) (lf 1827035) (lf 1827035)) (node (lf 2105583) (lf 882782497342455820) (lf 2105583) (lf 2105583))) (node (node (lf 10537361547) (lf 981880387217866798) (lf 882806686598266936) (lf 10537361547)) (node (lf 1614019) (lf 8043735265026314502172) (lf 1614019) (lf 1614019)) (node (lf 7315742795) (lf 101162049855544) (lf 7315742795) (lf 7315742795)) (node (lf 3162407) (lf 7231952420594004721684) (lf 3162407) (lf 3162407))) (node (node (lf 319523) (lf 1080943082922508304) (lf 9002902928456405270596) (lf 319523)) (node (lf 8781650092016033906830) (lf 1134999473396383784) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8255332435) (lf 747672307484622856) (lf 8255332435) (lf 8255332435)) (node (lf 3408215) (lf 107756703318052) (lf 3408215) (lf 3408215)))))))
set_option maxRecDepth 524288 in
private def p36147 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x200a3d5c84f0f554cf62e785f4a67706040dc533981d2039401653378a4e00841144ee39ec6440c0cd8ee2a66b4cd4220843d1f4d4cd67dd8449240910be1c2842ea40f05dc0d350978882481a824c1ed103e069c3b3c7bf0ecd3d2635283509e6f3cdc8248f3308764132286c4f70a190e4602483909d9f3d2484b819b1d9d4cce9068fc5088a492a998c5cb0b9214da997c4f70e2e1424337932d902e2136427884c9bc713dc0f684d70a11374e9968de3033e06846e94de39bf2066c6f1532d9be2376c0ce8e76a48b3f3c90b843f248910be309842ea6571c742d986da885f04a421753298a4e008411547918f7a1e42993c11f08614c9600c802101054c8e00e8082a643419c21b904aa63f017c115531d8ac6157c385531b870a047c21750698d4a0d4a79bd0691e6e10dc79d5069888a10fc83452d78e3a4b5a98cc71f06dd4c5e1c2842e8e77204439d531581ae0a5a989c6a506a94c460c081bea61f1654052827ea61b1c3c30f86c4a61707dc1b5530985424c1e2eb85d30a6d09ae100809304d54896912920d076647e2912c3b507624892982c7030df61a42981c03d104549f6100809704d53a6631c860708f1208e2a2838a841b15142c083770402024c01e826b041a0e2a3e3c8110f8d1e4e23286388f1b3a64754843d1d051e0e2b2927c8e9704d40d3464d8e3e1b7a0a9c1f30e3213dc2e2836701ae0cf4409881910d221043b4879310ce1d2c41f9301052e03f407f85eb0bda099c2ac8055012600c42c0853b04d61e3c3c6881110921ccc4118783001e145c10a81530c9a075437c81710d2a0d52980c5c506ce0ab406b8294a5ff1c7c1b852fd89ee1c6428552fb83f20dc23f9c5430fe54be6972871b0e154bde04b8268a5eb4bd42a5854724394bd6828854320a54bce094843286030d9418052f1860a49f2977c50124fe00b40be81e4a5db21a43c952eb89ee142c0d292e9902a4b9e42e8760a5cb1a8434f8536a5c716342ed4229840a08a293ec20524f94b86391833506e54b7e2e282ab0bd9206e40e881aa5bb1c8c34f86270db54b6e025929700594b6634e817b06894b5e2e4870aa5ab13fc357870aa5a718bc36e52d18c2604a416352cf81c2070e0fc8110838307040eb81c2a357145c8d585a0a59b028429485270a460a040c2802c8e6f1dd442b8736a597042c04341fd83fa46d2349c6a50e151a3e34986fd0d1d4b261ea9192a58f123c3bb52c58ffa21a43a952c3876a464a960c24f24d54af628f851907514aee2ce8517235720bc42a88209afb178c2ce48338afe16723ecc5810b3907f68c281fd23720bbc815478b81a206bc0d981e48e6b0ebc8c947298f86123e4248832841b4af43c541fd891e40ac2a99193008607f42a791b70a72147c28c83af076a466c732806107520fdc8d1857f0e521cd4106448f8aa6123c8c94735849243da394c7291f0e154c8c991b50a42147c28c8d7d075e0ed48cd8e6500c20ea402383fd005a4a5c08780848e531dec39a87c70ee61ca43ec902b0aa6464c0218377236a14e428f85192356468c1c58445075e0ed48d9919b1cca01841d483ef078602541f28ef6a357154c8c991ab088a0f5c8d951aba056154c8c9804306ee14e41c5472f8cc6057c18b448f891e4b048d1448fa36a46ac24787c10e521f641bb8519011e009c00d83af23360ea41f783c30b0642fc04e8ef70f861cbc39f8539011e4aec05851ab808640aa247c3770a72146404780270036123c8dc854f236e46d4815857f075e466c1d483ef07861f643948773105e49ac2b9859c891f0ddc29c838b086a4ac4221843d1f0e46cc8d592c3004e14740118431031610bc28c801b002635f41d4848f01ce07940da8144a5834b04961d19b075e46d2960c519004e006c1fb83a8a57f1f6495ec8550f814aee3e387350ef640ac077801b002649ac11780871cca03dc87b52b98036004c04252b78fb221543b952b58036004c959c10b01094ac62a4804108920e2a957c6110d5e0b22956c66302be1252955c7d910aa1cf2954c19d016d4a9e0a8864702da4a9633b92a38eb6207442852a188da050294fc5cf05494a761b2814f0c920c0c33b85a38f4e21a442541478d4613020a0c147002a0502046c09d01a1022e04680110115167e2d1850f0b3d4a6e94b813ca53315fc2d05297823604640f246e38a0617641ff46e18dc21bec3715275841249d23e8c8110fa14a36946878aa52b21543ec47cb8e521f2a415c8550f151fce35d85a08e631cc43f9472b8e5620aa3e6c72b0f994a4e3ee88490fe14a462d0928f8fb24a3642a882e8f03215c3c047e18e6a1f82945c46b25111dfe42a877ea5130dfc1c85287823e115c0a2528582024a0e40c928190821d2a93fc15902ba00b20abc15b02ae00b293ec06b045549ee0fb8370a4f31ec44348858a4ef0474163463f80fe020401646398c7e147431c5275823a1824163527383b2077c0df5271840a0084293822ca4df076c0f081be9d170ebc1da8e8aa4d707f41065267840a149415f822ca4c7499c931926b208a0b3c8aa5267a4ce0b9416682e12041499693282e505c2403a936c6fb03020d4a935c2d305d2404a934cffd05ba438a931d26324cf499c16c82ef2021499e81982d5229149967fd82ef21f9498e811914505ba4632930c06300ce079292fc04b0289) (ReplayFast.packedGroup 6 0x4d4a9f5c1ed02624fac6f1541388ea4a22a08c11d028550161399404a81f0604a06c26706a9502e09881a4a813201c40a540781b203f29dfc4ef0c714e6e9cd826d06e2075c0ed93bea80b0af401654038e4a4beaa00c17d02fe18fa977c0c125dd4eee0bb93baa7ff01bc0b653fd82fa05fc01653bb86ba4eea9fdc3e305194fe6064828ca7ef053c0b653f583f24bfa9f9c183037d4fc637a8484861f0c3c163535f8ae601e49af53ef82fa04e40de53ed8a1a4fae9a3816ea7d31bf438186dea7cf1d1441b53e58cb61c2a9f1c5c707e54f8635483530c1b183438553df83ee4f763928370a7b7171c14a53d983ee4c429ebc59705194f5601e80b4a7a7033c14553d180c202129e7c6ad06a94f362e2881310324bb441f93010bd6099c2cb828a90db035c2e2886ca7971f4c1db53c98e264d4a9e3c5b505194e6e13686fb0dfe0d540f0939aa78b206441f928110264bb415780d70b8a4b7c408824301fd4f0e1368286a783131c3264153855a054a9dfd39b277b1c141aa53bb8d360d1a9dcc4c525a20d4a9dbc58b04f54ed62a992888fab1f5440c53b3900212129d8c07701fd4ebe06981cd0bdd4eb69b485eaa75707cc03b93a98a1a4d1c0b640cb819604ec0dd53578e324d5c9a853a78eae1d229c8c77d0f91040603b939102014e969768746a747036c1fa53a18d5e13120b9c173034d4e7e1ca865102aa12129cec0e1273709b415148658ec61d5c0b4476ba5ce1daa3b3c76710c94e660bd869d068d4e5e02f8228a72b1edc40d9352a72703fc9c8d281103214329c7c15102d94e360c184c2a7174b1c2d0537783da4dda9c4c18d0d5e130a9c3c131034d4e1638384968bdf0d1c13382a28bd317bc37485e8a70707b49a9538181c20a8a9bfc3bb07d94df62db937b8c661b629bcc19d1ec94dde9a89375a5d206a29b9c81b0f314dc635184c2a6df170c1ca83f4a6db1c9c3e0536b825606ea9b4c8430a194d9e20584b2a6cb4d4c421c81b108521ae43580fea6c7173c15153618bb20a8a9afc0ff10d617b29aec7310f894d6e34c84b2a6b34d4c9abc6c726ab211c40a5345a6a24c5694180fea5ef090c80552eb8f8e1db23c8c7910edd4b5e4108812a5a7035c07f52a988ce050294ec73310254a160fb837290e3016c02e81e490df04e40164827a50a4d420eac1d5104d21b607e85eb10d71d3c422486981b203fa433c71310bb13649a9485b8b9e0a823dcc7b9103d215e094861305912156008801d02891e2e025878a909f08149a2484983da4baa284c7170a11210601c92a890470ca494e481d8d424b5a408c36726291fae1bb88228f7f160c97b43038e364b4a14ac367052909a61008268842b0d9418141ff83fe0852109c1ff04250a5e1b3829687870dec1e142ff86ca0bfa17ec36505f90d0e1b1834285330d9c14c438b86ee0e2a20ac37d08290e7e1bc839e88230df4208441986fa1062209c37d082512d627c84b487e713f41f947698f7e1da23dcc7bf0f711ebe3df87ae8ebb1efc3ae474f8f7e1d3a0eac81d03a91d9640e87648faf20743f5474d903a1d323dec81d0fad1d6e40e875a8f431ef43d0477d8f7a1df23a2c7bd0e89003e408800e901f2044407474390221d0a3fac8110fe920fe420883e8fd321043f447d590821f523cbc8410f2d1fee42787fa8f4b213c3d24801909e20023e9c84f0fa5211e42e885a900f217440347f990ba1fe23d9c85d0f651e8e42e87a2904321a4410473390d21cca402c86910091ff643487fc8fcb21a43f247b190d21ec23d3c8690f4d20e641c8846901b20e440647bb90721eea405c84910151f7642487dc8f3f21243cf473f90921cfa3cec8570f391dc642a87708e4f215439347ef90aa1fba37cc86d0df120a643886f8904f21bc37c482590d61be2410c8670df1145e41285168ee3208428b476f9052145a3b6c8270a2d07563b781d48ed31dc40ea47618eda0752399c76903a9003e399800e8e5b1cb400747278e4e003a285c1ed09ee142c40a885d0ec205dc0d3885b0d361b1440988690f620b7c1a2434986c60d221a0c36306810d161b18344868f0d8c1a344b789f212da259c4f90965120e27d8482890b13ec24243f589fa0fd21e0c37b07810f161bd83c4877f0dec1df441786fa105a9a9c4f70a11141627b85048a0f13dc283439186fe0e420a3c4ff028d4c7e102931ea64f0e1499352f18aca4bc29a8c1f325f949f62c1927ca5e7184c97952b186ee4ac295ec06125794abe10492aea5b30d8c96c43ff8a060ffa13ec20704f909ee103827a897b13fc25e43d387060f4a93bc20924ed10ae1c2842a845708141154227840a089a116c205045909fe103827e8587082416142c784120b1a219c385086510b61c2842c844b081411243ab87020eaa24cc5010931125e2808496892b140424a42cb84120b2a162c20905890b2610482c88503081c14043ad87020eb21d4c38107510e961c083a4874f0e041d34431870a10c2248c5010921124e2808492898b13fc26244c189fe130225fc4ff097d130e27f84c2a61f081c98753298a6a4ca29a7c1f725fd4ab628092aca5a30824968534d90ba216c362534b808e4c8c09e534982d24d1e40b8757909e1d5a9a2c2250456157c1515343a01e1ae48045341823e05123b5c76b03a94cfe29286368f13213c3c44803903a)) (q (ReplayFast.packedGroup 6 0x5412addc5010a065692adcc453072156de0d08b54ab6b02942ca83d2ab67182416455b1909a19da0eec70103ba0dc2a90c0432a4152b6027846b02852c6ea5695b1162e136458d55b1899a134c59053db81b64f6aad7c5b1080d56b62d885f4ab571c649a88843908617b239fc0b10e7e1cb2ad4c0ef080d569e02f8088885b047c21652f3870a4bcaad2c061074d568e5c384cb16fd56862bf95698a8a55a2acfd32d26a55676102825cab3713dc26a861d0a1256669968672a95b2a8ca568aa4ab2f11741c855958e421a42349c71d0d251ece3d98344ab27564c16e82df1bd1564e6f682f31c05564628a8416ab1f1a8c25e558d8a4a08aaac5c27d0a4608a2ac4c255201d561e1f783c2ab0b02540585583894e5604390870aab03129c32b849e878702542bf83c2aaff0c14115557d8d4a1b6aa3cc55928f155ee18282c6aaf3198ca575291812a15fc94883c2aaef4d741c55575846249aa3c0c7810ee955ce021854d071555c608b8601082d55be2a7863caadb16042d04ca98d0a18e25bccca9195a13345bc551f808a547aab5c77f042555a61c587290b395486a90926aaacf01540b1807caacb10fc1c55521aa421deaab1c09509560f12ab0d2c70b39556eaad8772aab3556441a555f80be51b2aaec73d2ab74a541e155598e8654e2aabc607262d555635c9298aaa70a34142858b05011d863d58760aaa31cac2bb554f822e1c9aaa6c10b28d9552e0a894a72a934a8c0b45547845a017c13255458a4a089aaa1c52b0c6d5506303811f08c24c5aa9fc011003a050aa9ec2c50586149400e822caa7702741405539812602c2a9bc595014a0a02a9ac5810ee154ce2c183c2aa631fd43bd552f8aca01ac116552d8cca129aa8ec0952a3954ae243952980c20eaaa93c0970b060f12a92c0950169548e243849eaa431f1c1c5551f80c24acaa8ec77b0e8602d26bec53b1af9546e30482c4aa33024c05a551788e606dc0a055158e7e1ddaa09c04f2825544e0239508aa231dd43958777091e15042f1859d0a2215daa87c4872635543630081170829542e02384612a13047c0a155078aa611a41c854138aa6504aa82c04f2511540e2a98390a64f181c993550180be0892a7ec525075253f2a7fc207040a0a82a7ec4290931184639085f48c1b1844306542d8d361b1a99cc02d267250b2a7dc62b0c664c1aa7cc5c5055a17b29f1c0db27c553de37e87070be953d626586990e2607b4433835f28a951ae0f980d928d61432a79c0c703ea06faa78c18d0d5e1302a77c71b0c5e1a32a2bc71328ad53b60f8807727d953ae06e80df005953a60bb94e78d360d12a72c6610635538e38984cb26a553860f5881310321ccc940819301f5501e0f99406a9bf07cc28654dd83f2533619c94cca9b70a94a6cc6ff24f5535e1ae8c26a9ab1eac3da476f8efa1dba890d12107624452a69c4d917d55346125900aa99f4d5436454cd8e460dcaa65d4cb299a40bc12390faa99b09541278ffaa99738dc73482491c09532640b8819109a20fc33b86f50bcd531e28694c5a97a530e3d7881ea983115424c52db813a081c96d54bf89a61344665537583da05e4266937526a5529619494a4a97b0ca40a78649042952ee22c84c4a9732b4c6248c1b0ade208aa5bc19f03423ad2a5ac647294e214440d88030a1a071c24154b3a966311c2668b54a967132c26c8b4ca96315bc60254af82be1262a56c4cb155552ae34c9358a95307c40b654a78c8e19caa52c14f2751528e291827e82fb05f40dc54a1824e048c0f2549f82a24ea2a4ec573076d526e0248088a933106c2485497837e4c440bf827ea92b004c00d8088a7531c5c437c1f12751032e27780cb037e06f405e886ea92706040f2549183020d529fbc07727ed499e59384cb16310c3e933830ea8cb13bc0659465005951160aa9444a91f5174931548d813a522e2c5827ca91313cc36f5487830241a231dc6090c75521694180fca90703a411082a4a72707cc9c95481808a0342a3fc41b09294a7627b8151253a143207ac17706c607ac07a81a301e603dca3ec7610eae059207ac7630ebe1d5c39980f502c951ee2a78636a8f301540ff54498bb25122a3bc07702d951d609781e9034d51ce34c86c6a8e31d6c3d6486590ca06b2a1bd437034d51be16e8e4aa8db011c042546b87e61fa63f48818a8d3033c9885467841e0972a32c17d027206eaa31c2bb25b1518615d8344a8bf13540f89456a79b0ab49e6545d823a0b0aa2dc15f092d51661578bb0a8af4d4ca2ad3550d8931b606c80d718d9514e219847ca7e31f943fe93f107e94d663899358a8a30aec8a7544f854a0864110833aa89b0e141c184bea8970aec871544981da0a92a23c16d03a203faa22c6510601510e1e7818b098551060238085287f007409e543d8c4604d47e753b3a7661f9aa1dd3a702c950e63b381a8a86f1d943db5435a74e03eaa19c7570ec10236025808ca8631d9c362542f80960342285c4d90a1550b613782a2a8570d8c3d88733068a052415c8316a85304bca13c14f02d150961eb84c48f13085c15281e3063109663c48258a847159403583aaa837053ca0d536181da4d82a10c57325bd507e05881738e8a1f22096c12d02e550762ec8406a8370c849d5541980de083c13146ad8d5a09d41aa5417808e21c40165415a6aa) (q (ReplayFast.packedGroup 6 0x1c1437f86df20f206843b8825f1a7e154c1c7838d21021af45aa8c39038210e4a84906a9a7f41441f683f9257a0ebc82d47718342146c28c825b1c2a03dc01880b70e7a20ac1da90510aa60f5484090650d7a1dc452484030bb534f61fd963492cf1adc117851b0e0a1bfc1f283e107b61b7c4b385e329ae314419e86bf209a41842bf8d7d105e20ac3bf927d076a3fcc708809d04b609f47f2828f0bb258ac95e805920ad259e1f08831a0a220c412f83af1fd6416a418c25b2cc91dc6147829d0f7e3fda35bc7050dfe1adc82185e31d8a1dc412f8831206a154c1ee86db208a40fc4b1c6b918a120c64b183fb1061258e95e8831875e40da3b8c51b0a32096c70380f7148a100c2ed821907660ea481b46b7845e0c7429c87050dfe16fc1f283e107b61b7c82185e312ce258c6288d3d1a7e40fc81a90390d721ad435b857f1afa20bc418872b076a381c12d8fdb0ab259743b84feb87f64af219fc7050dfe4b2c19f8fef264608f475f8fe90bc63fac36d862d0aea313a7f5c5e318a21aec35f8feb1fca154c1eb8fdd1fc200f42bf80952b4235f421a882f106a4a543a183c5016a12a40c884f4a6474b2c5d785e3272e155482883b526463852a7fc56f17614c8e38486ff29fe598423980472646050c0878107252d59867668f3f24f6066c59454ff9d9a41e40d0927b16514e5e38286ff0aa60f7436d908120f21af45d94fefacc60cfe18e87050dfe3fbca7f86db0dbe4df4316855309e659ac12a833f0bc6407e61a8c4f16a2312438b9660867f146c28c8e1500be4e5cabf829d2cb6407c7fb833f184e15c4614566b975e178cb35966da0a259961da8e14a9ff147428d85190dfe59b412a94ff0bc65994a6b54ff8a36146437f8e1500be55fcb2d94feacdb4b2c28d8519175e178c766966b1c2a03dc50e8403259e176ab35c51b0a32017c9cb957f053a596c80f8ff7067e2e8ab34c1f502213fbe965851920863b142f18baf04aa381c9cb828f053a3fbc2c08269251a35f2965c7050dfe0f9436f92cb2cc659a42f18baf18a208f435f8fe4acd33fa483c823d24f62ecc594966789b22eb2b31d0431fb6178c11e8baea5971c1437f83e50dbe147428d85192596598cb32d65b2be70c14af9957eacc7535c2b9927b17662e8c1ae8b28a597410c2f18baf04aa381c022805f259559869f58ad4acbf1bfc628835f24f62d42b2ec5770c8620844258672a9af49eca6b565b8e0a0d441a9829d014209f2a7fc37124f6535c15781f9140e28e41ae8a48a9af2d44a6b8c50a67353fc99c53ed83e24fb294ec1f12539513e074944e90db0ab4436410183de0402ab2c0412ac9559e11f9566ab371c3cacd551184925442a55c4cb29550c3e033830ea8bf1c4ca2f53f783de4fdaa1ec4db2879142e1ad850aacb3593c44648db83da236ab0ac1f32c29582e266960aacaf00ec9355655807a0e2ab29c545253152fe26694bea6fb13b49be450989ee1422b28c72506e508760ad821ca95f198ca5752c1806a4b02a3cc24328f1565e2a99596a9d30d74a74550f88ae543a433c1ed10cd4c0e1bb93028f7f08043df548d85065232993c461264d593e154891aac9b178c5d7564ba99609141298e1284d3024c2c08268ac934a5c0a25647808e050aa2dc66328b54d5e26c9356ac83139cb2056458c920c02b21d3530fd20fd2b20c41b2c7f060c260563d80920212b1dc07b064a52a2b1cc7070e0a1854998563780d20e9aa7ec01d02b253f2b1ac55d075158ce03281e4843b087418c54d184a2095ca685631ac623dd416a8f38ac630bb416b9018ac5f07d406f81e4ac5b110c2248fcaa14f429c92e962b8ab2084ab14d62905ba0b6c7d956299ee20bcc8b15627ac4e45ec1798f76ac4f0b7416d8fd2ac4b183416445038a06038c0f25623840a0e042b292e4a95f52bc0af8455092d236e266935291b3236446d8536ac43202c3f84b85955204cc5c2561f89ae3f0ab0ece0f1ca60b5473a561b98fe035c5445619881613447de42f585760bd2b0bc5d10a6d585615680d7290a4d42b09c0d90b860fd23f0c3c30afe0fbc3f0859c8e6f00ec12380f724d61cdc03e56118dfe1c1436c560f8e361a2296cc17706b21c5c0f684cd26a6205c4098815109a1ec4973867925b20b7c0d3560d974e01d451e45ef82e207842f7560b82f2581ab04c1ed034d581e0f681a8ac0b1c5ca53560380be0212b00c84d0ce557fe15780feabfb182431b55a3ab462e02afdc71726e9564625595912ac557e613693128fa31f443bd55f7823a0512afac77b24d557ce00e82c6abe310d424f531f84b64c7aaf7c09d04f957b618282c4abd7155c8d5482783e6209aa9ac2010a7654d266ec0cf24bd2e6e66e8b9aabc7578c5aa55e9834202d2af3c621199d5796011814499bb33742668ce2abc731342668c46abc3047409e55df80761504124926a82e705cc05a55dd8d6213d2991c0472646050a960c5412581576e2a0926aabb3162c13f47e18bba101a256c0d927250036255837b2ac61f7c3f087310eda003420b41d5895e12b40ea55d7808e096cad355d58aa24a22ae9c58b0b794eb638c93acaba312acab855cf8c12573608e82c8ab9754640b987eaa567011495955c9909a2092ae3d32d0ced57169a49352ab8707c4ae0c1690eae205c28655bfa57e1faaadec55308d2) (ReplayFast.packedGroup 6 0x1e6c2f285e30f3a1dcc3bb882b252a1e7c75582b10bb608b49e5965b07de014c1e185e30bca14e41fc88230e6e3a52158c28f053a0ac413480f71c613aae10785191bca5a1c78983b11e1a3aac2ec97069d57146c28c85db051e0a74866479b84be083c132833906661e6c7558f2501ee27b451b8a470e2a208a3cdc265067214e43cd965c9ddb3ca416e82f31dda49dcb7750d38092580a866ced707aa1efc78b4f15a4d6595c0218f0c9e1f55ac3b94e97ac8e38ce00e80849c47483c1d792268f433fac3d04de7a1be43341d790d28f433c94b788f0e8f3b49acb2b80351bc91e6e2ec828f045e097c107829d043258d43cd879d2b26388a3cec03b24d61dcc415951501ee3aac74883af0f7e3a1c1ea8e968f373c946f383b31e290006b7b833f2e0a5a04054822f0a722b5452281ef00ee000460980d704ca2b5403b81ef063a0ccc60e814f286a05b2109d28101f5000652280a90b7e0a3c2ec82b3185a1e6c3d0879d01b220ac3bf88370eea03ec935874700021f941fa83f3072e1efc10988331c4738cc14e8e22ae0b1bfc95c927b29015a4615d8a38ad035c142f185e5283a099412f831d06660ce410793cb2cb6192441196812d215c1eb4793cb2cb6208c4f65705a83a099418e833306724f2cb2d86490e2a15bc755968f2d2148b67559219076248b2b81c1f30a1a4a0c07d57018f4e0852b7fc6ff06e15bf67e282db22dd5bee3ce877524d5545601d95152a715be601d80032a2b54549354ea39d46483c1d89226ab27434c1d990dea56f564c6fe82db1cb11b262059242835b4adc1e241ab8ce206ac0e281ac8ce3187c38887630eca2134431930d0d921bb433856f7add25bd637f92faa6f71c1437f84c709ae4deab79c03f24d505be33c88510eb605ae0b781c702d55bc61d78f14addf3ae42f18ebaaddb072c0d356eb8932102422552e989b2219c97481acadd35074b4546718bc619c2b73c12f2dcb1c5c9f656e38c3e04bc7d0568bad162ebc52282a918255b86389850aadbf0ea4074829eadbb4ae420385d904f95b6e27783ecadb3129c252845109315b5e0c2863eadab404416f8f2eada75b4c197832313e15b4e533832114015b461978c00ad9f0cbc4f556cdad9a0cbc1918af2ad9b32741908b22ad97019c115566dacda41f2b64c38d0aa9405e82e8f3505be405ab63c05d09315b1625396c3a95e1292b60c4e90db15afe0358228ad7b37fc11e8e12ad7741c42f19072a54b192495293f6ad73564c70b56b78c4204cc7e456b59d4a494c1da9210ad67187cacc850cabcf187caf356b18c92566a745cea11d163a02b57ce931d5a0ebc74456ad80d212341d556abad4e2dbab54cb93199250f467156a783e219240a787170a1a205cb52c7570f562134b22816905be19cab51cfab2c5a3f4ab50c70f0c3e19cab4fd49504f95a76838823d1fc55a6e02f805d06355a6638b905b83e21432764d07d1d92416ab45d68b05560abc51a569786760c2c0f25695958a0aac5565693829e21bab48c9ed148607c4991568f855a01dc562568d8e521faab45ca1d055a2e7ab35c0772cd54dee9bd8ba6ad1310d40a0568787f65a1603583a8ad0727b4b40c2ad15894f2e60382ad146d1f9e9e587e6acff383c82583b120a959eeb3d8ba48fab1f54286567d80663822b3dc395175159e638b9322acef3c9c07b8eacaceb27b41578aacace707b49915671825e5702b37c13302d159ae03d8a1ca8b35164523566582d2072c0d156638aea2ebab30c1e3022147f61d983b523f9597e0fc8372acbb15bcb2d52d78d3a4b5ab2dca472b6f0ab460a55b1982e0ab452454ff9872187c61b4ff3804603427f2c4ed0db121960f48864867f1bfc19f8fe51fe60db2991d5c70a1941ae10b8318828b13cc0a24ff38dfe41ac8208ff324f62d441af8c510c6630d40a081351e793fce83590410dfe4c8c7f9833906e249ec0eb94ff1d9656c4adb863302823cf40cd8a952bc704cc5a455b78f2641c2ad8d0410e0a1bfc36f95b720ed53fe38286ff07ca0f6c36f90770986578aa6bc7432b093fce835932320821c1437f8ff30dbe18cc9fa927b07ca05047658f3d03364e5e59482af140d4c8e82086bf20ee41c434292eb88ca129a965c435257b1a14253506b8e0a1bfc36d9041257a41ac62852bd8e0a1bfc36d9041257a0c742f2833906e20ccc0f3906b18a6313461080b38166143205bc6490ced02ce40b86492b61000e05b800301654af637f92bd18a22ebc35d837103f22b5452280750116385a95ec6ff1fe641ae35d907ea0cb4bac9584ff3a5f63fca80fd32d0a193fde04780b09fe72ecc1578a489fdf038414f4fe5867e41f2766c819107e179a19fc6ff067e0db2764c3af20a1385614e85da9a7f53fc5d749678c461884629483183ae0784088477183ea06e235bc15110dd0e3e03083a8867f0cfc18e87050dfe1adc4b3838f0bc61dc412f806f1fd620c41ee85552cbe4df431684f3203d20c638286ff0dbe314435d86bf20f6415c2a983af20991dc6117831d0e0a1bfc3b884c707ba1554b2f86b126fa18b427984e90b3e30d46278b511892310c41b871703da04d428481790f42205c42482b70eae03dc0b78ad48ee3147428d87050dfe1b7ca6b8c512cb61afc1828ec924ee070479d819b16a10e3e1c783dd10610e3e4b386b71d9a)))) (q (q (ReplayFast.packedGroup 6 0x1bfc2df8665065e1a5cb538813102a28dc3f2884706664f8c1fa837303fa0e5c0fb84a7140e4df41c68a48916f00042e782f726f617342d788b714b6293c4f78a5703e21a5c40b8801219a294c383832f2d4e292c199821d03fa58d425394af2d91257e097970902d5256e097972691770c7413248b7a6f61dbe37f87548d2f1c5c28642f78dfe49ec00085cd05ee5cbc06b937b0bba2b4c54a85190dfe1c1c34b8ad72dde0ce4a6686912e62185c318826503b2127c56c8acd071e126443384d9026a5ce234bca95159616fc383871728d6537c40b8813102a1fec3f2884707ea0e4c1cb8395159e1a5c45d88b70a721c1437f937d071a2b6234bc665159a129c26b8621026a112c2048490871b179426c835f261a15fc34b92ba85ef5cbc9bd838d05ee1dba3d1c7a72e6d1dbe37f8c4b0eab0ce41b642f78dfe49ec197866500ee07bc06b80010b9a14e438286ff0b7e30ac4af895b169e04bc0b587530eb21f9494093e307ea03ec1cb82f7189a4df46198141094e5adc7e28553075e3e9a17bc32f025e05ac3ad88510eaa1e8c387835f0c3e05bc17b97090ce6577c2bf86430edd0e3600093df2e5e00049bd807703de035c2e687050dfe16bc1c696eb2e764df4af1973116a60db418e833902d630dc3ab84d7102e141ab9dc5190dfe1c1c5aa8c53025e5bbc19c94cd0d22185c31881d9093e099461c838f09ae126428397398812205c3fd844aadd701dc0f786ff0b7e1c1c389972b29be2d1c5a9881710265bbc19c94cd0d221fec3f286170c62076424f83f52bc62d241c984d52dd50e3603b80d70b7e1c1c332832f0e2e52949d494df29da5c0c0a488132bc604bc05487e5071a2d1c5a193e307ea0ccc1dd839303fa5b641f657378f620bf41488342a87750ec07d5735a692141ab99c4d703de0cbc38b95c101ee4faab97d37b0002173c562807703de173c37f8c112e5e2d040fb8373299a0c741998c152d4e301ab97d72f2e560cbc60b8c152e6318b4b7755c1825e0cbc38b94332b815cb60af831aa6f74dec9ef8000a6f700042e7937b2e465c7cb98966b03d204bc19580010b9e1c1437f97252e5605ac524875726fa205cb968a3cae6300042e797232e3e0cac15480752e4a5cbe0f4812f0e0a1bfcb95816b182e1d5c9be8817181a5cb626b8506a6f700042e7808b155a28745cf966b03de035c5568b29025e17345d285af0e0a1bfc2df8bad2e562ecc9bd937d0a0e05044098df91bf61f941ee83f5075e37cab95c12f06be219c26c8817102a1d5c973816703965822b94c2471e795c9e1af92e8ae4b290c1548c10ae4727b41548ac4ae432ec452382a918295c7e50382a916815c6e52482a9182d179638b861f299d00062f2800115a959d6b138fb707664ada000d6750bca00042a796ef15ae1c54b8d571d82aa120ab8dc59715a65c6c2db8ad8ae371bfc30f94cf24f62a52a67c4d910ce0d7ca6756758dfe4bec2f29674970704bc0998b82abc704bcaf15719829e1d5c426816d04aa02dab8bc07529495c56037825ea09341249a9571386665c4610b825cae1f0cd4345570d83e207bc516570b8e2e30027f5c255048e3faab78cb812d4e2daab5ccc192d4e30cab13d6271fd73facb78907ea56f4adcb5c57098c3e1c3c3aa875b108e2144b6ec6c30dda19ca2f2d6dd0bca5bdab74c33306d95b76b7a96dd2dd15c1e0978168ade30b7c179901cadbb00042a796f52dba5bbcb785705875e3eb2b78d41d2cb55bbe37f870706721a2ab6ec0010b2e5bd42df856f1d9a5074b40ca43055a3042b2ecde7183d572634c95c8ac57384c16e8e56970b04bc5c256298e2613549a953b3a7660fd2ac9c40b090555ae1d78fd2aab707d42815533857241a2962c151219a4b140b64ecd83e23b32a63c15908613ebe7d38faf075e3f12866c151219950ce0e58848a547413c1238e84a44f077c18d5225829e591286fc717211d43361ca90a78c8e1212847c1f1298d411e38c850ca02f1c642824febac4e3cf27dbd629202d3c9e0e883f49d1748947454f25876a0ecc8234f1785b60bf278ac56f1d993bb632483290ced3b3638c8ecd0a193baea19816880035bd40004ed78dfe597a755d2a302d9379e0a7871910dd1e86253841b09491e7624084a48f37156c1cf473785221efa0c2c18d030a10c219fc71700a705b4951867280030cfcb7b800100a6179637f836d15aa0c741998339183a313cb538c488563057c18c42698eee1e7c1594097a69e18e2029c22f0a3614e415892b900a6178c04b803b2cae1dcc3bd882b252a1d0c20383ef0bb20fe41e1827d21ae024c13482ad0161025e2f192b9045e147428d8539080e0fbc2ec83f904fa3c5c76b80970bca154c0248f27010a007402f825d06660b1c16e8eea8bcb15fcaad8f1480a70ac495c822f0a3614e40298f25007649ac3b9882b252a3fac20383ef0bb20fe413e923b0bca437c02487bf010a0a4402f90a28bcb0254a998de680a70ac4117851d0bca00ecaef87730ef620ac3bf87430ade1cdc2a98049010a014c00e805f04ba0ccc19c82c7148e0ab4b1590a705ba423a39bc56f0a3615547f596dd080e379c2ec83f92a32596ca9c81910c620ab40a08c0d158a1efc0998fb68bcb0ac428e87a10aa60124042805f04ba0ccc77642b1845e146c29c851904ca097c1998339041e) (q (ReplayFast.packedGroup 6 0x8a27f2c7050dfe3f92ae2c7132b894df6389812f09b256c2775c1511dd54b8e7a082311e953f962d88fe4988b129c24a45d18e0a106cabc84bd0aba0f1c97141558dfe4bec0aa44b1aeb6125a0aad41d0dfe0554b908a4706da1bfc18e833324f62b5c60f814f1896174462784f703e61724a0e974916a603d461486ff06e2075c25840f586b203d2258cb5315ae312cba48c1f029e1c141a9835525a209f405284c5188a1334b9a4155a83a0554521972509621bfc93d833318361924569831d0ba231242e68c2b09fa507460880d706ce07bc5a7812f15a6053c38286ff06e2075c9be875302d14df63d3873326fa0c020aac1550961423e38b908e89631bfc1b64155a9b25804258815495a3075c1b84945928a0aa448e4acbac9e250a0aac71709ee1744a0e80010e0a1bfc56a89ed158a22e445e8a952e4617340f980d726620ccc5658155083a2b44409886726a62b64263973c95a30d9c2df87070fca4e8c56883930e66052424c44b1863a5074258971f06665d1a258c1f1063a1c5ca1b96b92dda0ccc258974f825e53b2b76c31d283a5a2cb76833aae7b18acb9bc5b10db15bb62e585c9025e07c4000870527ba075cb7695b126a60d6440b88150eae4b9c0b581690396069407b8a392ec22242b76c705098e16c432656b9863a5074b8d83332d4e3082b00c6ff24f61bfcb00836cad1f03dcb95560d89b65cdab00d60d06660c74b008a4715ae30dc6258b53183e07cc09784d72e795806b068333063a50743829601148630445698b4f183607bc06b8367025e5bb40a786eb02d21d4c3d387332c8a05c49bec17705724df2b00c31d0e2e580454a8b49168607c4b4756018e2e0c74b5c8acd158e58046f156b9863a5ae4b9984b0981b5d3c606560da83a5c8cb9097252e3e0c74b065723ae462ab2b06c12f03da1c5c34b93ed102e583442697330c4219d412a8a1caf1b1c3cbc6578f83be051abc6c1ed286d522638286ff29115e2e1d495788e9705dc1ac874aaf13178c7ce55c583e204cc26a95c4a68f4d1c9a957858ade19da2e8c6ff25f61742bbec04b02795d462c285bcaddb30cc5a7977d18355a3e0a79788ad0708141048314acb74cb433a543786be50daad8c1e926a6205c40a875725ce5bb40b4543789b2187c9e5d75126a54dbea74835d02ee50da51dc56f0ce91a36199965e8ba31774a0e87072d16596ca66833903b21a349e583170ba21824b77468da83a1774b4596832cb65334b40871903ee59c4bc645d1a83a1bfc2ee968b2d061a34bc781512cb653340f3968106721c6428688130fca205c3ab81f72f1a076400087050e121c1c18b831904124c74bc585d1025e059cb478a351476036c9b7468da83a1bfc2ee968b2d06596cb409785067253340fb978d03b21c1c24d868d092a53bc23084592b6213640978fc2af1f303c1568a3eacb75074b2d86ff0bba5a2cb4196812c2e5ba49e5561786525a9a2eac5d52c2d5e16a0e86ff0bba5a2c3aa9784af1b2d041568a06af17224429b82ad12895e1e25392acaf0b5074b41941d2cb65e14b40871503e25e1c9e5814f06525e26324977aaf0f507437f85dd2dd25a2abc2cc0d055a28f2bc1c4d70262141cbc0d34702cd5de60af97792af15dfe7e385e31f895df60a7864903d25dee09986210a715de6309831a95a31c142df81cd02e205e41f98ad107761094262577389365dcabbbc7192ce3053c0f883212ce15dd610b825eaee71074bb8c495092205741d4576f870a0e04248576d84120e143098536aed70c8451b5419acbe101a567c2c30c2912c652396a7146d055627b87050b7e2b2c56389ed159e0d940aa864903e60364286946b102e204c1dd880110421ccc24184b102e210242628ad0a11f423ca0c94a4aed322e445e8536aecf25b44b8853692c325744b085369fd73fac95b57658c121a2abb1c04501115d8615f8352ae3307c434b9719102d5d7e16f9018a69307c409893491bc55d768da82492055416682c83b1209d507637f92fb28395d6e20e84a6a76703649d9541d8b9e5072b31c56f2cc55a761239070ac97592cb4e5759abc62b3409a8a94aeaf49fc24b564b849208c48504679a69e050233ac6790dce19d2448c891111a14daa2cd459189d0946b2582512995580640b86212c015d56311813508954c8e32480b705764c8c42581c70f4e5912ba9c6210c3e2faab92d725175959ce38b9672ae3f5c7c5945751902e205442688470ce61bb4986574f947a0aa45d3571bae362ecaa63c497298e1242ba6c09f04f95d2e099816aae9304bc5a99747ad4e2d0aba2c13316655d0e0a7963aae83320464396a718b95cfe0f8973d829e5cd2b9dc0db276705549d956018c925802b9cc69902f25cde3628767034d5056a0a942cadbb187cb6e53b3872a19449d94a53894a294c2535731881255e2b97c27d013e0442b75c14f28bd5ade12482311c415a1e0a8945f8e2621ba9bec35318494deeb43838f04bd07f62298498816707b4059400183fa101400052bb8aea0ee2529c41b2af108ee12a823b048e3f9a45bc1f12b361874376945e8a73552433942f7863a0ccc339864913e107f600085dd0b9a4dec17b81fd116d0e36a57855483fb28ec4f68a4303e207f45238339299a5cc40fb8a4904ca281c037972a83fb27b452181f101b6222c44785390e0a) (ReplayFast.packedGroup 6 0x6ac05996f504260cbc0f787091726338c097835f0e1e187cae3954b0ece325c6698cd706665f5427185d08e131bfc15696e92f8506aeb7a80b30356084a17bc1e9043b04bcbd441ab81525ed45438a1515161c540f4812f06be1d9c197861f2a965eac0d58a81098e136c53c85d12f7906ae1af81aa84275f0454440b3adea5c6c199831d05ee07cc0aa80b30b9a087438b80a90a1a2064940821300de097c102870924e21c9c03585b529825eba17bd6f505ee5c6a109c1f301f6084c06c80d715bd45167be914505b6408a059d6f501665c6a109c7170a1a4ea440c81d10425224638b8a17286e2a3a059c15505ee0c741999733043a5bd437f81f324f61c5c059850d102e213496b8aa715e650dc3248b250ce6185c44852d783e61c5c2868817109a1bfc93d87050b7e0ab42f18a9715b617941b2864915d619cc30b862106e25eec36e8ae103ae0a0c272931315c64b5c56e57338dfe055493d821d0e0a07cc38b96a72c160ab45b79733286e3244beb8c9eac175a9c0f9871716ae5ccca1b8c552fae5d0217bc1552dea0874b0586ff24f627a40f6833313e219241b2831d0e2e1c142df94370a1a280c40b884d06e20bdc0eb86170c425eec36e89f70506139498989fb25ae27cab05c1f106660c7437f927b0e2e02a438296a7141650dcae08a69286b131c9e053b984ca097402f870894cf211c360450b8b761b7a10ec0a92dea0554382821d2f6e2ba42e68b050a16299c593450b8dfe49ec55487050e260d7c285886715fe204c40a87e525ce0db41b893e32c160ccc0eb83bb27722c6210ec155019e0872636c1330c46112a10ed6f5286a31b410e831d2e37099412e9603808a580a636c1550e0a299e2d983e50c99087653394352dea1c1c6368333043a5f241324c6d8b9a31b405497d300ee5c6abe9c1f1025e256c650943b829e01dca1d543594ce02a437f8c9d063a0db264ec6ff06da0ccc64e53c18b76193264ec1f100ee5ddc64194351939299e0aa80cf01525bd40aa86ff2fb20db4382831d0666299c0a78a19025e07c4be985b327825cd2becc6ff06da5bd419997b8afaf16ec276864cafab05045c195e70c723e3abe9ca01151228644ad8a908edf1c5c3b757d18c3e19d2be7c11d019e5df2be6c12908615f2e19797be8d672084359866ea7ff1d6c9ff479b80b21e6abe4c045010950d69fb80d728695f1e30f862114fd5f160f99678aeef0ab463f8b652eee316a036c3a300d959960f4812f2cc95e96bd282ad2f872d8462b95c719015f0663f82ad19c15efe38b807727560744b8157bd951627f453195c714295eee38286ff0db55ee6bdb8a8d14322a24bbb8a6681671c5c05981f30a1a205c42680b715e60ab456d40b38e2e27a405989f0af6f2c8c57482ad14015ed65728b1d055a27f2bcbc28706e202740eb9796af67047c23b57a1af421734bc984a52f5d5ec61b981d906315ebe1f08e8aaf435ebcb7a840707f6055414684a52f415ebeb7a83e1080e0fecbd6c4a51d155eae5418cd7055a31e20dcc1bf08ce06e2bd4c2bb26dd4b165bd92c517111cd68cd873523695e9e2dd8b24a82b1364a0a51759f9641dc16d9174af4b2e4c67195c7192d5b5e0c496d68fab1f541db57a38ade589a19fc1f1067d5e861ef8e8aaf3f053c17e579d860a097abcdc609058d5e5e38283532f2d5e668db85e323691c9e03387088227044c39356fdadfa41c273ad1e723920ed473a57978b1e0a02bcac1f5018a0442bc9c55d074959860ec9660af2346347be82df22895dce310861f161d12c6383849909620e142ea5757aede5d5a588cb01090a2c42a60c4a7094a1c1c25894c10932114c2aa9330aecb0a2cb93c35305014ba60f692e899ab335464d8c812e7632fa384c7050e121bfcb93522ba4560ec49095761813602640f25749809a0342793c0650751121632383951e4e1212ba3c58f04f95cf615d9444ae4f4c74116572583da5c9ab91c47908fe181c31b571f823e04f2a60d4c109495c6e5ce8b712dd62e52b7bc3b51bc15bb627184bcad730cbcbc64acb95961d4ab52d279285959ae26b9734ac771d4c9fb55c7825e07a4387861f2c9d4b5e27b92d711b51d9e34c84d302f21d9a9e5c61f0e2e4f2aaa4c4e329e1507693c9462a73f05443239397865e5dea607c64702a2552433b4c0d87ce4b3a605c61d2c9d12c6258849891231c1437f86db07d61b7210ac1ed26a6205c40a87ab25ce08540e596068ffb053c32496a48edf1a5c32395c6864b131c23e415ba72e2d420aac1550ede056c20296f682b75074b9296f711225074b9185cb0b9a05542df870702b65ae40a7966b181a5dcc60796ed0ca258ec19287530f4e1ff410a939f0422302ab35d41d2d72053c0f886ff2cd65c6cbc1831d250a5c7ab8dc1f12cd6517cbc1971b269e5c7a0add41d2dee22442e581550dfe1c1c19a976502b55cde276849eadef0554b9b94dd2ded1fa61ca87e90a195cde0aa941d0dfe1d54b4547e98fd24e8ab90c01f07515bb65cf973b1749168e2d180b6ad73301c5d082a9146d4c3638286ff098e5cda565c1790e65251606b8c0a912300042e485cb112250744a28aca981f28fc5d482a9181d1d9e0d387672619593e0a786490a712b2e2e585c9283a00044488acb2661255e1c283812af2255ab00c3b50ce9056e18b831502b6))) (q (ReplayFast.packedGroup 6 0x5ffe3238676affb195c24d8688aff7561495583c2a14f054485353698e46597a96fd36925bd51de0f794769e8708447a157f98e0a1c7c2d985f4afef1c64a6f46d98e361b62bfac71529be205c40c884d107e19bcbf9c6f50bd95fc6313960eaee3195c24b54c78a321474bb894c7086200741d457ef9c8644cc1da9110afdb0e94bc997e98ac21c2aba9d7532fd15faea1182a50bb25e4abf4cbe90c463012153c205054d5f9e1c1837f07d9502e38a940aa38f16f41f647d7a38e47841da8e72890b1f5c24257218a525c82bf2c5251e4d5f8e28c85230b795f8688983b51c895f7e2c385bc89e313c437057dd89da1b82a1bc715286d5f6e06781c0afb302a414557d584224212be9c7050df617d2be6d3db27c61f5c3cc57c3848e5eaabdec57f1af948a692983b324515ee60ce81a11eb54de69bc8ee4af6f335c67184d317255ed65ff84d31671447e89c911f075e444abbcc5730bd1559e0199566861f04841874e158b1e3852b55c54d2d5548961949224a9fb198cbbc53a38b8e4e8a32dc65b29f95eae2a396568563198c15856bf8aca5afa0eac4f903a943ce87d90f1075e43cab63c0612d8d5306a609046af530104ad057a780c20174bd2c49909495e060f89780af43005400e8088aef7042c1465777802e007c044574180c258d2b9ad007226608dc844573380be422ab8ac1df09815ba626e96bd90161f0a836d06d1e815ade0708110a6cb157c11347918b061e443df4e198e324d942f5423b8476386270ac55f1c29387e7508e1f046e383ab35c1ed026259aa2edc55d07f6176ab59c1f12e69379687d90f1076a38da0b6c07b02d9377e6ef83af1bc948be1da83b1245d42562ba857316453a7622184371d3937566ea82371bc93f661038286847708ecb5b96bc9c43152483f4e1b8a96450a6ffc54124b909067ec8e1b1c2637fc1208e049c37386c12682331c41386e70d8e689fb33f6412b823f04963f9a7ecd0951fb2090c8175095849e08d484a56ab8a8a14fc83e52f78a82151c2a69218a117157c1144e1b846e386a836c43f20d938668458e471c323802845d08b25ee3f5a845c24f046a422ab52ce47049a380270cc24f046e386270ed6a51cf2381c11b8e1cad4b5a9482082431fb55a9611a824f21315a3e88e8e43076644ca890d579094938f68908e471c7a0ebc71d5121a2420ecc1da910aac3f390c803824f2265586e14e9746ac17184cbe65533807e37caa60c719108507f625381fd094950ee194964ea86f411c2b78842a81715bc2f653ff8e0e1574bb897929f7b3ef421e8fa8a773447489983af22214e1e0bc84cd2c1142be7709133200e42bc2a09514a6f7192417f52d780e605b2962d0f7226619ac89b4f1387623c4a938c1312c3d3aae0f4940a99ab119c2534cd3894e107c2524cab84da52423dec7bd0f6d1ee643387b9277532762a795fc99331c5cb594c978e2e407cb024c9387623c2a635d64503960d1230ec61d09aa515a2e8c207050902ce0aa85d101664f1a540c1f115012c4602c81fe95035a3c4ad490d82a23aaca5345d18dfe49ec2e844f38e0a1bfc279850a8ba31bfcb7485d091bf136c9c348918e1e21723d9c32f26f91ea6097814f06520aec0bb80f5244a1bc43d987a890475a949dd47278652571a2e8c0b32dea055437f828d27720c741b881e70ba21c9c41197b502aa16ecbd248238e4e0554059828d27720c7437f837103ce174437f837103ce0554059828504ce0a342cb882311222a9c2f297a69123165c1568a970bca16ec57548238e2e05549dc831d0e0a16fc34b881325da582c15680d72d560a64097820f2e2a4fb2393c15501660a349dc831d0dfe0dc40f385d103ae5bd439397b514c6053c50a812f2f7a05a43a987a7244a0ae415d906914dd1c9e0aa80b3051a4ee418e86ff06e2079c2e885970b765bd49dc831d0b7e3c5444845d182aa5bd4bdb97b92f82327407b85bb2f825ddc5cc972b19cd02ce0aa80cf016506ae06c80d718d502ce37f96e901665bd42e889fd15ca035c55281eb11be238458f81ab0b9a172c05481550b7e1c1c05f80cd0b6a1c9c03797c9071e03ec02e94c10e921d1cbab88010fca2c42393c5d102aa02cc0d585b507c2237c47081ab0b9a172c12f937b0e4e530474545d182aa06ac2e680b301525bd438285bf017e03342da83e107ca19342e88a15172e2e545b08b7b121e24340f7832f0e1e187c06b8077258a03ec93f87490e8e21343fe87e50cea2db49d183af06660e4ca6091928ba31c140aa81ab0b6a0f9432680cd017e17342e580b301525bd42df870703d21744be4838f0042007c02f805d29820974bab831d0666208c66a870f0c3e571c097954b192517460aa81ab0b6a033405f85cd0b961c1c13297a106664dec12f820524e21c9c2e8482383d22a24b0d8c99025e50ea3b3c35f0ecd1c261af8cac8ba35304bab4213829e208c05b820f10a24ffc12f41ab82aa033c05980a92dea1bfc10981ab06da0dc418e83332f6a079c0eb85d10e1121961568c708ba321945c98c97025e053c2e881690dd61d4c07a87a7195654cc91248658e2a0ab45b085d118ad1c2637f815506e2079cbda836d063a1c145438a630e2a19240a7977b2fae29e22e8c14f025e1c1437f964f02d2185c3a986dd0f4e131c91282d910c906aeb7a80b32f6a) (q (ReplayFast.packedGroup 6 0x2c1e2dd87050dfe131c36f44238e3a17d20c3c187084612fa57dd29702852bbe21b8a9f8a9a595233bd7f30ced235e38c93228ed30d940a787688b37186c2cd86c091a7077c1a947f9a6a6113c3fc88148bd7173cad6450b959a2c1c586850b1616622c4fb87230b6a234419a8aef15f62adc2f58a9f11a6235c584933d0bea2c3c570936506be0aa4bea4b098e465fe42d992dd265618b4c394afb960e2c343aac7230ea9142e5848acd0bd62a7cc4589f703d61c64285977325fa02a49e68ae127362bec2f58a9f2dc22c3c1ac8acd160e2c34391836d312e0cd415d8aeeaee7622c4fb8acd0bd62a7c0f5850b25fa585440a8ae125ce4e6c57d817706b2581a285cb07161a1c8c2f58a9f09b2142c5874b078f6e2b3211fc23f048619da285c4c7099a2c1c351850a8f6f1edc55b8665311627dc04584a700f215d475048d18e4a0db23dbc5eb153e1edc57d88d106be2c3c35285bb0c9a0f9414648d18f6e2bec9cd8ae1161217ac0a0822f153e622c4fb81eb2ee62c2c46882ad10ce4bf4bdc8b0f098e0f9cc4ac6a50c995dce3db8afb2736199439285b5094e440405985f48f6f5dcc1998aef063a17ac54f8359312a0aec5879897161616ccbe9864d098e0aec58484e9160e1edca3158978bd62a7c584988b13ee16ec46a84c7099a19343518b0691ab05dc9a89377102602a43d8828b04ce0d02468d88b13ee2354468939b02a62b82bb9d80d161e1994c4589f70bd62a7c31c977306be625457d939b15c20db48848725055a2c2ac4ac5eb153e0d64584861f0d366182c49c2df201d624640d9046b117622c9fa8b0eb11717ac54f835f3116623e39192fab1172c34c4581f90bd62a7c1b5831d161207b49e5588b8bd6622c54f588d8e460dc2c45c4d91611622630f9108b10f392c8a083b5223117ae2f58b0d310b1c8c93d53fb8a32149431e45eb959a07dc9a78b0f0bd627dc062836b310a0ccc577940f15f64fec988588583ee4f7458585eb13ee6214570934f156e0aac5858ab70ae2199458786390c3e4502c42c1f706d64bec37f80c527ba2c2c332934f161e0384b5b939b054a18e430f8afb04b60d6c55b857123e917ae0fb93dd161619949a78b0f0bd64e6c57d9885156e0abc31c861f06b64422c42d71315de503e1ad8c6a8bd72c2493d86fb03ee0dac9ee8b0b0cca4d3c5878ae106ce17141569885066618e430f8aef221219241ad85eb15f6503c980588583ee4f745858ae116122adc2b8987eb09b1c8cc265883855e08449d2c0d70b8a20449d280feb1030cd432c8690b0ff0ab42e2871910865fda25cc4b908555cce3839733063161f6bb7849503ca047ca75587ba18a457416d8facb0f315342a09196b0ef151429f854924b9388629f8e20854f081c15358758cb20c5ac39d3310be961c607b80b0b0df151cab097aaa9af535c3bd586d8046004c09e586ba52e591ab9dc5c72e755c060e39700af735ee4757819f1db561a623e849ea2d727c415d89f2882f045422085f9082d3dce8b58f7b087a3dca8b5c449087e45aa787cf0f24d5619e55f812f167531ae19182bb0c921a6c635884b2d41619639285f498d71e9c3d88c6ab0c75afc076980ab0c313640f69456b0bf01dc0b3585d83b20dca403c65709211ffe37386e50816120c25988070ffd2b2e5658168b0b718c431485368baf175c385585983ea03140df585789d232e2b76c18b2dd961560fb81be9a4f361c6c084451a4d614ec22982d098550e6a1c86c4b0a307e41b5584f88d2129ac26c33525090f46c22853707a2130ac25c6050c0e58faa18c18d0d5e0d4a46fc4db2862237ac24cd972a0e33fac16c3830a9e60b2b76c18700590f361e696eca54b0ca4952584783c612629d0c18d2741611635386ab0a6d610e27c84fb09ee3342c20c4fd09f613dc1e38cb6b07f13f427c84f71971579600995e4b07b01249e858279b1a606c3f1877d304e3502c1dd50f0a4a54aac1cc4431b7d60de02393d0b06b606cc19c19d0fbe60c640684deb05f0134944582d8b1214dac15c4871b35608e68a98231a2233a4292982a9acf577c6b3582baa56345ac08d81d3022607ac14c7210cae1a22c13d5df1ac160963119290b03713f427c981ab04734546818d112a1e345ac0fc4f909ee607ac10c4f909f617e4208562189f213ec2fc843930425884208582189f213dc35c843909b94d7627c84fb087a17e49ae87eab03f1ae426e535da6ba1042c0ec4fd09f215fc1df580fb01e347ac0dc095078160660ce98152c42137ac0bc19d09bd605627c84fb022a104ac09c3c130234a54404580fabbe35a2c06c71f06d955d62bf83c48f231534aba420184021e4241dc6270c5a175235ac6590e1517ae38c84f70f324bb43cb881b10761be49a886b50bd5602e035980ea4c3195c34550cba4c208b2862d80b05e60b747b74e29a18a432c1d98e28a0b33c2c78883af1e393c96c068f2520b1603e2b283a8b01b384c70483af1c155cd6b259734b0173ccc16f9014b013183416249c39386271431089e69387188c30f89c28c17183c305870aadf7110c2248f3a84d3577c124826885675bec15952798e1e1a6c9dd92790d89601e30286030e15601612d808ab0071a6426786c08f6f1edc40d87b50f56141c28281c70dce0c02a2ac71309aa188c34d94550a09600632a86530a6d) (ReplayFast.packedGroup 6 0x410c17991f6aec75d8c1778b06aec75d8c7a082d91e595d8e16b82f1204156ee276847c9fb75124b1a82a48e6f1c2c25d87368d9f1b54367870a9977153caf44bdd8806602a3f3c1f925c11f5679e82eb20fd0d861b0980b0806022a1b0c36100c25124b1a82a501c2022a3ddd041047a3f6a1b0c36101151cde30584308adb5f545fd4361880632ec3f3806101120124023802f292a5d8c76880ef2d7e56ec03783932b4a0ea42919403051a1f5475f8fdd07c60f647f0809501621cf43a0874510564a543dd87c917ba595439b850f0ada153414083c520ee410419e81a109960d825eec435094e5cd23ead55303f20dc41b582850e1a0c7419d8e9902be0d2c3b881e501a661ec0f893ed0a1a619c40987e50faa612c2f083f517b961ee55f8ac130f62a4a670c48708f932ee65d87e71da233840aa806f072661945d78bb1155a07c4c254ce19da205543f3806f072632ecc328ce12d2a0aac38c81f1218a3052670c393189e2b5438b81f1218932ee6708cbb0a323fd2670c5231fe932ee9fa84050b791f9ec408ed11976100c5fe806f07262f6c3f3940317f51f9e2b787e699773b44c40806f07260aac201940319c232ec2ba87e78fce4e8ac40c0611da25afc5de840318fe15d49fa83a90a4a14646408c7f0c6e187c83f8231214961ee0f6984b8e3215bc3ea57f9adc23012bf9cc25281e306aa94c1ed099a4122862c5750fa9379e6f38ba0a147025485196549feb100c1c74fe78ac2195ca944ed1821e6232765c06129351cdeb2a856d0a9a3fd439b8fe69d7f3afc1188eca9d7f3b441248ebe9647431459157d5945a0ab45de45878b0a161c3855773829e0ca4a54572d955e0ab44f5539da73a0dc2b55c35b29553dd62a786070c793ce67e48f3905ba3dd2b4bc5b90b5614daaf4d3070a6e162c15155ad970604d4553557d8d961b3c23f55498cb253ba411c71309b2208aaa1c51b2a8553ee2748146a9d3056484f52f78e0e1bfc3485051a5ee5aac828853b209d5276313862d0a6d19ae838866b20e952263919880a8e70c8462d54438f060a92a0fcbc1055a28c2a04c3710df60d529f2c6570cc60cea9ebc71f2af93c7e78c843d1e3d4f362b086570759428e01e941e9fd3428c11e82491fd1428e83e823121454c8e247859ea13f195c24a4001854a4a7c0009750a13b162c99150639e7a0b5c80e4fdda0c63f7411e904ea0c70924118909c9fc33f841248231213d3f86831823d1fc12c3e2958b0e9d9708f4765539d83b60a929c6c5cf01654cae146809d050d4c8eaec827b013e0a9297ec253048a41c296fc0e1054912ce0bc84b2a5bb411c40b87d329394a36c2d97fca4fb15cc38c92de8d2f07cc34b526782aa17d2926d24d143a01ec4f6524d80f201dc5564e998cc65cb2655d0ed05b63da2591d87b20a5235e2b788d6961f09c49844b0d87ee602a584c2dd05de0bcc7b64b07960e0b6c1769154960f3e8416a8f7a95ff085c1524761829e1d84912485d8b424a3493e44b383da133497e940909651c0692585e324991a7e74c86368bdf033c0df44ff812a57a2279c4432ca9032e27980cb0b762b5a279c4ff1646032c27985ef14020abc56b8ac1269e4e6cb898aa915fe2bd416283590576454c2f191508bdf4fd406544f381961c7c27980cb0d3e1b6c2f5c1dd300d140628093e489ff032c1a1c71d0bd5032e5938b1f0e2613cc47488e70196280407081f9054a0a8c1a185ef0d2a1a6c34c8aff163209dc27f818d03ca1c0455481ed10b91c0603381f901c20dac1a9830b02420cec0b0825b25de4b3a2f7cb27163e2b5c27980e10546099c152939d15fe2c1c1ad81f90e264f7c97d80c52f2a2c8c1b586fb0e02017c12d8b0906764bf418581c503ca0d1c0c187b1163221649eb94728687032c50084f301c20a940fc8b2710261ec41a18aa9161a2b5c9ce92fb2f2a2bfc1b5870106b617bc12d9696961b1a5434d8aff19562b5a1a1c8130f6213cc0658a0101c20a8c1338b2727762bfc9cd8ad681972c9c58f871303e62b5c9cd8aff0d36032c40988150f624b9c4238343155213641ae817729d2069c16f86c486874e6c57f869b09e64f7c9858b23063a0abc1ad8ac12e262bd415d834281972c9c58f84f311d2239c4338aa927be07dc9858b23289e4d4426a9267161a060c0654b0790ce2aa21a1c81710261eac3d883450686072c13382fd041e0a82582c41b2a911fb630682ca89e72c7c2ec8b050e0a16fc2798b07164e2c3c26384d924ce2aa40c1938d29e60eec50080d907e61fb43a7940701526152587c4f30b9e2c8c38c86ff0b7e4b7470c93530b2e206456b9281160e2c9c27985d9160a1bfc93d92fb1552280458797d9280d4b760f6927b15512c1e27985cf164616fc96e8b070b2e38640f993f514012c1e583948915514b765838aa90e0a1bfc47488e7098e1b7c36e854f29f64c1c586984b09922c62583cad70b9e2c8c0f68719160e4d4c40a92e709e616fc70c859711d2239c9cd8aff2f7653ec3a58b0c89e7055496e8b27160e13ca96ed4d9155205549cd96e115fd2c3e133826d0f722bfa46ac267068513ce0aa8b1f11aa13cc55448d582aa173c59193f514020abc560939b2e262bfc57a82bb06b216ec46a434182ee0d02584c4c711d2239c35884d909aa499c5548b0d2886060c06781f528c9))))) (q (q (q (ReplayFast.packedGroup 6 0x27124d2c38506fe48140158019086a10ec0a18fa69347232400c8021011208bc077802b070a1534021926b0ef61f1c1c58435086e11147dd813f0322042cb7c8f1893232324015837f00320e0c837920b24661534021899101de042c78d809501621d143e4838b086a050cc514991b14e23224bac2ef05da3f224b4c021003202224a4d2af097924669e281529213143cab1906f0a8a0f8c8394907806a151cab0926a91ff1c8c1b648c987020dfc745489d88e60fb23dbc54d24d5156e2ad8b108f674cd49088fc9087e490a1f8d84707fd0e760bb835d0d3662ba192c0c9050903d64ea80f5113a00ac00c8381070a07e44a4939b027a0dc41b58723063a0c9448b88af1232243c47f861f03e255e464b8906864b07e41b886ff2702099c298851f0e4618dc386939b073a0c944ee89d92dc623821cec35f06b226ca192d39b064a26cc4d887b311910c960f685310a3e18dc1bf838502ee1ee44f388ed073a04bc1929048873b270c298851f0c6e4e6c1c08385073a26cc4d188c90e1e04d419781e92a962424abc89a4873b14c4015939b05920e741f8897511d90fc60bb81e9025e3dec15d8991133e1a6c38798ae873b05dc1b1853100564e6c16498a9051e0e041c183852af23edc1ce832f03d204bc7dc8d370f6e26ec4e583f11dd51ede09781e9065e05dc34d870f315e552c4de439d86fe2c8c1c08fb70a62147c29683750a4e0e0c1c288ed119e1edc46c84db026a3dcc836839d24f23f047dc86010a9a0802480d2e728e923fe4808919281e23fa4a4c1f9238e5334b898969238e5c4c07096f5054a096c4a44969803200ac09e85310a3e18dc16381f92ca226344b497a31336245c4ec967111d1471e01080e12dea0a94293822b0fce0e041c2957906fe0064ad397ac93c72c8c7db83af2c4d27569fa80f493434b9c3a5489d81ea14c401580270a5a22744ea82c713412756b8980e1004e2274a6d81f5004214b429389d4913b0384010852700325e5444e971301112756a6c938104fe627cabf836a9343627c13f94d92701227607092fb2f2a4c2c37f931f054903d607a889d315524965848b06915307bc03a95fe861b0c34115476b83ee53321b2c14f06ca1daca3a489f91ba4e84464489d8e4a0f8c99e489b87020e140a7815111232654abc89c8910707c49e540f581ea62ac392927b124a229c448887f2e2622241988381070a55e444e815111421c5c015837f0032220c9a4889b027a129423c4891912e224449288a731564d3c4a78883113e228438b93dd03b621fc94f820f298a236a448c897124a229cc5588a111524f7c9ee888303ce076c43f8891253e205c10787ab29792496c55892513420ce44449325135b4ca411d49a191a262aa492c725313103d649280f4931b26344ec871913c1263638a871713ad25d6a0788c692af126cbb7492f83ee4c62492d3df315524762538e8a922724bc266893281eb03d4013801901a262a4203872530f524264c688c91362571c4d949038e4a4cf2411c8ff2af2241a07ac0f52fce208c47c98a9120623c42cb85b512260abc2e1890f03e64eb2411d1c72fce165c07a8823128224749cd85b5124a24dc1ae869b26ae24ca411d1c72fce03d429880210a3e14b42938019104616d4043823b04562424128897512c2255c45e924d063a5a1a484c37f070238f2411d1c72fce165cc54851f0a5a16f49cd89a103d60a141338823055e24224d0c383070a5072411d44d104626844f196e1135926862e189d4904726844dd835d104551364ee98b506be440a4eace1909b213344ea542daef201e443551c7afce16c4c55494f87060e14ac741978b864eb207ac37f07060fb40cb80f52e26008400c89690b6202144a4c5310056147c00c8381058e04f413283390c6e59d20cbc0f52736065cbf385b5122624264d689e32dc2275a0cbc5bb2fcd03d6b8998a906fe0e0c484819727360fb401585310596065c2dd89bb1366267c27e82bb123200ac00c88ed027a053c097832101ea3d5a3b0c2bb0ec1065e2ee85310056147c29697e70b7a0b1c5688019005604f44a4894f117a23e44a684fd0642053c09780f5032d2b4638f8ad120d1065e0f5853100560b1c1bf8381238e25244a788bd06ca13f406c8321029e04bc7b18f5d1ebe065c1d8947ca38f3b6476082db1d5d24262ee851f0a5a0dfc1c186b1238e0dfc1c1838507da165cc598909283b513425e81d7134f1bec1b84909a7361c44b89890903d6269c4e789a9132a0d74a0e942c934f4d4c40a8847285a269c1af94aa9213243c480890903e65aaac59d39b316562d6c5a84d309b2273ac5ac90f09962422c59d7133166243c48088ff0996503c4848917289a075ca6658b389a613644e789a9132a5134a0781d7299a2762482c90509b613644e04905920a1354487576f8cae5dbac58c721267962be09a86232c1962b68f091ed086e4732c55d8a9080d50b61ae942cb15317641c0838301da0ffac53c02100320212911d22324160ebc92558a58e3a1b7c38285f4b1470dfc1c29241241610fc7e158a1830651328fdc3b323f51b8e07686e2b13f49b493d589d85de40627cbcf951f3612ac7cb589bab66215c0928146b1330cd41b65897866a196418b81d925c1622e28c852530e546be1248245235d6206200980ab0f716d499e57d59f3e) (ReplayFast.packedGroup 6 0x225e32c83188c3713e430d4027804e000a30dc1311595186630d861920c922460f8943a90531c0c36e479d8e2a15bc95246e98e0e126229ac9a1102912be205971c804f009c253417b9d063a341d78ea6804f05ec4ec837f02f6009c27683830a6a26342d883ed015220a4453879d13721ba407a898901ae0d9c47481ef115e274c27c8381070a2304abc8077133603ec0a7874725021ccc3f2881907e612bc283479d8a6a10044c6453582f625c401384ed02f622bc4e9837f07065f5c2dd86a507da26c405480cf122e0d649ba43f1825e4e1a0bdc17b004e1e741f8853511221014b4c8817109a0e041c295790e2e0dfc44b814f0652570c09586490ce6185cadd489780ee225a448c02702f60e041c2879d2af20fc429a94a5080a100444b871706fe0e0c4c784ed0b620fb406c80a92e0514d60bd8381070a1e74abc83f1080a21fc45e88c710ee14d445a48778aea0c9cbe2453582f60e041c2879d2af20fc42028021003202144648819250221fc0f985270a6a62a43d7c22d04bd14d643f80270e3a0dfc1c188cf09da16c406c83ed015223b407e43f187020e143ce957902f61c5c01388770e3e20a420385351122232440b884d0f5e185c36e838107060e14381870507e12326b4c869710fd224638f831d06e514d629a851f07020e0c0ec81db09620ffa414d3f5004d1ebe33986750c9225f23cec9990a5a149c3ce851f0a6223640bd802706fe0e140379699102e1d5c25284ed08f204ac197816a82f71e740138381070a22444e49579132a2384194817b280626344eb89bd0f5e243c414875b10a25e12414c8e103d20e041c29579285226523d7c995115e273c27c89bf112214c401582c7290e26a434e82bb10521ebc912417b91c20e041c29579132a0ca40a788af139e22840f7963b114226dc27c89bf0f4e1ccc464964502f60ae4a4389a891db4e342fa48dd894a11da460c02100322302464c90f137e22840bc89b70e6523062528085119122be272894e913f1c7cb2f479d804e4d3c3ce802710ee00ac1bf8019070a04f4457847d0c2e23844a788dd0a62147c296837f0a4e0e0c38b88db102e2134b02889f01520fb42dd9768913f1c5c46d881525ce07b426681792bf60b8c0d2487789da009a3cec02709da1e74464806f065e191c015837f00320e1423b84790c2e04ac09e816b0eb6214433993df1319208e1d78f5c804f009c4f3800311da12941978381070a55e44cf96a713b91b1e16e90b6804f227c01388e911c222f4b50885110361c3cbc688af13aa23740dcc4cb0a09009e013889f118214c428f863706fe0e1447c81b90e1e187c36381f110462754277847d0256264c2659353242e205c3ab884d2c0205aa411c70f00560dfc00c8385027a208c23e96a1098e567a363c8f9121e009c46088f903721c3c44f836713aa21dc2e286c7039222444e795c92d4121de0fb93dd13ad1b1e01388c111f206e430f870f113e14c428f863709de0dfc1c2847d0256224444d85388373245c0fb93dd139627844ec89d513a621dc001837503e2132c9a986c706b626c40c089190372031445346c793aa274c2659353102a211c34c837f07061b1c2cb80cf2db523e6298851f0c6e00640158191027a227c1af937d025e230414788f9266e276430f8f8f003200ac0c8813d025e07a419d82f90e1e187c7b4954b25c624aa47cc35f26fa04bc47c833313b2571c4ca48f99f1e187c4ec489f87060e1418e889f11d24c2c4ec89170e2607c41af84d9025e4d4c40a92e7270e271c4dd489f863a187c19788e1261622bc1af98610d361a6444f48c191f203d4460832f131123e647c80f5131123e607a898301ea230400184a509025a9c4bc48bd8a62147c296852707020e14323864911b255e446340278a62147c2968527004e22f4bb388f92d722582013c9d5004e14c428f86370a5a149c1c183852ece256430f91e323be12ac27791f0804f009c29680f504fa0d7c1ad88f9129a524437d927a95ff038457f47e98b8e1fa2533c2af26bd275627398a091230e041c286470c9222424e5c7110e1e27824dbc0d901ae26da44fc383070a227a4e3c35d240d266625288c892fb15bc4cc497987020e144bc957912f924ae1c08385125655e4490482387020e1432386491045264e1c083852a96593c4e39579132527165338814938713340f687132e7126fe1b380f5130526f62e185c5136f26dcc548982937726c49d089d28833010c2a68418934b3c7c7854419aaee574211cc419209508ce119824504723f8a119d007046642224d1c659062926460c0834e9213474c1d791e68007232400c8021011208bc04280ef00060dfc1c0838308321534021926b0ef61d0c4c883af121248d24c8c0030702106402180ef11920dfc1c1921f1213042cac29058883341541d79070828b13ec27c841880070dfc825800324220bbc8e4400386fe000c0a28fa706fe412c17691c8828b14c4015851f003211cc0a2863c80072324010801900060212482c54d2a41000e4c888c906fe0e0c1c280ef0006412c82f90672642042c763803d012a02c439e8745252a1f244849654800703bc4c888c9005600841bf801907060e14044822f1346480490284ab134a241423c813d032262844ac80c51e165be4001850f13671cf494a9562920b26fc4a798a1120a)) (q (ReplayFast.packedGroup 6 0x5c38f93f506e20db417a888d01a2079c45c894b11ea257406b817709ee00a4b2c85ef0672251c09fc76112d900a647a801f0052081c00b90a91da606840cd90b11e9a13b409f42f585ea007a153c4d328e9084610e8209040a081c85a90e30522423207ad48526a5020e01e9518803f08741048029040a081c00b801f064a020c07a891b12e60844153899111ea14bc1af812f027a3d1a153c01f064a087407a8083123608441048205129621ec15d908c81eb007c19282a701ea251a153c01f064a251c10e82a70b8a020c00f832506ce08241028e99123625cc45c894b12aa1c4434d84fb069e25b43238825109a15c419897fe869f08241028880854f007ca01832512c903d61048205040e0d441a78703244d020e00f832503f2082410385ef29ba0dc437d8351128e020c00f832512e5020e4b6940f1295007e00f85ef01ea251c10482070106264410e828f004a0d92041c08301ea007c2f782a7132e1c4444a821d040e23f40f589470ba20a1c054859710d90a9e2f782a7128d03d607a85330412148493188ff0c6d03d600f83390a4214cc31b821d051e08240148025040e005c07a9763027a264443d8365819e554a07ac01f01060ce429085330c6e03d410e8365055a082410387a513226224104944b135d1e961048029002e04f443a861f16122454473812f1e610d961048029040e005c42d88a518d6187c44c8875132204f207ac7a51146087406b8209040e1e9447189df03de503c4d580f513220d3c4e8891102e213e4269835f06c91e961048029002e4f7c153813d2ec621d430f896c8107007c2f78083133917be104820506660c4a041c8eb0eaa279419496a713b5007e00f808283f707dc9f940838f4a0a9c041821d040e221c49a893f055a07cc2e281fb1246228447781f70bde58544398e188bdf131c265892d030617ba450c69b040e0d7426c817726ae4ddc439c5972fb107ee439821d041207ec103899102a6219c4774881866a268a297c5330a4214bc29497688f4b22043d2807912351e963d288869103020c4b98713043a596410e888d01ae4e4a42dc209040e0d6c1af889913222202041c931003f007c00b808310b5226e00f8205002e3ff48428083046a38e2153c20711d1087610e8205040e3fbc153489392960d6447a487b92e60d6c4a5485b840a08ea153c21d054e216c203485fa9865cf242dc205040e216a3d2c07900f621ea153c0ed0bb20a9a298c12f00ea05aa18ad1f1207e0b748a7421d928608744c582f5840e16ec143421d9136250c18a89771142224c298897b0a66082429086b10d36087447d81f727ba261438888a70d86217c42c87a50f620aec17a946322aa0d14095897f0c7a05c427381bc914f081c2cb93d291370c544bb8321117d087645f81e9062a25dc298897b1136087218ac205062a0ccc48f88a1003e005c4a183250106387218ac209040a0c4e18a83130dfa6172449c893114314c44bd835906b6229c4c54325840e0c920b2c1ef00ea0592449c53112f6082400f80171142262c30f8987311e224c45a8335067225dc45f8083123e0aec03a8e4c916b185c104926291432284453d34f11f5228645f81910052005c097813d1e620824584489b89b2260243fc34f03ae269c1a845318412081c4c888fb0a6204bc45f487584122c1c82245318412081c4c88f49131621d447d835f01ea14c44bf487591f60d7c1048029002e22fc09e812f16123cc2298c9c3130103d60c680f4872b0e549f8452d8672022a05bc717016d149e24394228a3f090c1278fe2881f126cbb8439b8cf61a043854385aa9a042c95a805d00b61e2a1c1c5f10be6601a1c0c5cf2e650dfe2a6853f20150dd638386ff0d11021e024808686af49a4884426389a2136c26b8cda84175ee477140f58412081c35783568057057c33196d928b5009e0b18e428043008473683b3239900861d883af1cf1006638c95c28007000c298802b0a3e14b429380190042258407a88e111da082c013890f027a04bc43f88b48417226c13185dd114e228420389b700ee07bca3b98a90eb2260c94082ad01fd009e4e089d5139e009c4708957139221d4131837506fe0e041c1838503ea0314b5b88f112664cdc2b9807b1e4a375474a8e8f1d0a3a6c1058a9f012a0e6c207936c91e3533401340f581ea04cc47040f5886a009c015801907020e1407a89c90cae23840a1849903b223b4a6688b584c624cc2b9888980f637ea07ac4350902127a010c2630bba244c20398a901ea4cdc00c8021010e098c01387230e32229c93d823b116a23c4ba788889227623c01348e58672603243fd4dd004d098e43f80f591ca009c0108527003203d4116833929ba021413148f98672097243fc0210032022447289ad10fe239449b89212806222445388b5029e51dc0f78757102e24cc453945f0a0e2504263934f129e244c47848c9a6e6141a43fc87f080a2322472c027066a23e2464c8e500f624da43fc8c910fe22d2464c07b119121fe03c887e929b463c8cb83b31cb924ae72f83af1cd1245e1d883b5233d23e6013872301ea23e499b985d112d23e613288ed804e008400c896929ba0212474c5b5050d12be32884ae91b30ffc20348cf8e421a2a464c0771111231e38286dc91830ed486848bd8e464a12457c4ed0605229e18e88ff004d) (q (ReplayFast.packedGroup 6 0x38ae1da8e2e9c5348b48fe8e87075e3a42460ce291c6223047154e31875e0ec4718468b91c61a2a737c0211cde4712785cf1d2dee3c2a3b8c8310ee1478e50b8a71150e174454751df8df60d4a8ebc9230c210c362b1830ca3a7110c8fa51c78456239c8d6c15703c9467e24d9422a31b1c0c37d868aa29f0184c058fdaa1a308bc0454e6fa3ae0ed473750cba31a0bcc7be50498b5a1c741c186cb2091431612482471cf12236471888ca16b512420350b1876640da854c48d074d424e20083a4a11b0c14a97508988da18e2842ce07076a4102836ceff1bb60ed4782506785d64112832d2b92901417e4d7822ca0b30184be45049935e14da7f7c11d00593f8e35c86bf221132ae0bc8699287121ce65588729fb33f64099813513d13f664fb812f14213ef60fa818103753e9617382eb201d3dae44084989e9b23bc25e4f1f85ce0bac83a4f19831e079277ac12102c132ae1798caa9dd746b40ce8ef49dc70bcc8134ed990e20212769d7ab10eb4b1c43a4ec78a8e152c7ea4e9b8076561274ac0bb00593a3e2bf986e835b15fc0d64e8da1ee40ac11890929d0718341634e5f8d7e167a42ec58110b9392e47784c29c43215c9c492f29c330bb41778f689bab3ce417982db22e534de761902d033a3cba65dc03130e131aebb983b31dd9311e0f8807b25b924fe38b81f300f24312492c925127e3cc2480c90110290f3620d83cc831309dc0c493bd05452cde4ee824704923ab2033c06700c60792588c1290c2655ea587c34b03c92c2602389ac95f72bec5848fc108863e92584c43708723eb257dcfbd1f9d2b2e35286dc94375afca9783370e5d284e05081e493cf1964b8749e58ae20cc433a49e181b2170c53349df83ee4cea4eed00f2282093c72549db821a22824ecc1e511ce26b24ebc4611ee9275619c88d093a744fc88b83b5075e3924ba091228b073b9476e83b5075e375cba08ede83bb07742c1494f83ba253a2aec1dd0ab9250e0ee8942870b07741c2438383ba0e0a1cdc1dd073527460ee98088b0f07742c3473783ba1cda367c1dd0d9d273e0ee8afa93970774c3e47ed83ba1fb22ebc1dd0bad27260ee986a938f0774b1249c383ba5d82305c1dd0c1527060ee97ec937f077486546b583ba1ad24dec1dd2c9126ee0ee962e8d27077434949b983ba560a306c1dd0c1926de0ee94929143077445049b383ba528244cc1dd113126c60ee93e090e30774438478b83ba1e2a40ec1dd103926be0ee931c911b077444649ad83ba4a6a4d5c1dd252d1c2e0ee870a83cb07740f249a9863a534412896a4934f04c4a1d49a383ba06bc94d400b83ba253c1d4400580160014058464b83ba081436586d10b524c7429b440d881a192c24149a182f254a24cfc5f92a69267656a899bac2e30724ccc46f2a05265e011827e932b0044a1f499388ce591a4c8d2950fde56424c7c247120d2636023813c9317132c59b49899436284c2658a14930f15bc2b98b3c930b14fc020838a930703240e149819872132c618497f89aa1324623497d82a2570a4bdc1f1065e325a4bcc713275525de2d385af0a6d160e392860a89ff160c4d984fe92e70bcc7b549718d465b02153c179054d25a67608ed905ba3b9a46bc32311ad25860f980fc92bb3804a378e3492b717149d6495990365fda4abcf691eae0b7479549558e2614324a7c0692c65252e38c9382928f063435794f1085e0d4a4a1c899037525060fa80c709de239c0dd4595814a165413e493fa08a0b7c809493781d600b230ec1f30c390616303818520d1139620d947f09ca5e3a49ac1f3268924ce07b803529ae5f0a498d04b1c1e00dc83995a120bd24b634c84cb1042204c9e449238e0e1bfc345486b83de01dc435940a9243013c08f845f028515762ae97e8923f1c5c0f8807b2189000e00195e8922b000c65d491380065272488c0032d2d243e001988a91fb000c58748fb80064a3247cc00330b523c6001985287a3000c1e848ef80066112476c00330e523ae00196ec91d3000c97748e780064ff2471c003300120ee001883a91c3000ca0248bf80065b5a45cc0032801175600185d4916b000cb1c48a780064ce2452c00329d5228e00194649143000c96d489b80064c1a44cc003282d225600193309127000c984488d80064be2443c00325c9055e00181569103000c93f463f800618fa016c003005914de001853690f713bca34487786b6518a43ac6b90b3d21cec498ff882cb053c0b2486d9f1608dc79745d183da1742192c7170649106621b841890b7192443b482583e249f23c8c0430f210a4e20e82928f6f010c3db460f8e46626225cc60f097113ce2a484f28ffb153471047a98ca65fc2109c32904251e9619796f08ec31c3cb6e463783da41222f7c3590f51174638994148a5f07a4bc1436586461ff21a8c1ed2e550d3e0f895c0864b0ca4b8c42f586be4df2149c5252f1508460f4895a827f1c4ca6740d18b863b32014c7172969009619493f6803f007c9a78025003e16ec7ec80258412081c00f8f49004a252c01482110576251c9fa85ef1136246a014c209040e007c7a48892804b087401282930412081c00f8f49129623d44ae817703da13dc01493f5111900a61048207003e3d244a5821d06ce081407796590bde23e44a3813f117100961048207003e3d2410e8367004a) (ReplayFast.packedGroup 6 0xcac28549579eca0bcc8a0487390e6255a11ec249047a0ebc7ef47bb8f7609241189098a7771bfc1ff5259ad4658b422292589e373c6c0cd8fc28f7b1ef49dd559184e25642afdd361261e1b8aaf4c04902ae5132a9bd5b5160a54da69ec0611a79574638186fb0d11572eae59536867f19240a7833e8c2b1c1c38286150ba9572ea1895b4884310847a655c98a825be2928c71b24a12e6628e85bc930f261c5cc85751675507eadd941ea5fb4bf4bae4c85855a2ed2547ca8f05560abc52e4a8f951e0aa464255c79676300c5fd85d117a5570659e8bfd180a1ee45ea55bbab760aac1578a5aab77320c1548a8ca83f507c6004bef97de300c5fd9687157d460644d82a4a2ff46048c483af22fd56b690d84472425567e0e0820b16a22d4c2b88b28ab23088c29b5585880a022aa00c4352801560e880913705e23d82ab0d56105da0b547bb5561a2a20b6c7ce5559a02a3ccc16b9034aa973d9480582db21d10ace2a082490565527eb258bb1155a2eb4a4f8ba8aa6b0cd4bd849db820a276a4d3c1e9134d192e2db864aaa53136cbaa552183e259ba605c70f181550b6157942c8007007c0014915803e245294bc32f2e950a6e14d9296a9d7151cab6418588b2061247ec51b11f94c7601e95ca9127007c44943cd8e2a4c720c4c6ab07990396072818895971c7c56554db8e2e378a4bbc01f12ed186e0f4861a91bf07a446f4c0b8652302aa64c7152991535e1af98aea9a70cacb68459b8e2a166a100c37b040151561ad9454a4f30d7493c48e184122382a68c72f04465db27c7c2ed05de3e3aa67cf5d1ffe0b6c87254cba2323ffc1798f5c8ecf07a43b34b9bad362e6aa62c17728e9406e17782d9203549f6b4e8ea0a41310ec93e9208a67339dc881825523d90e3625284a7289a0e32149c4a50526129a590cb1f15fa4ce459054c3ab0a4f9c41954bd978e2ffc5fe940f17a152d65cb8b6d281e2dd2a05d631281552ae45f9048a943320462b8c7f281e3182a4ecbff06be2ce2922c63311290b0600f827306a60b0431f5233aa5e097a8ebc8810929425e040863f110226cc24c490f8e3a243c2fa85c912260dd2824c0a105011a2e9229233212e2bea2d6c24720ed1696ace85ad0b4a09722d6d59d0e3a53dc48791d7103a244a2d2c71d0b5a1694824868aa60f043c983522da45a1c2aa49c721121d21ce09588728ba30d742e85491a81e2b22a43cf250cc20bb4737525191c64944365870aa90b019c11440c181720304016547d84aa09247074e8d894a129c22b9578846708cc7464fa5a4ca43bc7d28f5aa8e7057447442ff8c921eac42682ff05b219caa37c7170c42596c6f150a18d461c2a70fc7050dbd147e70f851f214208d48385465aab21f62a31ce5b28c641041258e78a8c7093412b8e069cb74624811824f1cb55136252866303f9512e81591b5049e3992a1fc9af044d50a6b1b9428a8733a64b5f9578a8535afca7283a4a83b133c6204e27a1560ed47135417803e06fc0e0804711cd505647584bea8173e648a682db20795016a698b32a807077c0538156a80310bc3d94b9b82ae00b40f28125063526ee4dd8b9aa7fb135c26a8b3e935326a4a6545678cbe159a9f9cfff22320b7487246db803e244c36d53f1809626f25c8c4c917214f8601584a4a7a711a431c46358a32149431a40a3814623ac1e950a9929e42a40f253cb8e421a24c14870313814ef6c058e98a70f0ed47245383a20a38e41da90fea6fb3ff4882824f1c714dde7728edd075e3b7a9bace0120020ec47ff536da01640041d78ffea6bf3ff488482f31eb5208e7b288231ebd4d5ea57802b2c214d1623e84a6a673503c57853378a7e14ec88b533580823caa70dc5471c354cc60f78a14a6530cc41948a2083bb07742f5847ca64b01dc5025321ad32205c42697d09f6317ac7d8531f83ee5942984d309065e51ca984d30915d14c7638b870f19c54ade4d5863e9f6f04cc09a8a969e2311ec3d9850a9bc30c8c54c4b239f6e2c8c1d892b6992737846498f10973703744514b8d973613642658b8c959f1224567525191c61a22711ce2324a1417e02f905e91d302e4474530986462b6a983c10703c94be644081e4a5df16c4b4552e58a9e550c2de52e38b6e16a432e52db8bd651ea966ca21064227aa0b0c01b02c11d9e0978766a56b0ce413249e78e46279a957c33304c94a965e18b2b05ea2ef294bc1db252d4a6e086810503c94a5eba68523137d3c4e2d898648547197438542a185420a8c0318f089bbf5b548194ddd9bba377c1da8f12a51b253c1d3528b80ee28ba8e3c0c1238d085626c8214a4ff013c9454f0d890e5e4a784c9af045537767848f0d0766377293ec44515f548ce57d8449248948b6280865f0a6d3ce632483231931375679c8dd52ebe41d2913c52b04fd18760f9861d0dda566a7d8c60b08f93b5e76b93809f47244c4914df593664c5a6f9c4ed07d919863308fab1bf60ec47d846618cc20ed41d78df48cc337cc1d98fa28cbb198432e8536a43f28645398a890f722a4290bc25b2169484647788eb0985481ebc0905a8d0719f4341870aa097383c83883b52095481684e82a0a3fb162c29b4161804605828e2ca9115120bd450c4f1d970656b42854e918cfe1a1c3854e878e5e1292718c3a7071e123496681e49c5f1294670cce1094d)))) (q (q (ReplayFast.packedGroup 6 0x45369688924a037406c83d82d522f141d68a6907505b2627283ad17305aa41d28a6d1eb229a0b7481e522f8e061c1c91651ff8aba14da4cbd03f1e62067476248efa92a0c841978c1e8fdb5abc91791ff0766486a2c9c593069a265c3f644c591de13128aac4db1671407e07b97fa8cdf1c5c80f87170cdd3db68aa82eb05a63db28aacfa105a245527f9c9b104ea3fcaac2ce6d01ee3bfaabec94f03ca002c073802ca67f5a342cf4a13813e284a7f9c9b1267d270e00a8ff2929b270ca17492baf2617d248bc94d122e24aaab4c3b51f1553f60a78978a93f01dc0f9931520b5271638989c527912516434894501fd44265198a2d05ea28120aed109220e1ae4881406d82ba01b24c7c57f131d526e77283b51bad5256563832315ad17465168a0514661744511406d81d601b2a25c4870ace25daa03c03d2ad1500e2c09568a803078ca014ef585e640b2587cef5161d4f3e09c81af129e00b286ec1eb13f92f2e0f981ed13d12bd657a8bcaa193134c66c498b89b2262a715c62b0c6614da5dcd0dd1c5643224b0c50725062584a0380d7177109d613a8536914f04e445348758a8e21d493552658ae6313a82ad80b20a93fa609082c6913b11d444e4fdd8e32268274ad2651fba3fa48844027a1ee009c7b040c381863a5232ec65d0631415615883a52c6e158418c4e0f9c1e0ecc82a533fa79e14da982c1d926314bce9c4960a97972f2c560832315612f2e1978bcaa413134c54150cba046508a78fcf1f213e3994a2590caa37315bc8995023a55a1e0c24884930ac65b2a78fd0231e3d43861ef8e6aa0474bdc9829022a19749345d884052cc646d2851cac10ade2afa84fd63306560cb456b50238e461ad418fd02306560c7c5635023955a0c845d04f1fb0a23c7a80ad0cb20453fa61748ffc9fc304841644fdda4ca43ba7ded4f125a250c257ac32b065a2bd278fd24d1cc932be1ac835f195d2e4613184d517213b4616d914a973314ac5cc4ebf833e3ae25cdc71309592d6e2e285c316b52bee57d82ef05aa457257dd05305b24052492d7631249278eab090408d971b4436582a281130224085808a931b1a8cbeb497b91de13024b2c519267d209e0cf882691bb5844795420d843a246c1558964831f5a5456a408980de02241b0818f008e08341ef949b1242022cbd095a700ba043cc2894ad063a124c1b8828d0e46527a106c18f008e02241b0808b2eee5254bd095a7020e043cc288899131a050c0d8818106e21bf4391833b1736573cae6885729fa23720c7c08b021e0834c46831d031e526c02e808b0092569c1ef808906c201bc19d944d28b65deca4f468b8d162bec22392088f771964344418f8116043c0c787bb311a129a3ddcfbd0f760cec10647bb831e022c3dd87c3a7ea18e23ddc18f0112022c3dd889f25fa3c7a3ddc08b27ea063c044836128b63754182842f28025cd47888be917ca2f84ba9897a883b107455e4579aaa60d2c142418f81163b440c7447b833a572220ed57d152508f62c788f8831f063c106d8510115063e23d84a508f65e84a4a9777067610d4045808906c201bca57815f2af200acb179307083a08340e0818f050a0d2c4f1420d867600acabc815f01de05544f1830510ae159c19e89df06962b2c84f820d047a3f72106d09f1fba3afc3dd87fd007a3f841c68fe90a6e0e2c10685790f86438424787f29fc30f647f0509f975a2ab4594835117653f867ee8ebf1fc21ff4851447b81120d84ac2806f08f65ddc19d91b9213e0a328dcd45b063a527c18296fd0472598c1248bb088f70cec044836128b6022c23d8dd5060e215c979818d260d3c7eba991b91e3e3f228a3cf8b205e0b6c8a3557d95665b8456152e38a9e161c36585bca13f153c1f1869f2afa16ec97186d102aa1c2a228c5e3241d0226a4a808b30a2114402397a102860224045810f213e115c1b886fd0e465e9a84fc4512f4226340458107021e011c044805d136e0dc437e872306764404b4d95cf226e0bbc8034fbd9da2022a228c08b1da21142765d38910ad114622884a71ec2401c176910088a3022c2288fbd1d9601241ef949b08ba541cad3805d0926100c88e9735051a59ea7dec08b1f7a0cecc284fbdaf4211440458fbd08ca1154acf840307da12940af8663295e5b1c149909eab3f11447de84550116100c25286632d8e0a4c9fa947a9f7b11440458fbd080644cc9dc84512b0a5694956828d08b2567a7dec3e30a9e4fd4b914825af360486092812103c9114641284512eee3b2caf4958288a31144412c33b1f4911467de95832b0a022c083895708061144146959e88a31294331958508a24f84c0596c71fb60a34b318ad7182a2ec4627882518953ef6ac1808b0b2e5614087810707c6100c23e84a509120794439885706963ef41058285169e2d1c54a8b512b3e034257ac31f15e92f2e19583211795438e17682db21c558ce5d8832f155958be3f38a52ab5b5cb455f5259ad464964ad6562d8c1218f2b0ac8f9122613d2850c71f2141427e1d4980b0a465394582c3d3160a0b22213c427213d1646097816a8b1b16342c88e90a24b3d7cb0a9124ac4b1a143c9561585e64002b08c2f1201d4d1e0b581f1268d255e4ab900aac0b1ad478442f785ee2f42b00c11f131957fe4388088aa6b1c8c32c95348b1f164c2c786829fbf) (q (ReplayFast.packedGroup 6 0xccc83a92d11d0615e43d98f110e1a0da40f2814910de29e4b548c71055a560a068c50325190146a4d8edc80430084c4783e707c600840e1966125f61bf400f80d11d16129c252849919a6115c02888a488532aac1ad8a9b2c2e2da2068c021038607e4b3088310a063c9c9fa89653016616496792fb0e1a03bc2cb831d246608ec19d88e10256050421a842920da52742199725180652c45ef80d1158510a6214959f27225a9c8e691d10c3e52c2214d49d23c210a421981a106be52c483b443395262cec4c38b5b1d9910a690d82ef2df204fc7b18c0329625322210c09f2a5d0d36179866085ff0ebc72842a3951e2f0c60182ad14650a7e74c942884d311dc7f58432844358cc737411b8236070210dd6230545027e9b0809e81d35fac07480ed074d0086010988507c600841f392732fb6101c00f821b1c7a5fbc25384a5091604ec8a688e730a9086e1f385ab00420f8c10d8285044207dc824422180420f8cbed85bb080e5964ac494490bb2088497888a70c72129c83a421b880e0f6401083e307ce49bcbed85bb0b72086c059923307fd086ea2485d90432229c253821b1ce9008601083e70509079e43f83550d520b1a07cd7e12271027e14f980b0a325b7a010c0210b7603e419a8339063a29cc11d81e72706027c2b641e7804216ec07c858b0b72007c4718335067229cc11d840707b20f8c391837103ae079c2cb831d293a027c71e97ef0bb658dc342826927123fcc1a683a12c76406c5f78b1a84d358e4ae3895b1785027ead692a522123214156814f12f2300a010c5bb01f2027c134823b00424e0c17f856c80430c742cb8267050616ec07c809f04d208ec0108407003e527417f8e3d2fde0cec25283a11d320afc48842ff926e0c7488495ad254a53b415698668437412c17782d52d6a57f4b0e9159076a45ba010d5c105fe4e0c010906d0ada571c10d85d085ff0f34a4e82ff22c909a6b5f8a731cde3a2cb629632813f03e42dd828304be48cc1998e3d07c60f6420380b307fe07840ed809f137e0dc4aa9852512ca1bec1a98e8b162249dc9a240f981f20ce419a9588843707cc07b984a81f303e410d826d0b760a0c1338597063a59641f183d9080e56241c983fd2fd6121ca24830504d24e0c83687d72b3e4544210958501ee421473884191c99108690f856f23c509a63848b75126e09a449f82ffa9be571c2b794c884d350f448f9108843709b413785b9003e5964203958907fa5faca2485d906165644956860b084a10a41b48f1881f309b42dc85bb0506007c18e822f04be086c199820f122203e42538435003e0f8c1ec8a19084209a49c196112b0909a63848b75126e537c0f98817109a0bfc13486170cea15bc5b78c9e84d31c24673812b28ba53b458d901a81f30a3cbf78f0b1cea596450c839301f203dc3848b753096412c1348ea0ab13101c53994489d133a2416e8e4ea79f06cc9e7543d94060d7c4f44a8989de0702534d43d050928665348a19151150f693d81f709de1bfc93782a520913faebd9847e90e708ec18288729c2f2cdc83f95891c2d32865198a05287a289a548c333137e097a539c783080e59641ec806290e73fac4394a1994322a44b708a7296e72c9c5ce967119412aae555961716e529a6b4d969d2c2e282cb5c8a6896df5e3464c864916dd442688489eaa7fb06740d08f9ca38b4ff4a024cafa38a28025bbd69713f92dd66578b9d06b62dda384cb7506b21c22864d0c919c95a361b28816a6730abcb464f6383da14326fccdf91ec53c8699c8dd30416095479056a7980a2ff426c8b3cad4709541248e1091c30a1402892cf03865a8c2c5809f01be238414056a5906226fab51d2cf25f61bec14281c31062162c04f9726a4670ccc919501da03a410416c907e990b32145e4569d9516298ca078a6ead3727c450089f3281e280ab4bca8b142a1c9c531568d96c60aa459d568794ca2a34b0b89fe8ce71c5c3394eb7855e0aa463e4e0984aa09247044df99bf203dc75b5049837e4c44824567ba21e446421c91128237050c08d81beacdf00dc0208de8acb3101cb27c3d90dc5182ebf585650c16408ab25cfff222a093c71d48a78276229ab24c0eb04595916182953cac770b5c8718ff891274c6c21685251c950a7e9b0980b11265f9414f50a5a01244e41278e449c4b3894852563986be58e28f0cc0506be2cf2852c2ef1d5a08d48524e2585de093c11b8e24a2a345448f053918ffa42143db93912ca92fbeb86963b00ee53b438c8beeac77287c4ad8a2e89ff13fc8254063ad7e08949b2806307fd58e61ad8b2ea29b129422b83a30931339e8a6847c926f0f34389871919cd039e0738936ac6f161c2ed870a918f1bfc46348298dfa20a28b2d165140958ce3f682ef1e4958be17682ef1f5958464829084abd3221c36e55c9a06a452c16e91d09e433f2c0cd8f20a4371ff42a585412435569e16a82ef1cb2093c8bd5151a3ba45448e684192081567e73b91cb076a47b2a58d4b11805474e929844324193a768e991cc9cff3a7473f84391d115016a028be4a45f1bf491744cf972e133c5c5549587b22362305c60b122145b62b894c8862b406c18a51699c2e0b64701516594660d7451150b99e7a0bc483f4ee98a9e16ec1f1869e89ff0b5477490b922ca45b48b4803b09fd2dd65cb835b16e9) (ReplayFast.packedGroup 6 0x3fa47034fef9eca0ed46f54fe9a2d20b541778e589f6318bcbee4ed19da240d27d0c40307493e3e7928ddd2a2a230269fcd3f2cc649927b6c9171e4a0ba43f649e3aac2418c4f14bb9977254548254ead906203421e9c3d31be5326e38186fb25c52db664d8b6d09a63252729d1bb1cce0ecc8ce45adad4616b2728d61f28fa49f270dce1b201a14ec8054e0b9ca2382a160c2c11ca63db48384e539c1e0b7472983b322bd1aaea78930f04fe1aac25e4e93ac563ab2728ce5105ba3a4a7b6c2dd22dd2f6e5de8bed178e5cec5ed4b73a9662dca7afd0791f9a0b6c8bb4f57acce2eca2edc5db2e1a2af2790c1e921b92d6e5ad8f20976f2f4c5db82ad14453c66184869295572aac5944f1197562eb42658bb292c307cc4b0435d969e31341ae8c249c133824951437f86fe3ffc2a091149dff0b547ab4ef19dd2291a57dcafb2b913ba6adb8c4e9dbb5fcc6254ebf9eb6438c7fe4ea9946e291c75489ec92b7256c5664ea9a1be290a752c443086e44c272aca2d09aa28ca708ce111d520b7472a4cb789ee13ec27e8cb69d3f47148aa8bfe9cff0f7c01045ad8b5a3a9a726c3df1c6716d40104e318096050a360c70f0d812d6e5ad97b899cb339473b4e2fa4163a7c1da924a92eb050ca84897499cf44b421e913c99cb03dc7814ce3849209546f44cdf9be23e741278f3099a71c644be478187c60f6425f455b8f02156a441c32f110532bea47891e9513033c5444cab803e460264fc7192841109e0ac84268537078414d4c6b8a52524a47ec01f11f92fbe1048fee97af081c8fe4bcb83ea471a5cec0611c61246638c89188d671c3c359492d89f224b230cc3770c31077639281dc972b1c5c6354b9189a632aa4d1c1d7134523c62a788f0971f534415846db8e361b6a267d5a31722133a5c2ca27140a28b493889ea83ab19240ea4b7797ee13345fe4b73989a31042698b4e94e729cc56c43eb87d6147498d49d993b22e545ce84cb171d2dc648f95e124c52dbe48f927724c52da64af850896b7374c12a93fd1d7e3c12593c2ad18912c7e60b8a49055a314258cc9bf0342067c7584003afc62e640014aab86be2eca554c35917452a6e47381be814f029c5344a7398a63084b0b8c4c94d304ec09c802c9433270cbbe49d9a19213642668cde93932d041568b50937f3df48c3819d1de125d608c8498862f500418b45938b261c2a4afc1f11795049616382c5024a4c4a4adcc331832437c61b495785b23fe22add1f90ab6426a48fc91f11a6255c8338f3092af0b941718f40923f4054484cf8f20660bc47974173807a05ca470d63917ae0d6459f48d385ce0b841748fa08f1b39fc3c64893a52a0f023ebcf6d2f211e9610f83188c07048416145dbae1a2f2a0bfcf9b207e0bcc8f840a782fe029a262d2f310ad021e02f808680c71e0c371806288f737ac7b283b31ebd11067e1924f088249021f5c42d0306224a160d2291d49008601082c101110da648491c8858316ec47083390c720fac20180c903f2008404080ef28f6181c302853304b6550c2ed843512ca153cafe8617045e0da40378597063a4bec14286ff25be25d4ae582c10f4a131401180dd027a07941f181490c06256c48f8f91239a3bfc23d90348c072dd438493a90fad0fae47085bb067251ec30386030042096caa186390bb6153ca2088d32f920facb6384a50d3d234e010825b0b76238419c95430c72176ca20947b0c0e1814301854f2bfa0da495c8ee92cb21294aa988d30931238601088e100fe042c087895f11c20084199810b020e043c04089ad12ad25d600f82850b1652aa4afc3e3282d255e4928285003e048431f8273058523864df895f137e0da44ab802107ce26fc95c83330a5a2384117836901660f8c20383d907fe07840ed87a525a211f434584a70a1608e4246890512ea3e424dfc02110fe0da4023813d28da49ec02d86ff2929261e22b912092bf0f8cbed495792ae44941d794ca91c32384010495b920a40dc1d79040923f47548f683af2395238647086ff25f6485a470c25b28924b7c203487f802a38ca3fed21b0ffa414c29e904e8f4b0dc48ef95528d533e4417991d0891b04bc3d28b8486d3008469e83690b761aa424680210d0a100c4b2838e891b0084044833906d2008435484a5091a121c0448081094e0184087810707c6100c23e972113b1014e324814f00a51aa6010806106d20214023801f0112096c11783930b7601bc2cb831d0b7216ac1f183d90d52185c34284a5090e101c1d09449094e24447a684350c123a642ed8fb10e1a21fca6789051e5658ec7fe487f8fae21fc65788e12f82506c1a88b7091c32dcc672487f90fe07bc470891f12b60d7c4af495b97261e745b6491fb0962dba470c8e1025e05bc9f6856f19c523865558b9690ff2ddc0f8984b2d0d1f5e58d91750fae2c9c5548b1f29ea2c623ebc56f164a2c742f28aa68d53008429683e3004201841b48085008e38ba23bc90522290da61b48d3d00410da623b802101120da42dd8403071e0ce44b2447786d200841f18403071e5c842928021020e043c04486a908fe11dcb0088b930b11aa6010808913920ccc305cfe91ba9176e0678a6888675174af081f710f50da6010852d0b76008420383fd07ce0f8c03092b9010a005402385b92e461a7c010808904b60a94037831d2fb6))) (q (ReplayFast.packedGroup 6 0x26b4af0813d07ea07840708105023e522c1f183d90f0213fc442450381120a6c0fc813908a32294892811087eb101404497ef086a2ebc825890508a10f4e1a5829b03f202241e9801f311e0dc437e8e8b067624b4c3689ad2bc2055cc31831a87a7032484d434b85360d2c1e995d527f10f4e04481f9003e0dc437e8e8b07a6598441889cb1d590f4e0fc8105018a4fc21a5c679053604ac18e8405155a2ebc5d38bb3175a1c4426a897d2e7e2ea45d0950925590c365d78cd317590a6e0fc988d0696012c146834b00960fd45488a53008e20c40fc96610a064b3c02780130022259411d830d290a422c2918141053642841e949658696012c1fa8a9114a6011c41881f92cc2140c967804f080a03bc5d88baf173e2e94594871512ca0e4c9d187e510263d8c5d64965a0a23e3a3fec45702810fd65488a53009607e4023811101a620c4b308503259e004c008831d2b1608ec202804700964b3c027812b17622ab45d78b9f174a1c542e28bad2d32570c4be8813029e2ea43f28ba107ea0e4c0a094af04410a6e529834b15220cec14d8047009620c40fc96610a064b3c025833b008e013c00a8013002205043fe8293226212944c383a9053e148c58247fd81de39443fe429b85f2050421a8047009620c40fc96610a064b3c0278011254211844b292ad290a0eb411d829a9523011c025883103f24b3ca6e80c327ea2594548434b808e013c20280210696537406193f525c90d2ec478405009e00845298047009620c40fc96610a0604440a0833b27ea5f8c793834a94a7011c9a7813b14a6537431c80c294a71014025804f145604ec023934f310a101431c84a71ca234fcba9925294570084146492d827204ec0fc88a50222268c05c91ac812f4a842368096858f195c96894e92c1e2e641634885975e2eac5948fdd17591fa619594a88ccf195c7b54619a1e224147fd45cfa05a24148ca4485a1e23fec87c90fd08862412226d119120a403a1dec6ff1c3d0e5e74f940483ab022c78f40b7880a28b405b8a310e42007c2428a2918d617d42e488fb144e1004512933d143e036c2df97d313d65c3436d8a331caa1c4cb21839313d65c345168a3312aa205c3fd8a271caa1fa4966973118d902dec328405145a27acb4c88130fca205c42687572e1a02242268a270e2e19942428a2929ee22142df85cd0b9e289450f93a306ce036c9f18393016e2e541cb8a2102be52bc9ab898727c2294ca268a330cc228ac3f684cb125a0ef43338619242502de1c987171452125ca2d94990292288405b81d5145511362028a2d0e2e121451489eb20b6205c3ab87fb109a3f9488486212c2e4a5c099867514424ab420483b50899442620296ce9fcb10d4a9640b78e2e141440b884d14424ca4a5283b3016d1fa693d9108890b10142428fe5146512163f486b1090a61923f4c4050e4217d42e68a25267a287c3f4973b14411fa619a87e8890b10145198a310c8e121442887e9063a5a82242c4051462173451285bf100612127f2c40513d64d3cc3287e9063a05442028a050b92172c00f8a2d2cd6289c7158fe48fd310144f5970d301a101451685cf143e17345128a330e261fa2857c3d50dc53fde803911100865fbc02395d701125cd43db877b27721d0c030808501de043c083810b215e26ac77082071fee18fa871c4372ae53a8e01294712449159e24385669c6b0e8424b424f849e3caa2c9d0e91c6a093c7fc456397ae158c2c94c93952a2d3c5a18b5300ee52925dcd24d1a7e3a824ddd24d1a7e391a3fec7fd17710a7eb5f829e923b047474148a3a9ba030a2add11318990d7638b912085373a8c649967f2f5624142ad40c38536030c20183df04be602c48e8403080a39fc12f980b07be438c1a5c9871d150b06b30883103ea26ecb34429b818644b496781f9053648cc41884a715221464a828e8a853744b40fc8333259e0d2c08880df01ba20c4061914d11460a6c0fc8371259e48cc37d93f510620ccc1aa835d058239ba1a5c52906950a6e14d825e8583013c23592332bc20b028a6d12d051944ee9c39116a263119c23583eca25b030c892c04b018e041408689ac85370a6c0e14f1ba24a52dc78d51259f323c040ce91e4a2431c646275113969e2b4c625872718352c46588901b2eb23f0a588c50b186e30e460c872716911bd637a96788d531aa481a40c3924a5e740618b1121c710140fc93f507ce5f8c967834a9623030c2028e7e86975a9412f4307860e0d2c0f2434d9e4a0d343f640c384be2f74061430f81c2260a061c33303f2097c9fc80c310624b3c088829b2cea5024b2240c3866607e4a66825f06e21bf406183e11d1604144928b110c060c3cbd240c384be086408281f9040a59d409080c29fdf31042698c4c856b178c15a435d86ba29ca710c47f08fa121c7104df5891237d27f1c6bd1fc6450a5bad13b0d7644f2214cfef1eb90d761ae8b7506be10a286ec55903fd43262a3938b2f55426e1ef828ca10b15741d54f0b9d3253941d64bb997723c2a5bbcb7716793826704964aa0ef444c90985e3242941b604a9574a0cf0c14aa2957a9ebf3d7c2f19174a037406c26b84d516a9406e62684db169d2aa65548b288d5f1abc80d5063989215bc625501ba84a53c21a5c0a10696489c7f05015a45e12627f9d87725e91146228920c9fd3) (q (ReplayFast.packedGroup 6 0x75420385b707c6128c2a786e3096a050416389e70666022c5dc42c781d20b1c28d44b5828237521dcc5b70aa213fc0ea84a30b5e153c28c83e307720ccc19c84b50a3711fc58844b5932a51b43d743b9811612d20eac1d509fe0f9c1f183b904ba017ca36834a83ab13fc0ea4503ad160d8437144ff87c607e41b584ff0e46153cae883750e16195ca6e80890aa214647d08e8a89ff14742a785510b5e128c0fc84ff0666022469f924b241a41c472891d3120913fe19d88a3020e2c2430544a387ce0f8c25181f50a4206fc41884b791720222251c5af0aa2153c28e83e707c60f6425184ff03ee4f647f08407096e077c0c18dd528da10340308269270a0ffa25bc871096d13fe0f081db00b612dea3681ba894716bc1f183e70a3607dc2518407292e4d82251c5af0aa2128c25a92331d1512d6b4597ee89470ee42d7852107ce0f8c1ec81f7080e21fc95c8943038207840238085250a01849dd440d808e3a5a1fac51d0a3257ca1dcc2651e3d0d2e0e08f1b01a908061be899e82b705e49b340d581aa2a5209cc6170cdd035609c8b51169e00ac5aa871320b6205c3ab884d01aa056c594974316861f9c5a9861f13c905ce32c878882b703545a7802b16aa1c4c09c8b5120b6205c42694dd16a615bc19797d081ab03545a781f1140e04e40158b550e26416c40c928100ee17b433c40d5940e01dc5a7802b16aa1c4c09c8b5120b6206441f9281102e1f4c594815b0ae612d445485e902020ee498180d502e504e65a7802b16aa1c4c2028a0702722d4c1a58201165201d4b49860f16850f4e3898979073307449c9420182722d4c1a5820116961014503802b16aa2d3c1e9839929fa2d0a1ccc6110cae1c8419b86b50562233c302821f12ed0d2e09c8b5304022d2c32b8721169e00ac5aa871303e20f4c18e905b102a211c46795950c2e126c5a4901b0c22165c4e298030d362d3496a8b4485bf01d43f44201969e00ac5aa871303e2143440b8757080a281c251831d11a104e62028a07169e00ac5aa813916960cbc0b6c71303e2143427f881682730f4c3928b4f080a281c09c8b290696423c5a1872f0562183410f897730c904e65a7802b16aa1c4c0f8850d1026201403a83312e2e517c5a181cb0cca00ac5aa8b4f127e0e4cabc945b08121e845a694b326b500ae5a781f107a60fd4594807b00561014503816d16a6324c38b8331127e15d409c96792d3221bc9f683931696190437686450c86205c409881903a2072cabc90a10d261f4c42687b1100a4a0407f8409169a2d1495d8675055212dc16f854904020d220b6c02b0e3a140c317816d2ffa2d2a0b6cb4f07ea2ca4281862f13ce2d0c1cc81f102da1d4c3ab87a7102e141c2638acb2e7a2d121ccc3f506562ca2015c3f5165201ec5a785030d6207c41e988f711e62d446238573208e205c40c87570fa6200441f974307722d0c0158b53066a1964aa493692142126c0ad8b4d16965de4a608151073215142e0840d235500ae5a781f107ea2ca482388170eae5d0c5a1884d188e0e4c3328331027245b451d8b4b0b2e185c01586e082730fd45948331169e1c5c0f8876f0d6e15c403a813887eb1a341fa8b528d1b140c5a794dd0c5e169450389e716a22d0c38c941a87eb0f4c5a78f1316a20d2c332871f2cbe0fd450345edae26506c5a1455b829e0c84a9045038ab62ca42818a07169e07c403b85ed16a25fdc40b88190eae4a0433c971316860c849fb46799682272496943f596a6324c1fa9713168117b62ad8b29169e578c0a085a516a6129c1a5832f1f0d169619c85a48ab7140c5a483d31e2612d65038075045e2d3c0f88b5102b61c64bfb92dd278a27842b9881310320e4c5a08b472982201494086e30dde22a41dd83c7039a2d3426484b48a072d3c5a4840516a21c6482d8817109a1c7c2ad8b53094e15bc2818eed16962d0c346945b16520e4c623455b969e10145a8871929ba2ca4af1807b06564fb2281cb4f080a2d4438c81f1273d13fe3ab84a382a251da228c0891e3d0fd606b85c5055a21aa0b6c15102d90e5606c8869072a1d1a1e9ca95169e05542288a0707ea01dc5a885cd07a62d1c5cd8b5488a31144594840516a21c640aa85bf20b615cc421445188a253745a944518dfe0d2cb2f43f58e3205542df97f7102620643f29281107e17b41fa8b410bb22d1c25683b32c250fd60f880d727610f4e5a781f102aa23d420285cd0b92172c5038b4701b20f4c5a989132dde2ca403a80ff25022064986850687a71014503871700ee12b21a5c333152a585c5a1413996a2101450340df8e2e1c4c62940dd80de0c74199855b080a24dc06e8ad7152a5e3456c40dd83e24d1c9a9812f102e2d4c1b28b428173007c14d81f901120dc439181390172037406f80e1114a2fbc08f834a817307e408880b9035e4be209cc1f90112007c14d845103f20dc4391808901a204e42518e50869750e419d430d861a1c64b85430d97f61c545fe429f88ae5422068d88f0112034414d84a5094e0cec4c3815f041a4b3cb5f8e990412140caf0420d820a268c94d40d181a20d2c1e9891b0a0503461a5820d08be0f4c14d812b03f20c7420289ad2bc204f40f081e301c2038c0688493155a0c345d440d183f20a7c06894e90675083604483d306960a6c09581f9080a5fbc106850330da) (ReplayFast.packedGroup 6 0x264e1f08ebc930f0f7c7ea857f12870f547dc47759eaa16547dc472b92ea3f4c7a085411ed21dd43958ebd1f5a577c3b9929507be250c7ea47758e560f847d6472b880a1cacbe48ebc8e573f244ba8f411fa63da4aef89050eea1cacc40843512ea3f4c7a085410bba3d2c2ac952d0aed25d67e989751e8125feab58fac92eb09247b44965845e02224a6c3d70dc5250e1ea8fb9078b15fc04a84b521920f141ee84d31f9d24b61d088068a0321fc4c941bb83c2076c0dd448b83820352035c54f00d615941d5848b0752081434085870a6e181430485010bb2286a48dc46d257923de5c697b682bb05745d9406d80da012c011813d017a01b6a1793df003e50bc53481af0366019c47b8385094a01b4203491589b24822075d4b31fdd026600f81db03c602640758a69129923de50c88bd14321a1e343927a91eb080caa7415d82ba3f8c5ba486590ca332242ec54510b923ce6428a2091d711ac25348dd90fe3372452c46b028112de1ee84b729e521c6438846b07221464ac088a5093d233e4bf941d189922960238ff512e921c643f94ac8e775f2402f85c08ca71c8434486550ca653dc2d78bd684ff162c509827e8d8f228c132443191d610c2360c03b2a7119b609797448cd3131c360416182c2284a118c55308d260ba047cff1011e420c11886691c5a435c1d990cf114a159403590db114655fc36346698462023c4429082846308c47a882e7217908c685e8231218e013c16782e9216e436c11ac475282108c611890cf075e435a118c08f17ba420a047c231021608c486b8871218e42b43c88ed5021e041c3bd87430112010c2a0823701de007c86096f90162066c04792b71ea108c60778e2d046242f433690db046a431c1da90d6846b08d43bd873b2ace19a47a84235846a233a118ce2d114a08c2467c3e11daa5eac1ef90d8914b229486b4231a1ae436c716820f076a08c486348a5876a431c86a8469257921c643890db2a0e4352118d083215a08c430b866d11460f8486b840507be42b486c82892c9921c617790c08f2f115c98d46f9809e11aca08466d85d242f2334d5bd21a915f62a797df2ea21a0c97242b3a4660a3c159457b8eee1e7c15b4091812243b214cc047250d02468bd809121224084118829922ba0f7c1f083d522fa3bbc8b385e31d1d0a660489091204208c43c88905076a0ebc21a8e5922e6458c1b0825d10e245f4a96951081234084876917b0492024407782990bc645f42bd8eef01ee396402f83df22ba0f8c4829179088a51b47bd457ba1da45ec14c85e307ce45f214cd17b204243b4124829922ba1edc1d791630aca1dec3e3809101de15ecaaf88a48af745ec14c88cf22b90a6614c83df22f90a66876857b07aa459c2bf902122f60924c3782988af74084876917b049215048ae87b70eee123c41983af22ce2c348b14091a1da45ec46e8e59012223cc8ae4091a2f643b447a917d11ba396410790211aea35cc044825b2292024414cc3e11ddd02462f182490a8200ecaef95150c1a61bc3bd87770cda19a42bd857d0e861e7c37c80b1056a1e5c048829891eb23d41ef915c91eb237472c917b21da23ce810805f04921edc3bd83af0e861f1c8b18565161a2294aa688f291bb45ec81092c10ef61d0c1da88dd22ba459c47a917d07d23a6c77748f5a04245ec87692c10eee123cbde48f39dde23cc81048dd876a2372479ce9b22cd23761ea915c919f0ed472c48c1aed627b2452cf7b130a3dcc1d791732a56458a438c8a5204221c48bd48a5a2f643b4810808904b6101407782490a82042c73f8eef02aa00ecb2b92df0ef61d0c74d953922ce165485d488584b60222438d0ed04920f7c8ae8541075e458c03098372f923dec77783d922ce12d40ce83e322f121ae4ca884380b600444d181b310e120c60ce84b48c1b5eacc3787750a2255422b1d35f1c3223721fac089031e002c11d88310e4a055430683f51d06158c00e884f03b64f72418c18f04761e0c00584051062063c19d86851ca1063e0058725080a055419a808925b6063c11d83052d7e20c61ef8e09249a21aa0c7c00b011208ec111840102aa520c19a897705263942076c1f31e29002ebf180ed07ce0224418840307be002c0c792cf0fd307e4421418f82aa4e040fc9484801720c4077859702aa4b7c0fc8843031e002c6ee88c104763c945d78ba5175a54542e185411d9903b63f484a32d160f64bf18b99080e140c371944901da4bc43c1891513ce493469f8e9290d73a4c1d78e0a9087162ca46972e8fd32ecc5d687e9261623fc55680d52d722ec23f4cbaf143a2eb40f98597063a1fa43918bb11a7e1bd478a47e9975a49ec06a8aad249a0d4210dc1550e3e4fd43f4821b15a21a9430683051e120074abd47e9a7ea1c7c0aa939d25dd086e2d88a1d02aa03bcb4592050e3e246c2d485b707b256a4afd821b00c51f4e04a965327ce4f523d7d37326011e86bdd84228f1b596cb4c47898b8a530235ac59f1ecd1a36b1786a88cf3189c47645c78b8e4eca321cdf503c9182eb5e838a8bdb4f9c04145e9acf63a9467345c184ba022228dc01f28e649ca25ac03b2a3a595a251c22f077302244d442c7920a110c3c68437076248820eac51d0a9e15442d784ff03aa0ee41f18407058e03b42ec8feb054a55ec83a42c787720f6427f85af0aa2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x666202829107c20f746248f9b0382066406a8f9909ae11a461a42919eb60084bc48f9e83330acc0108f9f1f361b844b1402187c60f7c01085b5004216c47ad81551f223e6c20083e707b23e7475981c11f2a14fc1d78b73203659547c984a927121f04c059295213a549c7a7402185223e447cd8f5b0b2e0f9c1ec84071d6607047ca83ef012a008406a81990a060f0426684d114863124079942d120a3cc2281cf95012a3d6c3f187450efa32ec6f88503045e1edc79840219f2a3e441f78f9b1eb600847be8f31012a1534122864b896a1edc482877309a2224a148cf911f363d6c07780011e9e0f9c1ec8eb303823e5401e95390e7a1d1441592950f921efca9384f3052212a47cb82b31e8e181c3258b7300426142166c2e1059a0b8c7964b118b661e82584cf3f1e56178c79e4b058936201a335c66b20552b3e1d991229537142c09a8a92952b541428e950e952319243394a659c660a32529c4a92bb917b62a285ed0fb12886243849c9397272c06a4a1b8c0e543a50cc4872aad21b64368f44942724148204a07a71a61924e5c9cb1f3e3aec0d08fcc93cb1a149e949e1816e28ba4e5c9cb033e066c79149cb9e0e06748f749c987de602a4dfc5e301ee530a11fc23f137e0aac52b8325149526fe5328325150d08fe75b82a9055e08fa4d1c441088e10ec921499f8072530a49bc93726a5264e75c8fcb27fa03524bfc40527ea002a4bac1cb102a4b9c755423f977e3164b4c8817109a1c5c86f8649047e529247ac455094d221e0448dea8dbf14dc44385870dbd0df61be88f4835b151c0d6409981c6026248cc5451065056e268815a8cbf197c71a491383da3c82000c405000108161028bca91d307cc48c443388665042246c13309190c5eb418316917f48cc13247e980964f3a383c1f511d11c1600f8a9a8db308bc99c4531865614c2365c2072b2113fe2a786ca850b13ac06781fa84ff0cdcaa4426f92261b620dfc4ef037d0586202828d00020a12091c04f08be4d02000c9a3133e00044d184fe81d7050448f40a18b464892000c1230b76000407580a101c2264c1ef8155054a100cc0582208247264c075800102461b1c005412380020a0c96780a0800303ac05080e1011205841ef80012e22048c050808902c2038407583df00025c444c98b9916dd000601088850001058607580a101c216ec0aa816082fb03840b0c2a5110a227a091c0a1132609b465740eb84de03ac44280a1021e03840be899316123e92075c26f021e022403f83df02460284070899325be25d47ed87070e0a16dc1f1897f01d6576413f971300462b3c0b04551b01638f2137cc0d014108b624380e88247048c1ef802113263a52091c0a101c20f9c2018123229e4b3a091c123063a6142091d5d30aa2028471e90f30112043c12d96ff25bd03ae08780e1040e09dc45f863f212e4c1c09189ab30d102860be858b04de268c9db859507c64e2405087e92d3e037606a80eb29ba0372050c58b134609f400d826f2fc61654ae9855107c64edc9c480a100462e640be899330da1fa498385c1045a057ca29849e934739fcc2846d58b721972137c5bb04dd1b3e58c89bf1df2066c7c4426f932609bc56593b684df16ecb9b84ed0b1609f40be89932bca09bc36781550ac509be36a858b040e1c1c32f856082fb268c0fa858b02fa031c1f1949682fb03840fa820705065e5413780890c7e26ac0be49a383ea162ca4683e32091264e4c9854f133f4fd4ae949939c9a61424bfc0e1195525d601085c08ac316dc443922c892b125424985610751250e19990548e5761b45f746c1930e0f0a1f4d78d01a90f16010836a85673f244a182b31d7a042c1e290591f650f167e983c52e090ace7a083c51f5a1b047ea854505663f3c1f490d1035a3ee41598f411fa60f147d68905075e1a2c7d9848707ee56921f4c6c11faa3d041e28fad00863f4c2a280ef011208bc7b4926b120a5be42f183e885670acc1eb8fb885671b047ea8f41078a3eb40218fd30a8a0acc4c383c307de101c077872b29851b061e28fad05663da47a089750d8200847e983b5075e37f47d98fc906c20974293890507c61a2a360c6c112fe09741e28fad1fa63d04021854d12ea49ac3bd87c7075e3ecc7e485271f820f8c8718fce8d831b044bfc089128737f41e2897e8d833da40aa83c51f5a3d042a68043045e49ac3bd8743128603bc451825b25be042c3608ebc8eeb0fdc1c746c19e821b0474d877492870f147d68f4100861534117926b0ee64a5415983e71d7a24141f183d91f9e3ee404a84b509a20f041f78406878b264c1e289428e57178c7b443c59e820f7c7ea872b2f561dcc94a8fd30a820f12395c72b12ca37f20d6c0952f5606b42bf84b509a643224c3c5410fc64a543be882f2bb615cc419472b9ed2264c7e9872b07be3f52395c5e30a7603dc01894c3128515ee2a2946487d31ddc26d932285671cac6fe8f6907d23af407b82b31faa17747a082470af65f0a1f4cf410e5637f47b4824705663b1c01a926b0eee123c7ea85dd10660f6c7dc42b39ed20acc3958dfd04aa3f4a159c2b31d7a1cac6fe83e912ff3eb41da8fd2856716d47a0872b1bfa3f4c01884050bba3da407b83b3143a3ecc15982648e571cac030897e8e571cac4bfcfb312fe0f7c7ea8089045e3d042ee898730de) (ReplayFast.packedGroup 6 0x34621e0c4f7078234642338c32878313f427c84fb09ee2a7c3e087c50f964a543f7880d07820efcc1084dd000e144468a86b1073e2d746884b9d92b60f7c1f3823707c636442a49839127e345a54fd5731a09256e57083df07b209141f382371a263634696895b07c636b24adc4f909ee13cc22187c10f8a1fbc406982109be36a40c8895b1b360ec467a8299153d256e4ad844309e61f043f798211b521ac46d58b5daa1e121c292909317312b861ef83d907ce08dc27c84f718aa2b846c6844916b92b8611b83e707b20f7c62a8bbb0a7a2b846068bbb0a7a31545708b9c98bf13e427b981698ab13e427b8d0f08920f8c9588d190f8a203426f819f1a192eee68d8c5509f213dc5dd8d8d16bb0f8c9588dad16ba1f1262ac449181b111c1f18d9297772e742a4893e973b13e427b83e3303660cc6c94b5d833a60c2570c449127d294627c84f719ea60d467d495b89f213dc27984432dd109161ef8244927f606c95f9654849b0924482424592b638cc1268237048a35dc1ec8d8d303629443f1424592b638cc49f824d048a08da54fc549007a0e2c3e09295303636aa122c549007a0f641c587c1252a606c6bd803d0a920f641c587c10f924a543be981b048a35124adc3e7127e343c7198d0b1a36093412989051a0924fe1f183e7046e093449f8d0f086a364c22384391a52256c6c74a518efa3504122c54b048a595a4adc11f07b2363404a981b0fc61d1465d8943ac8e33ca49fc44307c61f0e6a582ef1b0d093611b8d3b1c9a0ba46af424b849633b412b8d4c849709341258cfc8d83110c2248d30846f08dc6e887c31a020f7c36047c3846e37441ef8d990f86354449f8db307c60f9c6e58d1f30364a543e08a9f21c613446de983b1b8924fe11b83d91ba11f0e6d382371ba20f7c3e18d9890d30ad4c0e485b87860ad69478918846f354411b82b50d8336641da8dce8af7091c93542b5856a0f8468f42b5846e0f546d989331ad108de27e8d0110b6347c01d823701de5fec6d982b507aa366215acd01046e373c6b485e3011208bc077885b1a3e00ec2a3926b0eee1e7c15a828f020e043c04087c30af6369c6ae8dc508062e7211bcd01046e373a2abc22f035908de42d8d1f0aae36641ee83d51b9636cc0d6822f046e021c6ad455790b6347c01d84fd0aae372c1eb86c11b65155e42d8d1f0aae1dec3e3930309a20ebcc1b8da68aaf216cc0740598aae13f427d823700b249ac3e8839e90b7216c1f08d9890b7216c1ed8db290b713f427c857f077e1f8c3be89650f6d1f0e1d78dce8edf01dc5a793a702cd023e0498095011d16960c081bc8b474dec38785a2861f29441878ae10b4a1b9c5dd808900ea1c8c93d8b5d028204bc6fd82491bd116962d286e71fbe2eea373c755061d169663880b914a22b84187807707a631dc36397f718e616940458e4301720c3c6388a5115c201dc1e98c770d8e5fdc63985a50116416c37381ef2b021dbc62a814f27ee1d4c3ac87a725020c044348c690b9a1a4c15d8c5e8edf0cd471b46c780ee07bc40b88190eae4a04a23448d863a4c2a187cc7515c202e4528807703de12346348c71094e0c3c38b850d294a2eec40b8c5510024334637894328b512362008c7318ea31c405c8a5103e62b84253807730960e4c246879d18de516c62a448d817229442b781f3065e1dba187cc7518e202e4528893f0726216c62a857500f207cc38b8ae1094e0cc4953945b18dd02e69fa848d017210141878c73311e31d438a850b065e18e463b861f056615bc8e0907f06660b6c0508c54891b02e4187850b311e31d4197812b02824d3c31c86c700de5b9463840b9861e2eec251848d01720502246c30f1776224cc4784a306760c1463a840518e615c43e19626861f07e4070848d311e0c3a246c9cf008e012c088430f92b60c3c4ad80c901125c4c2858c0d190a4c2c2464c8592b6101473f828c92b730349fa8639190a129c4ad888525be0554a7f913692b70224b89965f0dfe4b7c107895a990b03840fc8111018e5d62606cc0d27ea18e4a7f82b298db129c7b04c0d880a4fd431c82b3188e31b418e8c0c98db3b5c00084a72efe3d82623d5e7199930362538f611f0e3934bbf4bd783e21bd25e5c07b065616425dcc35929892e7e2a3938b24d52c1e869825c92e7377c58382dd12e5268e2a389a2868b05dc1a249a38a8640ca220c9a308820acc21c8fba973706b47974b95825e06625c6cf3d0082413a267d47f08365c52131c4cf297e098c66384d9198903160629851011203443b844d1888a13425bacad70ade2b525b7c2cf05ce3ddc7b783af1ee12d5623493b496a7022471e4b5186b206625a7c1ef276104960928f48969b0f1c37142d985ae0b641594b4b83d2509a37ad4370ade1bd25a4c3592cc92d1e15c9896968b01dc1a84b43866660325a0c56f0f192ca69aa86c28417082c2454b19828237aa4b1d7291bf5224e11780890475140e44a861083333e740108f9f1126066466f8f3100423e7c4b18f950afe140cc378eb292c70a441ea8f9083333cc41488f91033200847cf83e107aa0f747598f951f3606b41178237010e3d1a449c5e31eb5140e14883e11f210a467988f5b05223e72268c443056506660cc80c902c206667ce8f311eb606647c8829180423e7c12489050f6e10d4a88952d1f31)) (q (ReplayFast.packedGroup 6 0x121c660405980b20f74687405980b210fc68a8d171a3600dc1da83af19d2344469e848709720e6c24e405987ba343c02083d71a260f8c0d88d1c806f016401b8105021a0f7468c410d80b204140868d03048a347401b8237088e60441ea8d12821b041402c810d1a2a091468e8037046e0f74b108d18821b01640828d0500b2041401b845f009e091468e823709f213dc1ea83dd1a263464c0e86b90fbe203416e84e11a120644afb410587c200de11b8449006e048c11b84430f8500de091810d020a00dc233824507b608346e481b11b59083611b854907161f14406824509f213dc22d84dd0d7a3622086c12300b2091411b8d0f1b2e08346c94105824601641228237021a343c6cb8d93020a0836c0883db1b1904160868cf30246364c02c8d0f020a08dc22384391b2234a414c8d8e821b04140918237021a0834221843d0d8260e467d8db7053351b44218298841b04340918245041a37246a5804303621672106c10d048a08dc106804108b633fc12282370082116c0828dcd008a08dc020845b048a0ebc9e88da4841b0414086820d048a08dc6a78d2119da607ca36955f1012018469c87cb036a350a106c245046e010c22d8d3519fe050e435954c821b08dc09180591a32110c23380431a0904160918417020a0fac086814300b2091468e8d1b046e58841d79822828713f427b8403019230aa086c0591a32042c67d4105882e048c02c8245046e13ec037829f1a1e365c6c98d29021a041435c804b1356050c4d6820d2f2a13c428d8c3e853f016411b84250912182c221843d0d8234646db804b053d182e01b823708ce06c422d859d87b636b222dc54908b5122601b82373072119c0d883db1b5510961228d351b86091402c8d1d046e3724221804b020a043403784f909f612246dd928708ae06bcbca8643186210946174489846e09146e48443006e15244464417846e0bac244806f080a048c12284171b2e35dc4518d611b2a13dc2f1825517f5105e019823702561b042a4824509f20e2c3e087ef0762105c2ce83b51b99167611b854907161f1440681b1303e36dc6d68da112b636fa244c12b0246091411b83eb0d820104233810b19fe06c41ed8cf488cf08dc2a48059048a347468c845b8c16607a1f5c0591a1e042c67941b1ab7e6072091c059048a0f941eb8d1d1a2615fcc0e9295105e01641228d1d046e1fcc6864059846e0fac2a181b100b200f49ae838b127e1f14406981f024636a41eb8db6824706c402c823707d6150c49f84f909f613dc091846707ae34b422d8dab198a3304275848705322e7a233c03d0a860e2c3e2880d303e1f0a091c23707d606c402c803d0a860e2c17987c5101a607c09183d71a95048e2a182f3127e351202cc2370246119c1ea80590256167202cc12308ce0f741ea8dad091234b422f80591b5516766a282f31a591226233812303620fac11b84891b5260843f8880b303e0f746d6448987aa119a20dc4fd09ee32dc20d8cb088cf08dc224cd4105de3602091c1b1046e0fac2a186f709fa07240e986eb0afe0f0c3f192950e8a1df441781231a823a6cbd58a670b39048e1ee84fd07861f7c406981f0e6260846db8d4b09fa0f0c3f1874500760bcca928d310322048a0d8c3eb046e13f43e881b1089260e46c983d508ce36b2224c1b107d608dc22483dd09120f5c6c6448989fa119e2a1982488931bdc27e81c903a61bac01e83d71b560f0cbfd885b0fc6299c3be87b71a9106c611b83eb0a862b845ae8467036213f41eb92911b1906c65ae8467046e0fac2a184fd007a4d74224848907ae06c43cb448989fa0f5c47341b589fa13ec3cd41b196ba119c5ce8435093e121c2448bbb0532011c0da81b12ab63b625ddc3eb07ae08dc2a184fd25222e7e67a83b11b352e7627e84f909ee615c65f446795c21f4421a823707d6364c360803d26ba36dc08f8467007a13f41d88da11aca256c80f8dac96bb188c11b4ae1846e188c1f582370a861f4427e83dd07aa4a446d647d1886a08dc1f5854309fa1ae42218439088e1f4402c8d8f07aa239e9488da88fa3110c35c854309fa36441ea92911b5501661f582370d72131c2a180a909fa01643e888e707aa1e5a473c4fd07aa541428e950f2522366a3e8c2451b16256c1f640598d72150c02c8d291a821ae401d8d612a2633ccbe187d109fa13ec02b8247073e14445cf405987aa13f402c8797a52234b202cc4fd009e541428e85210f2e122402c92911a89016627e803b252236bc02c8d5711ce0ecc67a48e78532017caaf88e7260d250e04a84fd09f2604c62f43eb848a0fac6cb83d51b6237346a78ae112861dca570c2451acd250e94a981a87d709146e182370a9209141f58da5128636ec243895b1b6257c449f495b890e0fdc65b4943848a08dc2a4843d127e60846d8873107ae1f142798dc8911b55dcc1043eb848a0f061d78dcc848b0f7c1e08237048a256c5ce83e71a1e2b8469483e31b26606c3ef873107d6363c21c982087d7115c08f83eb1b1636541d989428a6736541d98cf287d7115ca87848716ba1494295851d0a660e941fd888d09390f065ce895b07b208dc2a483c1127e10d421e844307c61b046db811f17763684a8784870a4a14cc1d583eb10a92eee1d88467ac8e33ea1e0cb9d12b62b8412283e7046e340c1e0844307c6) (q (ReplayFast.packedGroup 6 0x820c4c407002a0e1c1e383ed0b7638cc01b81a7086a128c0c441a7aade3dd430284bc831301f400a8009120a0a64690402180fa00541c380091b06008469389431b0d056603e800903360684698414780fa002469a819d1b91045e0c8801509f213ec27b811707ae13ac2778cd1198a051421f8059828e002400a803d024636bc6d480593055051e0048015007a048c6d5414580fa002400a803d024634b208bc1c100fb045c0ac807d002a0e1c01b8607028e4c6c0c4801f0282181c275818307da153c478927324de0e840a24189831200dc0ac807d002a0e1c27e84f7197e069c4eb83ec834f13dc0a384fd1962045c37881cf03921bac27594d716f5062601b81590c0e051c98d811700fa00541c384fd09ee1a8c27483ed0a9e1b442dd85a9003e48b42ea8c2a82b301f408b8147002a0e1c01b81592b1e12f41f686052add056608b807d2742051c0048015007a13f427b83e309d213ac0ac8b8112162dec5cb84011726048c00a8389006e045c03e93a12b9e0ddc6d48db11ada043430085990fea1db42b48dae82b3045c27484c7025600dc30b86f1039e072437584f702b2069c3af87650f62218c3628cad068e099c62683e30511056608b84eb09d213dc3844147822e01f400a8387006e11cc230846d097a12fc38186fb03ae077ca3f8cb70802227464d8e3306e5045e03e803709fa13e427b8cb9022e100c200889d19ae00dc27c84f715064c9c27d8cd108da4ab464a84fd1972273458b879d19b218a449689111881045e27c84f709f6334401b932700fa00240a392ad1b5636d493a8116828f00dc48d930b0281045e6b7981b2526043203ec07d07ae04ac01b84fd09f213dc1c581591972045c646820d1602062432b953f02820ea4b1a818327f6051c38d811f0e6d083627b815909fa045c64684f919720f3c1c58037041a246c58083211af201646bf420d89fa13dc00a8b0109fa13dc4da812b0312195c6cf97570762011c67c418989ee13f465e80370c2e0724375943a822f0e2c08b80370e5e062448d945a83130e2c0ac8117277905661c5803709f213dc1fb8159078e4c9cabc8c9482b300dc0ac83c7264d05661fb83d7071604ac0c483c707ee0e2c03e80370dee13e40e481d30dd613dc4e6840308020f2c48d8a8319ae299c5f995810932077c0ec8159113209920c4c0370c2e13e40e486eb09ee124440384930e06077c260818880fb0f5c09580370c2e13e40e486eb09ee1184236838b255a01f41fb8b050922124c38181df098232540c4ccd928762c5a03ec3d7006e1184236838b255a13f427c84f7191a32e44da94f10312328c106922f00fa09141dfd2fb080d0916122838bb082610a122c4f709fa100401b846107ae13e465c94f11946062423692ad191a007c1ec820d245e5f4c267420d806e13f427b86310c6632f4a078cbe822f0f5c10680372b9e49d427c84fb09ee118408b420d806e0f5cae7927509f213ec27b820d29e260fc1fb957919a108361eb8141006e07ec993411788da4ab4a788cd080b30ebc00ac00900b200dca0983dd07aa0f7c08b80152a06565c21a829f041a091469a429f89f213dc6d68d2d303236a2106d81b0afe1f7c94a8731105e35f46918943302a36da00ac03728260054104cd2d1a6a0824690401587ba00545288245041a0a666a589431a8909166e489431b61083627c84f704124b046d6877b033a203c26f4015806e154c21a9289002a08346d68d4b04123722106c435006e10ec10682990c0e4c5c14f8487048a0eccc24820919e90a7e6d582091b850a666d482091b7509166d282091b35083601b8ced1a92351c1d98607262e121c6a141179b5e37341048d4c80b301646ca407d8df6133a02cc2451b1a08346cb81171b26002402c877900fa33cc6a089652f5501f63c283b31b162c346a980550ab2090ca3c8d61006220b43a087390a7600dc30b81c90dd6178c07b8577108250ec03e4059901a0162122c117041a4dfa11bc43b3029016610681171b2600246cb80591b01083600483d9304d045e08b800907ae35046c6820989fa0f0c94a882f0fc61df43a286f70392074c37585472f563a6c5338832828b0f442ea85230cbe0ffc80a8455094e12ec1cd4123b0364aaca92411787c6365a02cc4f909ee068435f84e0801300dc02c8d030012504c687410d8c02045c0a240099a360ebc68b810d19d2341c0048d1d006e0164681846d1a36178c4348d1307ae346427e8d11304601841fb843728da1014659410d876a346a004c009006e01646818d1b07c6346421b8d150c0e543c1d78d108013002402c8d03006e55042438d11075e346a004c0370a9e0164681846d09fa13e427d8d15153e1f043e592950fde1044ab884130a2a144c2fb8d0900120efc104863b2b9e0e7c689982d0c7a1a04352855d1a21016601b84fd09f2016421a810d1a1e01040918d1d07b2344c68b84551a2a60543f887310fba1f141df850f0715048e0868d0f0082016421a80370fd61f043f798151a2a115468b410d80b210d401b845d1a2a60543f887dd07aa344cc0e83df1a39016668d80591a2204341d78d0e821b00dca8183b319d104163e787dd3039016602c8ce900660ed468783d507be344c6828d1d130e607202ccd1700b2346401b84fb09ee540c6878445130a1f043f798151a2a) (ReplayFast.packedGroup 6 0x5494287955c830b582c0c2421d855e1c5c03a833107324ea2106c72929d5008e01182bd050108265d68bb1213e325c5d441dfa05646cc8db8ef7035a468a0e9ce3b039f241470041c9935e08a20dac01f112906c64a793cc834f0a3c10e889a8313097482f826482b3546c08b4005800a1aca0a3c0050ed1051600294e082530014a154127800a1cca091c0051041047e08f93351ffd047e021803f1eb9045e75f963b1dfe3caa086c3f71c79042e02e946c820b1c5c4f681f1029e0ca43248105102e1424263810b14924d3c06a812f02d214e43a986170f4e2b2cb4892248217142426382f9099629047de940f1471041638b81f106c901f638c94332cd5013624a83a6806f0f9c390862d003e19e200ac7210cfa161c342854f003e189c44a925080130c14a1f4005802a0014004803707c2362a01bc0150012048c6d1400982160134082807d009a0024085806f006e13f408b810d023e371c6bf8db904960b9c21b8d3308da049c6d783f7161a09845ec4127800a35fc1738d3300961064a088d70823f048c026410d809a0434085407d809a042c03e810d876a353203ec04d0012042c03e83b51afd01f6026810b006e01f40828455143101f608f812905ce0b3c692404d80fa01346a080091aee0b9c694810d023a0b3c6b5410d806e01f40268d2908da0432004c10b006e002403e8685009a36546a081171236364c69481271b1e08dc3fb877d2581049e08b80370c0e11542438a1912b610ac00e812726e218d41d5404d809a0012004c10b020a00dc34281171236048c6e38d33001205646dc40099a9a002439887c521c5048e1da810b806e13e427b8123028e042c67c8ced022e246c67d8ceb088a55cc3e087c50fde203400484dd19ee1ac422a8ca882170514085415988aa2882085c10b002a00dc6cf8d9d0d0a23d2085c015000a00dc0a28d9f1a86042cc0283e5123635546d08d2b1ac608dca988790828f0054002814719de547c6bc4147828e33b41708cf0828f051c6a482e11b09051e00a8005006e05140a38d2b08da55344218854828f00540a282e71a850516a8f800482470054002803700fa048ca83951f1b15048e03e8005006e08c46794105876a370203ec00507c23642034c46126810166034801d009606bc0d9957c802b001400a83e7028a056200ac00500b2042c0a38145002a36340828122802b001402c810b028e0ebc6d7981d0fb61f3403e81b50029016602c81450a6505661e08d96828f0f6c002414587c20012026c04d16aa00da091c1b51aa600146ca83b32c0633ca08bc3e5000904360028e31000a0f84694407d875e06d402c80051a663564085955e80b30ec41d78cfc802b3564c028d4d05ce35fa004c43f3029001603e8015001213f427c84f7022e00145c58059071210d4086812307c613d43588145033634b49488d34828b13f46c492911b05048e27b84f9000a045c5c5801500b201f41c381591a4d043600284f909ee016408b8b8b021a04c458b410d800a13e427b801500fa13f465c83f71a560ebc699405989f213dc0028117171613f465c807d002a002437b81c903a61bac20184011506335c533890500b204340ce8d2080b3005400284f909ee13f465c8403150607240e986f70dd6100466b8a67120a01f402c8d20821b13e427b84fd000a32e41fb801507ae36841d78dc680b313e427b8117000a2e2c004819b033a01641f18d8680b313e427b8117000a2e2c004819b033a331400a8387006e185c37886eb00b237cc0868cdb269a20f2086c4f909ee001427e8cb90012005401e86f70392074c375840308022a0c66b8a670bce24140d88d4480b3005400480370a7e24fc6d584651b59001600a8009006e185c37b86f109fa073c0e481d30dd613dc00284c707ae0f8c27184e900b24e8408681231962332c0a38ca5080610040cd8a7919921b14533886310b221845f2874d0f6220fc1a3826726c21b9c43294f9076a03fa091c00507c60f5c03e8009041204d4086c059000a138c1eb81170012005401e84f717020514091843f1b51016600283d7022e13ec27b8409021a01645c4410d806e001427484e307c60f5c2638009002a00f430b86f70de207240e986eb09ee043420d8ccb0806100453c8cc914ce24140a3819b0d8a218441f8d45036224fc29f85e6828f01f40048015007a34b40d88d34821b00141f183d700fa002409a8208800b00142ee811700fa005400484fd09f213ec27b840116f630ac2da81470312043498194070f8214543f784111a5e06746db410d831213f427b8117000a10045bd8c2b0b6a051c0ac85dd00fa005401b86170de2073c0e486eb021a32fcb0684db087e36da086d4f1006e1ac42cf989b105e04d469287ef021a34ba0c4c015070e001427e840109ee045c5bd815900fa349c20d40218a9e1b442d491fe800b0084077811709fa13dc2018b7b160206240a3800527ea32fa002c4fd09ee045c5bd8159196e01f40048015007a0e1c01b86170de213e40e786eb09f6237c20d8cb1260653c423c87c10f92328c24d87ef0e8a32f4002953924f2104c0ce8d2e831313f427b811708062dec0ac8b01185603bc03e8009002a00f401b86170de2073c37583d9000216ec0478cbf0162237c39e841b252a606c14f4021822e00541c38407078e0fb40c480d502b2)))) (q (q (ReplayFast.packedGroup 6 0xcf440a92e701aa2aa4b708bb321422ab41f88baa820b034406982af13da034c2ee80d128b20cb41578a430ae21c540aa81f1020a28dc0b88a49269e1c7c06a812f181e28fc331870b21421a9452092d9147105c606880d3055e290c2ee94590ae20cc499040d1b0a202240fc80d302aa0c749fa80d12702038496f92cf0676513c04e830713b602a41858223040a079406a8171044e08ac625857113c508ae1158ad715b213641af86712c0d08ae115821118a508ae2b8878d0c2e2492113cbb1175a2ab47ab834e81a30c74113889317622eb406893f517660224bc680d5018e1dc2113c0d32d2a07e41b886fb12fe4fd418e820f044e2ec45d680d11766437c5d08305124a502cbc687931952115406a8f5f2c7e3c42113c0d32d2a4fd418e82ab1822305460b85712641086e9a78bb281a7034c5d78aad044e2e840a78405143a2eb410d8bb304560c744bc421b81a62ebc46880d3175e055410d422781a62ebc113827da7be0352113c0d3175e05541138bb30456086e10d98648457034c4688bae844f183c0698aad17625ae45d640d381a609f4c4f82271892035420d8c4f0456307432483271a7e59ca13ec0d3044e09f4628841b189e08ac60e8327057234fc449820f0b4509f6069822704563074624841b189e2b449fa82b915aa3a8c082422b8836034c1138c4f065a224c115980d2616022462880d506be396a115cc49060a2b44c4f83e918a1089e20d815511a20cec0c783f530c9063e78c8ad081a7034c06a822702aa4c7c20d833b269e063cc32422781a603540fb934f0836313c6138c510e1e0ee418e8227148a0d6c56a80750456312444184c70996310c9f6818326d508ae522841b189e0c7405497bf1891089e0638089063a4d3c628841b189e0d6c6248ad5269e314400f88b7058230d2071c7490eae14c2069c0e30802034c07188d10e4a05542fa95af07e9038e56a80d3148a106ca2c833100ea5164b738c4881a710146248405184e2b5420d8c4f06621c5c06980a9080a2b540f4850d102e20543ab92e71691034e202822b18262b5420d8c4f0e2e07a4613817706c602240fc81910222034c071929d185a14341138c3d10261f949d1839328b655e409787fd087908ae2028c2702aa4e0413387b927ea3142113cbaf183a0c94627407d8262135c03e415988361c8c117837124f6076c113889302b22654c36822b2946213a0acc1590ac509e61778956844f1c8c1b881d7045e224c13c8227044a148c00d801d04fa079a13cc22f11261c8c1b881d724f6007c044841b01ca0efc115801d03ce586c13c89b11d0614dca18906916e64294b0a83dd07c615521dfc44911261c8c32a855f135e4b54352872324f608bc044841b16e642941f18c6b077d112611788930e4649ec044841b00c617641ed84490caa26bc96a86a507ae2dcc852444980c608ac4ca83d70415106e391822f0112106c449844908ba183c031878306e249ec0fc80d52d160f6cafd845f045626541eb8b5a88bf224c117815500c6022432a89af25aa1a945b983d72d464934753445d845e022422e833504a1117611788930836018c1ec845b87b60a32224c4010835109611388928837106c391842524ce10fe01b828c887b338c4b144258e460efa20dc41b045e0224128441b9c9a08bc1fa93f52b5d10664aa87131651105eaaf825c88270974aaf826483eb0544ac9413b8d9a1b4c38540c183ea4fbc00f80c1038204ec382439582a207bc03b8394882307a4197970687d720441079534832f2cec5988a05167207cc0cb43d187c62b2a1e7c5710797022472343c78a9a02543254083807a15143bd87770e861f1c24780830fd6136cab64381929a101a05fc0c7058102c64698f3b05d641ea047c0ef011e02c202cc66d153500de1f380bf0e42016493383e1006e38f205fc4050a5a1cea02cc0bf019a033c1f283e1006e01641c083e70e4217d4202801f0aaa22541ba83c70796184c0458b228797199cc3443c7803e4a1c2aa95e111690166202801f07ce31ac1f297d30e4217d42e4826f29ee02fc06680cf07b60f8401b88f900b21a14bab8e8b10fe555c25e82632445016602c84052e350e0620283392e35016600f83e718d61c842fa85c911f20f94be9826f3162033c1f0803700b24d94449839711a21a149114059803e0f9c63587210bea172447c83e52fa609bc05f80cd019e0f8401b815700b261d41c095f713520e5c7928e5305ce198202cc68501123a2a01bc401079e007400d801f006e38c43f48994806f234401b86850802101482c980b00b2121c24d833507ce0f9437083e10d1608ec18e833927be142c5e28be5072e19b4b9f405988020f9c390892a806f0f2c200803711a219f439083c707ca0f6c1e7801d003e0f449fd863d074a531c9c495b307d60164a0543eb87c20f9420083d1301600dc20290590a3e097c1cb8e2e87a31c841e383e7003e18c447643cf87ce1c84b1a85f4879710049e543c78bd6181c2e693fe8783016c1ff4399820a28da085d2b9021651b402d878a871741cc482920e871324c44829201241e263c7404347948e28dc0828a42857b0a340e089ca853f0a341a5429989a22412130c0352a6504de03b81368497264439e9524848b262448a8a85099a2a2a11bc43908760aca118c06d1386497a114c095096a) (q (ReplayFast.packedGroup 6 0x40e1468155041502ee08480bb02051066146820a87eb151c30643e987be0a7a1e3c3bf22090f061e08199009257541ee83e103820a34bac43c18282007c25b80491d2d0efe146800a877306648a282e705a2404a1b1c0610781061e0c38948846b013c11a436180861faa1a7c3df0da216dc00f837103b2076ca4a8155107612c425293b885cb5d640a080ec829301bc43793ed029204bc98388b901a9040e31f810302410ade47497f683bf0b9417182b2825304a473282b707be022411781de856f08cc8159193236a0adc8db90f725fa5e641d787b723361ddc586848f1232468a15bc087056e08cc117919320560f9c77b83d907c6468c1b091b2856f002c87b4087a05643dc04380ef019246d497e8ef70a825454aef90bf0eee00043cf9799056d021e87b902b010e0f7c1f392fd07b20f8c8c98ef7234646cc2a683630969021e8158087232646dc87b92fd0f6e1ddc2478233236a0ee4bde834e8467097409480891cc9021e0948e6503be08bc04382328773077c39a4363834246121b0c3c713921cd2094c12923690d3e58691a282530d3c8db853b21ee0ed41b0919323460f840948ef6869f165c1a792c286c30ed4964434f87be46da193cb4d080d0c96021966e863f010401f967c838b2e0c0a08198832707c438b850d102e200485387570c8e4e3c1d9967881f707140e581cd00ee03ec0c9816686234a0c5a7430b946a290c3c48a44860f0a34005820a85973b84a838ee712d23b0437c82f31d5d01361fe804c849715d444442378392224a115c2372492111c7df4227803a4c5a10dc2ed05de0aca010cc9b0da217ac0104033807200cc6ed4209919e2604619415d8dc2002c0ae41df87c20f741ea81de840b002cbf74171956a2abc55c973b156104e62a384b4820b03b41ef8139020a0f74acb83e12a0610d41ea8171007e082477d91a7236246f408a8204841304e408283e100922d5477b8139020a0f74acb83e12a0610d41ea81710a8e03b410490f51dd646848d784b4841304e408283dd2b2e0f84a81843507aa05c407682ed0072151c0248b55022a082410d824b2305086e87c91a5096a09248dd420981da06748d9417182e240a209cc61707aa0f7c08280ed02720f7408283e101da3bd477186b90a864a6441a874305e63b0c0ce80392a4908160ce824a82e303b408a902d1d8634dc8138039049504e61799030820b0f7c8e180ed07ba46fc4d1903321fa041412491c0820b0f548d483e110623bf2076c10501da0f747bf40ed820a03b41f18f8c81db041407683e51d6103b62cb81392ad203b46f741399eb23e2c1da8def06c20ebc7c04129806226fa082c1291f1605c47bf83b5075e37bc7c38f81027204141f641719e5e3d647c5824902523ac47c483df1f1a06b41ea8f82820b3cbc0828b0d10da2412082cb0d020904a61f383e11f1a3d647978f7f00863e2c0948249258e576a094c5e3025104e6044822f07be0f8c1f383d91f063cbc7588f7f0a9a1b3c25a412992320f6c7c140ed845e03b47bf803d1f1a3e2c79795db075e1ddc7c0848f04ba2c347ac97bd1f05041669e806107ae0fdc3ba8f89074e159c21b8f8481db3e341ea83dd1f063e24044822f1735034e0fb85a481a30504159400b81a2106c5d680d10836002c3078ba08017034420d8aad0e46055417c831f01da2ea432b870b001649ec35281048017034417c841b155a0c7c0058bab03e2034c38c8ba302524d3c06a8aa9025e1334ad8412997562ecc788939510ed03b606980d108362ab40f8814f0ca262443d682f90e460c7cb9e830117460ae493d8ad10209002e068841b155a07c404480d300162ea40a880ed1e3e0c7419a8ba10ca262443d6973d06022e8c15c9430820b035417a8bb281db034c38c80d108362ab439180ed0cb219fc5d092852ce20352076c0d108362ab40058ba903e21c8c06981550e164b54850869517462ecc07684d901aa07dc94292e1063a411c42f8ba081db0d6c1b180d108362ab40f880d30e324d4c9ac88130bbe048cb70865101aa61345d0400b81a2106c39181550cae4b548508ba31766002c24d9455174d002e06980d108362ab40f89047102e1eac3ab881302aa195c8508bb30bba002c39192d517461c2c353869501123c7c213831d066a0b2c5d0814f05765bac1ad901925ae45c43d183012f3e01c42a3864f1e1d034608280d30bba0344b45815501da2e8c09c8bb30d4a04a209cc139020a034c0688a1d175a5fdc40b884d0bba07cca2c86b10c3e427c104978d0cea0354b26927b138a1bec26a8f112c822e9a09cc10501da2e8c06985dd01a22eb450e81f328b25a2c0aa86ed0d2a04a45d9909f193104a638f8ad10e164e74c068311067503b606980d1020a28745d685dd03e6516409481710dde1a6c34e8bb317561c7c07685972c9a04e44b84171825205c41b180d301a2041450e8bad2fee204c3d885dd03e6516438a968b0246177c2f085c30cde53245d282d311aa4d82094c17101a603440828a1d175a5fdc40987b1102e21342ee81f328b25a2c0aa86ed275e04a40bb80d5269e2ecc30f84192c9a427c33a4171867a0414554835b043504a608280d30bba0344a2c864917421bb43208a1d175a5fdc40a8847102e213440981f30e2a05540b8934f1766187c1ad86c30252593418e867482e3) (ReplayFast.packedGroup 6 0x1c4c06e8399146e291c007872305ea0354b75924d06724a12007c3210656003c5d088ef29ba230403b83510ed60352007c33f001e035419780df309a291a007c71320b62054973881325da05bc18e832f0656037c0a4832103e2014c1af812f054e4ba426c83512dc218dc096807300e207340ba8277148e222c4478a35148228e43918659001e4b543c3878f0b7e0a5c14a81ff0a2209aa13bc35f0e26416c40a92e729ba25ac4b7827c82df0cbc19580df17621f9c50e4149ae262ec49b48a1c81bf0cac389805300ee537c08083511026206405480d50f624a045a781cd03a2035c903812b05a20b8c4ef94e717465c4c60440dd8d8e537a029c0df00a65ae406a861f065e0cfc13b800b02920e6403b93df01b90526b5c80d506664c2a029c33f01be0cbc30f870f04ee002c52181ef00ee014c4868c1b1876198c0af814901aa05bc60880e1164d05be005802520d5052619f8a4300ee037c197861f0e1e09dc005835f025e16440b7970920c6165c50340df84ee002c06f8c4f0e22052460f971305fb3ba4160c33f148d09f60f8812f25d213641a89609025a01cc03881750e7d0526625905b102e1d5c4b682f90ab60c84b38817d186e052406a40d1aeb2034205fc06f017d052600580c702920b0213bc75500150856023826481bf101452380df01aa2a0462540df880a291c00586b11896037ca0d8c1f01c30ccc98f402583f20554c3281f901c20094523800b063a0ccc56b8c1f029e312c9d585b101bd009600581f9063a0ccc5038025042a16c45394215af1a09f2012c00b06660c740708a431836192456980251d461d6c15c82bb10a23094b508ad114e507e618e80e100160ce4199802b824205f438a856f0056290c60d879d15a500ae1cc97c50c922b1c99094ed184204bc015417d948e312c60f8ad706ba506a090cc49133a313a088cc3718663064b0b8acc81c3047c1f480e102aa05f2070c3a302aa4b7c107800b15fe10141e080e1023e597c386800b11de0bf484794b881c30f040aa92df0016101400f8277042a221431f8b750016055496f82192702038457f801f03f2044409088ef228d08561d183c115ae19242028ad515b21c44005815525be0864107938101c22bfc00f92cf015223bca078ac907f203541af821515a50fe60fc8707161e627a13bc3c115ae2b641d18155270209dca4843e984ca002a088c9ab114218fc08843c1a9ba002a1d1c15500162bfc1d194dd183d0e8e0aa800b15fe4b7c10c938101c207e41d192cf1142047c33288ef158e03b409780c701a90e8e4429850867f047cc28429f91ee276458d82450f3a5efc5b640e7910200b407383a30dd20ffa11dc6ff2f2d084e6fb8fa7076a3f120dfcbcd0c462f120c0ce4d051905de30f8a3a823f028406481610141030e0bb94608143101405094dd066a1c8c0ac8aad175e2e845d687192ce249ec06a40a1863a030c037808906660604050811f27ea29cc30f8ad72dd6307a08fc40518962b4c6248c1b20c61c5430f8213037e3132015d34f00550286202811f18962b4c6248c1b20c61c540508213037f4d3c0f4802a823f4fd420280dd16ea047c25392528303030c044833300de0c7430b93f50c72047e0fc840501422b4c56a8ad7158e2b6446b978d159203540c080c7037d028620280dd189a312c6248c1b20c61c4476e91130142042693d82b924d9037606e965d189d037619f8b411839030e202831d0476042419980dd0186097c30b820f023e0a7c1f483c105fa1e3462443c187820fa65698ad7158e19d4324884b2e0219ba1e0c40505fa1c543c694b885fb312c60f835d20b6053cb38881701aa1eac17e82b90576627c614429f841e10148318b7503e20a7c1e090470ade205c60f87570f56053c78b8168853f10145ba9063053e5aec1e0c99b189d0a7e253846917ba3c9208fc31d0476042412f80c3053e047c5ee8102823f08ec18e810901860a7c12f811f1c860ecc5ee911c823f030c19984a5094e246c22a8469090210d408f95db0ee61fbc48281f91c76443c1d9950d2216439445f80e110490a7e8059133094e11a421a84768213002c084423b880a08bc11d8e51001634fc19d900b060a164caa582dd12362772105c96729fd04262028bad155a2ec45eb8bae820738041d9900081bb228c20293f50af9030609584c7033a122a05dc3c1017611bc23a83e12a0e0fa205dc1030176030406e80cf2881040e05d80c10216037605d83c108e211ac1ef8089045e40f48f391e923d6440478091e50bc63b4a060c3c1017611c4044807f018201240fc8107135902ee05d83df07c20f7414f40bb817604241ef83c108c60374b1e983d00ba101cbe994f707c207f40818e9081bb0f0423180bb011201fc06083df0dc2114c024801f07aa5deca0a80dc817702ec082cb07011502ee1e0820b2a0e11ac00f8105011202ec3eb41058782082c229846308d6541c024801f01120f5403f8fa5282a0f04105846308d6070420280ef03320f7ca8386e107f223dc08284270bc60bac8fa442785d647da1fcd1ef23da3c0c1fc91da84170f0421384750415109e0cc903d05ce04a21fcc53b0bc6267a105d03d23d60ba40944109821201241ea840306c60212084c3f907ba100c1f08109078211ac1ef91e5011647a478091d90aae40f2084c3dd07be))) (q (ReplayFast.packedGroup 6 0x30d40058c4f06ba07ec1998ad5183a18840998890840f614452241fb989e2b54197930b05c9063e9a78c5082a725cc0a982e9031d07d6471869083cb28145958b35165a171c59841bd9f6e02e20d9c32f0155060e0fb818303f6019c0de418d893608a20a6c14d09d2053406a8bad1766219c40b87fb2dc22e8c2718ba7031a1024a9441af97662eb40078aac829b05340d793f5143906be2638bad01aa06bc0d98baf26a220649408ba701de002c556924d169e0744297415b82b61bb40fa41b381aa05345d681ed175a131c2838819250216c4077800b1206100492689448363207435286930b961b6a0d7c4ed029b2eac06a8bb3175a07b42638aad27922054973827c82430c7406e40c7922e2dbc79240bd823e007c45292a1063a129405e80c700da009409e8121080e196c392855511d9048618e811f018e01b4012801f029a02f44ca87fd25524a84200828d01520f6ca0a829f0629031e05e92a925421b8205ec4a5132a047ca3687fd25522294950831d1c6602f205fc4010aa2097a05ec3d9003e01b4565871f0b6256bc2db945d024205f430a856f040e02fc1d0963280db29cc06a91132f1a0bd456b4067817a01b4063809903660ce49a781af00ce007c0258a6928220bfa063c0c7035e06cc0258ed904be02620abc33302dd02660db81af29e60bac0d880bd036606bc00f804b019e0bcc19d840702ae02640f242f380da033c025941101120bca0d8c06d01125ebc05e806d003e06bc0d9804b0fd2253c71889cf2a120ff4a7483ad03621c8c344934f27f50bfe31c907485e74934b0e42eb83664f72063c1b7035e53ca036c0cf05d6031c03642eb8d0e129a171d4a705a74cb428442c7936e180a153c3790a7a57aa14dc3f707d90a4630f805315ad0a2e199812084f309e493440c386b2030a060c0a9018109f61af82a6830b11640c241df83be242213bc453152900d601a857a84c3010c13040b981720c3a12cc089137508f643989a8840f16a42b0418d831a1aba0d2c2070479016ea36806100b626549ef94d92929063e16982eb1e5905ae076902f05e647020a9c2b301220b444b940c58122517415940ad958628cc5ef839517e102ae5fe8bb1018a2cf40568bd501565fe2056c939127a031405596a727362f0419f8a3102c23004468831d1582301438980ac829b009421940aba7ea28c40a68bb10d4a02ac600893d12724e6c5e08153286a4d420a6c0c5167a07b40a68be909ae2f540558c0127ea28c429a9350829b2f545d880c5167a02ac18697d70d460d645fb82591341052e0319448815b0964a7640ab976216cc06281a516ee234418e86b1167a07b449d85070156205497380ad15820cec5dc818f17a902b6bdd862b248902ae56080c5167a2fa40988405146217740f6893d1272141cb598277102e052c0a680ab015a1d5c396816b091e050407b86b4834b2ec42d986a309d21932062cbb127be30049a78c052616031451881f3034a2f0406782851c9a2fdc14594e304ce1eba0d2d34f180a4e6c5ea927b0dfe4c2ca27945517d2229c5444169902e20543ab92e702d2072c0d2427789ae59ac4ba850684b32b040978b3c84a32654012872a84674a2c55f42298cae1392112ce832ce9027604e9748842b03b4176918a83870b9c170829082c3054c9a84025804a013c7198258811f0ed48744025804a0962017c2e9310d009602780470026005c2da802f009e011c00989a9009601441ec8025080e0fbc04781910452443471f83b52251023e0238013009e09944d48de52fde0f8c07c85bb0026013c1cb843508da0ba4226402586fe000404787432bea005e7ff8e01076a402a009c02500960a34112802500960a340b081c306260ac402788d1004a4c2c0258017002608549cd8579078a1ab40ec86d4842b004413e95cd0a4a0eaa0e1c04704a20094c06930b042a058402582770b2e0a6c82a83fd2d7e027c30781c32736099cae088d12b8e107411985d10ade01dc734429ba61609f6023804f04fa3a2a14bc49b028109f69508f6c84675704197841c844b013c719802482c300940b0823304fa08940278e33140d09f61128025009e012c515423382c20ce4112c21502c30094025828d04fa23440958047004a09f412888ff061a165cc06930b00962bd40b092cf273652f420e94ed0ba105860088225004a09f49858141086a013c023825111fe2bd4c06804b04664aa42e796a702c2176c15188f31e7215b213ec04f004a38cc13bc02504b3012c14641ff92363a2a0bac2ff1cad0096005804704ca002c1178155008e013c025829b06720ccc0ba872504be24741078ea9004a54bc7458f251bba025c66a84a701ee115c70882c71d1105d6005833306720a6c015c31d005505be77881212d020e641568ac50293585c60340e19f86493c179906e81bf0f241ff40bfa2a247b2043c339011101ce4d98df508620792038c4a5010d003e38981f100a6003c17a80dd01aa01c403980bf2e260384199830b148a15bc45e8a46817f014c389800f05ea0354038807301ba287405f8335148e187c2ba878c817f493438980dd143a02fc158820f263e291482d857304b2205a05fd24d0e261adc51f4073823e4c2a038c00f05ea03543898071080a047c094905b102e2134c47801f0242129c0bb8c1f017e5baa038c00f00a6) (q (ReplayFast.packedGroup 6 0x214a36804908fe08240704001ab3a07ec0df8265113e020403f83df080a5f8c2de858908060ea400083e324220f9c083922316e60824053894083f706fc0ea41f583ea153c34741f5a99a076c9b4801f0e4609940d885890b0a169c2c38fe711b106fe2d585b9037e071600f81b0837f0f7cc28826507c616e42dd85c100be51b434f891e81a3082c06841b18e4607d20d4c6fb06d906961d7905c82eb05d41d883b522c1005600a819300b1005609881930112007c00a81a5006e06a41ee84f507ae0f8c2548f531d6a3f1c7da8fa701260ad4aba41a9872e10146fc8b84834b064c098849f066a10140458685056606fc1cb831d006e06941ee84f507ae198424393a1083a5cfc59c82f717fd06966fc8ca0802b06a400a81b100162aac04481a507be4e0a0d8c1a9002a16d40d2c037011206a43908c6b0bea02dc1ba81a500b205041cb8df907ba084a00ac0150b66243a00ac7a90ca618b433e858f002a06d4481869304f506a633f86850352207458881c50b6206c20e2c34304f506a60d7831d0352126c19a85b5080a62c4200817117b6079417a8bc3179a2fc4b9d8bde83531a1419a831d00b2050415981bf035e16d40d48bff0c462f920d4c03701120e5c0a087210bea02dc2008df907ba5cfc27a83d70cc2107478693a083274f7c098409983ee034c04c9310826304c455f819317ce06a45e4814f064257145fd41a98262064c5f38abf02660cfc5178bfb0e2606a41af8b3b309a534ca7641a9957e04c40c98be709aa220c0e2984d015504c660181fb03ae4d3c59d819317ce2afc19f8a2f038a0d645d78bd32bf241a45df836701ae04c43078bc925a2053c190861b29f62fd2098c19318064d3c0a08abf17ce2cec09880ab29a606a407641fb98064d3c59d819317ce2fec26b871f157e04c41b7831d035202ac19a973f179106a618e8c03269e2cec0c98be717f62afc19f871704664faa0c9cabf17f606a460181fd03f6064a0fec1fb015607f41978abe83fb07f40d48c0300162fec389833f145e037455f41fd967607dc0fe887b17a507f60fd80ab0352300c30f8bfb067e28bc0f9869b06b6515c265828517e907ee0d48c0317f6030c0fd8b3b09de0a1406781f727b249cc9378bf5309a2f4c16384cb17920d6ca2841fb818606a46018bfb067e28bc0c884d910ce205440c92e7250207ecb708bd327362efc55f986701ae0fc4108819917ea02a49a584e319ca2d3a0fdc1a906be300a0d4c1a9018616ec7d841a9957e13b45fd80ab061a0cfc517823329be205c3ab94d32f961644a7680a9167604ac0e04193ad7202aa0c7c5c30e3251aa0c6c52b057e0a02087c2d30ce903ce391926081df60f40fe40a38bc603ca039d08101460f840b980a307aa028c92a83dd24b63ca40c78089247e03bca36846b020e01ca077c22f01dd01ce91f80a300920f7492d8073249212ac794818f021e022411783910a4250540c68191096906364de82b3045606745bf4073a4aa063c051810f009256e4229851d0a420634039410f821e58f20c6cf2901460f7492d818f011208bc083946d01df20c415940a392ca06a490e818f014651b41598f291fe61edc3bd87c701de48c40c9921c81df4954b2a9565086a548c92440a383523ca490e818f24aa03bc92e8089020e043c04091432bbe1dec3a183af246206343ba83f70a4614a405190a8831b063479441a9a566063e0c78061246249741f083af2439063e0c782b31e5206a490e81fb033a00fc92e91432bbe1dec3a183d52a4a48fa0fdc3dd24b506a6030923103270ebc92e418fa4aa0184918801d24ba0ebca56921c831b3a6c91f41738a8e37fa0b2c01f2bd1056e1d283a70a4a089a0a3c54f09fe16f207dc4a50251030e0618ad5065e030c56a8c4901f6064c61e40c381f630f456a8c4902a2313c391814701aa05cc62880c3184e059426384ed09d230d462181790ffe378c40b8813100220140ad41658d4a035456a80fb187a1b741818627186a578c0a089470856586462140c3828e035462480c30eae0592061cc4f028e03541ac818d0dca1ed40618345168e30720c6c14701aa2b5462481650eae205c82d416595aa04bc07d8c3d03e205440b38bcb02c905ce624800f15a9051e0a38ad482cb01dc6278baf29ba291207dcad501f6051e624800f031d03ee62480fb001e31420a2c1d1262903ee07d8321065e30743078c4e81f703ec1728147067205120a3c0fb05ca03546248c35028204bc0f480f3189e0d74a37862127d650ec60e8333049e2eba07dd3f501f5051619a8159175d03ee0a38c4901aa03cc522814506b2309c35288af01f5051e1958321065e2ebc60e8c4f093609fa0a2ca45189204bc0a28c4313420fc41ae87630936195ca77875706720cd45d781651839051662480f3031a03ee1ae80dc81e7312407d80f32616035207dc0f301aa002c3b5828a81e703cc522811f040e03ce56a80f3099a310c26c8c510d46131c0fd800b06060a2cc0640f380161d5407980ef03da06440058c4f06ba2da440b80fb06660d9460e40fbb01a0d7c62840f380161d5407981cb01de0644627890116d103ce077819101e6313c5b488170eae1042079c1ed0016055419c80770a0e205c40a8819103e1d5c973928101f6059c0d480f3028a051c1b38c1d02e6304a0fdc00b0eaa) (ReplayFast.packedGroup 6 0x626173904082cf0e1c74e802b2bae47cc820909906c21f243be87912209042e1f391f30a8a0f948f68387021647d474e820d0e520622085d10507ca47b401a8199088a410448281c313c608bc44990c523121824005816704da57b201ad105067e41041f391f30a8a0f941c380351cde0da4085846d11b900d61c380350ef61f1cab998ad1436479a01ac0350f6e259473c420d87ca0f6c1f391ed23ba55548f94189aae64102047c20d0fd5022e10485dd011e413202fc40501162754202808b04ba017c08282092fa6007c4819651140e1c94c3281d90802062469e93b905260e34476420ba1e6208c173936c82f705ec91583b523f5082601588d0840f0ee416680ed05da0b5c80841738a9605ca102c3e5271107f624e812883f75a6440a8847102e2134197835b0c3e1d842f1878c83eb0cfc3f041dd932a054a0dfc3370f4906c6199979a835f12a4bda898b099a2cfa0d2c56f0ae602aa0d1ce0f20e1041e03b8106831b099405540c990d60324be4416d831a09d41644167860a54020b2c02517dd058619c833314e5056e06b82ad1269055e83f81a520a503ae985843501d50216005833901090546033977c828b2abcc3f89ea823f3cac4828f5c81e30c7c799406d80da142cc428071009205140ab80f116fa0544bfb88170eae0b7c59997f710264bb438c850b023e506c5b540f1b10a142c038806d028a055c0a0812f01e1047eb8995350172083c2e282ad102103c602487190a1603c418e833912fa047c5f040f18eaa03b438c850b2fee205c40a88190eae4b9c94080f111520c843078bc481e307340e8816700ea03c40d1884906b2131c2668bcf128e2f8a0abc1410a1601245c0812f02ae03b47ef832117ca323cb8980b910ca17141f58b810a1604bc3ca875719820544c2f4145b10a0504036850b00e201240a28b81025e055c0768fdf06422f9464782b12e26083c05c886500ee4e920abc12f0672047c5f2414580da142cc4280490e3205143aa8b330836056a0a2d885028201b42858071009205140ab80b902ca23942dd812f02da066419a835902c2035c1568075310624d4644818b898e62520b6c50b025e066407683591fbe05865e78929124e6254263816082cb055c05c9885028201b42858049025e06641ac895112a60adc6114157828a01b4c4281410a1605943aa8157174d05960a0850b11ca4e6c0ab805916a22f3a0abc0890092106c03a811f1c72066c4134145b10a0504036850b0eaa2d140ab811f17d501b6c42806d14fe05047ec8145033101b60b286a5310a1c8c0a08fd9147a23949cd8a270172106c7ef806d066a2984a1f8f4282cb62145368a1102823f645a8415b9fbe03720abc12f170d05161af8a10823f106c0a34049828a04c40248ccd023e2c2c78e814112ca092a024c11f028a04c40248a7b08362c2c78e8141028f01d444341458eaa33340a28ccf301a33241998b0b2c2e32420a2c7550d62047c623863902823c74159411f999207dc9a78ccf009229ec389930b310a2c2c253831d199a01dc0b697bf29da5bac66180a902563244956933b0c72215c6ea40f583e603d2083c1f320b6051490340bd91924f6a024cb0b023e4da466684a70091023e8308f3b2f5241e2015c02b27be00ac2d8808f005610142f985f106724b6c1ef80bd04b651040478339005617c41f18001094e12940ee944b08f902f6047833307be00ac2f885f306724b6c12f83e30002100405e84a7094a602c23e841f04490386229848702b500ae08f8e4d011e0ce4199802a81431aac0c58780811f393404480e10142002c203810707b2018c0ab93610b16007c2ec8147060a0f7c00b988712ba4fcc16e808e82af002c08383df2d7e2d4a083c0e1014239344498131063a041c19a8bad155a49346f3410781420384726800b04b103862da800b07be0384c408b5281c316d444985b1035d03460309084814f16b485240a1880a39fc050408186be2e52038c91312be4cc2036c1411fb203b2010c02100f601e44fb4021944e01dc55b40018002008419c808907be38cc102402180424f7c01085b1000216d4038831d00160ccc0364071804216c4000811f0e4a17c496d83e307be16bc2da80d100e25c8a010c3df07c6000408f80810b76101c00f80a7069e0fec01040a78002047c040934f0b760214203871f0b6e20a4463837102ca42840ec85250cbe09a40a09582810b002c0fc815681030f8c042808107ce0702042c00107be38cc0ea84072ba64d840428ff68103000472680010afa000408f83df07c6075420395d326c20204042c15700150206040847f01a1020608f8071a8825fba000d80d00e20004200808100e209941f181fb037e0004ba885bd0b12100c1b1946d2f920d2a040c45106d60db437f81db03b201c40008403003e16ac2dc85b5036252540408893054a197409880ab014e23ccb96832902510206b5f878328462e3c95640718a32148c29481b1010a02040388450814f04c48dc80aa80e316d420185290a4a14641b5836d03b2076c37e865f00e2029c2b2831915e9029e2ea9494810b06fc46897e2810311442da807f867e101a024c32f0251000600083df08a216d4203808913063c9c745400187b207d41f18001037e4b941c18976800306fc000826503f656740248e4b03ae0daa024c25d00be))))) (q (q (q (ReplayFast.packedGroup 6 0x1a041cd85d70ba60a7420283c500220074143867b01120f9cab783d90c120c5c48b811300260b44162401d802206a40ee81c50cf61a042eb839b0ba60f1421f80891e120074a9f979b018d00460d481dd038a1a0421f82a11e1200445aa42a1835207740e2867b0d02175c1cd85d3078a10142a9962d312d09c697b8691054209c41dc448987aa1b8c03f41c583ba02247458553084a002c1a38271038910fe04481dd001623f421f81c50aa63a2a21fc1dd0d021094a249418858b022433042c385860b1400e958c83bb248c8c6800b26164e6c39189e706e627440ed82a503ba5812212c209087e002a194c20918d662c421243258066095402140df86520ea406f426180ce0942078c32504c203c223fc2d51edd11e635c933e868f4d8403f401f803e140a19fc33f068d041619f810482db007c0b64477803e25ea0a2c33f0289021619f808488d30cfc2804467867e4192038c33f00e101b619f806c84630cfc11841e5867e079202dc33f00b503be19f80ee88c70cfcb40416f867e05ba22fc33f264902b619f80ac81cf007c073409d867e02720bec33f02f90e0619f8380864f0cfc1934245867e0912209c33f0825065e19f819688bb0cfca4a440d867e1032010c33f0041116619f90b488af0cfc4f04453803e1b7a137c01f04dd08fe19f823e889b0cfc4794449867e58f2223c33f0e75096619f825888770cfc4894433867e2eda218c01f282910ae19f8b1e884f0cfc43f4423867e56b2151c33f0545107e19f856c883b0cfc4e14417867e257a046c33f0119104619f8a8e880f007c8eb4405803e3e8a201c33f2b750ffe19f941e87f30cfc96643f1867e51021f5c01f1e990fa619f8fd88793007c47d43c7867e49321e2c01f11f10f0619f916a8773007c47143b1803e20ea1d6c33f2f8d0ea600f85d4874f0cfcb8643a5867e5b4a1d1c33f25710e8619f948087330cfca174395867e27da1c8c33f13fd0e3619f8a4c87070cfc43e437f867e21e2016c01f00590de619f8a2886eb0cfc50f436f867e28121b1c33f14910d8619f8a4286bb0cfc4f64351867e29c21a7c33f14bd0d2e19f8a6e868b0cfc5114337867e27ca194c01f0a6d0c7e19f8a5486330cfc5044315867e28d2189c33f14950c3e19f8a5c86170cfc52b4303867e29aa17fc33f14490bde19f8a7485e70cfc52742eb867e29da174c33f13e90b9619f8a0285bf0cfc53e42db867e2a1a16bc33f14590b4e19f89ea859b0cfc53142c9867e27ba163c33f14b50afe19f89fc856b0cfc4fc42b1867e27c214fc33f14010a4e19f8a3285170cfc50b4281867e283213fc33f13d109ee19f8a0a84eb0cfc50a4269867e2a32127c33f14b1092e19f8a0e848f0cfc4fd418389ce060a0d7c1af17f2262c5f94237a976130a119c3e12771020e89c9115201644fc8598ee501061eda115c2b1112e1292114c2090c21089e05d8368844b0224030833f2f9260f41f68b0d04b9084ea11825c832701840c4c33f28d900ce0c48e6d00660f7c73d40339c72010c2f1853b031239b41128ddb07ba0f5473b8e710afe20cc4178835252a1d0cab18e73124206646e980332a4906267038193070e08946ed804303121dec3be87c7120a39bc73a82131cee0f8c1eb8e7b03ea39c2109c2251bb613cc57784450425089611283e11cd9089670380431c7209241f38e7b0f6e1ddc24783db2f7a39c2109ce7d0332286c739421185ce0662106c2db0331064e0218e07049238e20c4c5412582595c6ed4167a82639d200ac5dd02ce064c0a0801482eb60340b3c11504120a3410481670e3a499c00f8175269e108c2e585c91c560504bac8c6c82eb059c00f82090d0a243a0b3c2090f4104de10497d3046d04561f282093149044e0ba915b22ae0ecc727410b85da0b5c70140b7841202da070c20929ed030602f826480c70f6403140af865603b204ac5fd0bfe048a047c2e92281015e482902e801b40f400683e11d89003602180bb1c0e0f7c1ea83dd208640e481f853b0afe015c93f95bd0a3a411435c83b3206e543c81d9563087217e43ef800d107215ac312405787be410c1ea9039012a0f7481f80bb1c0e00c40548199132e023c02b903b0e7a1d4408a843b026e02ba047d04320723b14060808f008503067629039012a1f8c3a28cbb1ff9023e1e183ef01c242c202bc57f012a0dec01892952ac60f0caba903b07de12a422980e12c1640dc80980570406044a021c035015206248c4802b23e6410404791ed00864734882828d00160f5c11791dd2f561df40fa408f811e06642638043239a41040608e790426091c88240c1a082023c0cc84c7008647340c491892bae224c0b389052a1662b2047c189231200ac01a80a9051a0302021d10507aa477401a80bb1cf206248c4802b23e624cc82040359e0a0f6c01a83e1239900d608590c3070e06248c4802b23e60f948f6820d03324104021803523ea3a7435c808e841b47b486191050312462401591f3008211143f587c110564774ad087bf0556284a0fac5450fc620dc0fa4189841a06240cc420d8422083445d4213870e41048f689051d3a62b41098e74842308441e383e1239a441408582870015084e50d8e6e8423083418e946307ce41041ef91cd0a9a39e478296570ef61d0c1ec91dd012a32ec882420d863a070e044833f082d) (ReplayFast.packedGroup 6 0xab406c81eb0e3256ac0ad818b8766590a0c3c719020d05ee366868302db1c6c1b64165a69e18bc0a0415391d24d4a036c62f02ea01b20a5c71705c5051684a90a2803f082400f404d83c6013209bc209140d044e000828c81ef0f449eb40f38caa06fa074c20930c903461049266816f08242fa40b384125f4a058c20918d502860598008813f00244b0409983de1dba035c1c113250196192937c809b0194026406380ee0f4a02dd88104bd015e1b480d11ce900760a28abc8007015c8cb4001803a00ac031800300b6002c12e942301e601ac000405b80060074104809f0132153cba88c9b07360002001c06300060074104809f2fc60ff479340038002007404f83df00c600ac001825d0a4e0f8c050805b268a082497240a180560994001c063003a027c104802b00fe0f7c058845926c2000c05b80890a4e26a41f180a12616037e00581af01f102de00e81d4816300740158451003a027c10480632d7e0f7cbf1802b01125ab4005822b15ea3792031c3df016e2d4c00e809f07ce08241f1807f01622e64bf1802b00c603a422e80df0a9e248a074c02b082606ea031c0b707be4ee4104807f0056097403180b71d1a129425394af1f4902de104807f003a0f9c1f180b10056002c0aa825d08ba1dac00080631d1a06ea058c3e7003a035407480b7016103a61f183df223e38f49bb819d00b6208a05bc01d0412002c0aa94cd03b61172058c01d0412030c06a809f0056165c05880b70016097410b82fd0856179423140b780560f7c71e805b041502c6104802b016201fc1ef806304ba2d4a031d64f003a027c10497e300c502c600e8209013e5f8c015800b02aa097403f82092c9e592422e409f80566032031c02b2a8e018a00ec001003a00ac04f980d193a4224103401d80566034985809f0002082404c807f07b202c413289a900120074743814a816308242dc83df07b20f8c03f809900566034985809f0112016c12e80b701d2054c42b953d0d1611f410f804901720fac156826305be0eb405891be81d3027c04c80010112082403f83e307be016c05b80b307b200ac1b5836d03ae076c25386fb06a6388422e40b7813e0004b278ce101d1027e01588fe813300ac74a408baffa2702006c00d206900d6104890280474cac0b2401d8012002c00e826d011602a414180990262238401a83e507b6178c01191ee81330074005800901160a0c481408b8016002400e826d002223841df820902620694021401d801600741048289001200749b181db07c2078400580cd07ca0f6c04f95ff02f6008e1cb81af1d96061a00ec3470011006e2f180428013004400580b70056044c004833b30ca172c2e4801b003a0a1c9958555004605b200ec009016e00ac00593df0036094400e93dd03ae02240ba97d30226004431c828d086a0f6c1f28237035e022cacf890505da3ea200dc009016e00acc3285c900164f740ec81d70e4a004419d94f72fa60c6c00d81c8803b002405b802b30ca172400593dd03ae1c94008833b2fa6224c09b8305003500260088009003a0aac15482db01120c9444983ff016e0c7419d830501320a2cbc6835908222b441a84099816e0074449801106760c14044832500120aa4155934f313e0a8c1ad8350803b107c2118099083e00441ff8423001204c4156830d016e00ac18e836f01ee0a4c097897d06f200740cc835908664f5c30b8b40803b004405b833b00260074af0943881ef108c07b841e8227002c05b802b018f0f8414640b7801202dc15482ad11a204c205bc011016e02ac4688402816f031c08980b72616107c1b796b90845044e06380090556234498582db05165ae41c840c7818e2344c068410818f60341494009818e224c0898209018e002cbe9872527ba2344c32813703ae00242e4801b803608ecbb2416999022d841af80328227031c0898eb70615044e00883ff018e044c1578ae7047e022408980c7055e2b9c03a803300220ffc198871702d210449a7980d0db200ac0978359268e062c63141698112044c06382af15ce01d4019801107fe5ae41ad86d918c64c2c93d926d060a224a089c01107fe031c12782c90662044c9a782a30c3e2d02089c0c700220ffc16483310e2e0c64097807b27d903de00896b907fd031e00880ab177a031c1ba8423065e5a6440b88150eae4b9c04c8b2b02262a042c882a301ee2b445a48432813300440559699102a211c40b884d065e04c49a7930b0546187c0fd96a10cea10cc37685e30cd20262089cbbd06ea002c00880ab018e108cb4c88170eae0cbc0f98b2b04a22a040978591054603b40cc80f700560d640b4818b0865031e0ba93df155e2f0cb5c8b2a803307a40f582d280231c8c1b684250022106c2118335089a053c18e80c7025e04c400c841e818f1094008841b0262621459582ad06dd0076009971e802300440898089018e3a2c19a801c822762140088685018e002c0448113038a126c074834c838b00440058425018e022420d811302621a1401580591612086c0cc41138d0a094414b80e91e4a1fb416e8112818f004419a801d215e109403f401d884a1e0c22c40118352077400580110c5218c40d3839b0e4652241384011802206a40ee8425301a1c8c1b993fb03b6007497b9489288500761cd85d92d0a1162008c1a903ba002c21f81c50cf6)) (q (ReplayFast.packedGroup 6 0x2be05281752c4a02cc25396ef1371029601f8264811700fc02d408781661c84045405f807e4ad409b403fa78e02bc01f805f0892017407082cb014a021c07740a5807608bc10485dd226a401c29d96570eee123c41983d5224d00fe9e380af01d210041d180a5278e08bc10485dd0b9634f44e997470b0600fc9b6986f094e160421a8905215502969e3803b045e08242ee86650e4208a406885cd1a7a274c2c183f526d9020e3a68b4e80d30f6c102403b818201a41f082090bba08bc05a80a500763a3c034808302e6504c7e882ed0085020e04182090bba08bc05a80a500763a3c92b84b50342010a01dc0b5014a00ec0418069045e08242ee83d5247248ec43a97ab247a1ddc247859f0d62279491a40a58412029477240b58412402c052c28d015d020e1ee806981060f9406c8209010601a483e80b5045e036c1c280a51209036e200820901b238a4c05825e81b302d4104808300d24144117804301b220dc3be87b7015e402a06cc5dd1066397c1f283db247102d60418069209e0824828822f016a20dc3be96f31f56033603380bdb0da0e6205ac209243241442ee883307b6480a034c083045e08242ee80cf07b6414403492192406413c2bf8833120e20dc742877d07e25bcc7d5406981060f9406780cd045e082405a907d24ae24142228443086e3f4492e8069248d02d6104905101060f6c1f285dd016a20cc2cf92390d7e010a05ac22f106e1df43db80b53102096c79240b581060f9411788370efa1edc41a87c7019e097c1f880a5171a1faa041d3c70412020c05780b50bba08bc89f91290afe61bc80540b5815e3b92041c401278e020a052c43526664af492c4083816a0f5c11782090bba02bc7729115227200f405e825b0106402cada80a50b2a241443a86ab06864a7c8a0950b0376406a05ec3d7015e44e488a80b50bba5fbc71e80bd216656d40528595045a1aaa05ecee5007a17b4a0181912d124de205ac209227e4f1c057c15501d1027e044809e807f4ee41c797ee800f02bc04f90f1232e00048cc85e3204a0924c3c81c301da00fcb7987730ef61ddc3e58743091e35f4bde95110a22464433283db07ae3bcc8ca819d016a001c02f813104ba2c348c7807f07de0e7c24080fa815f041404fc09f1cba438470289a9013e397405783e11bb102be04f8e5d017a39840d680ae817b027c1ea8e5c815f0f747334039833a00e4a8c409f813e0004735409f870e027c70280bd01b1027e04f83871bb2381446882412f561dcc48b9295015e01fa06cc9a9120902f605e83e51ccd02f621a8445086e03b4731804b2a1102be1f783f70786398204fcdd91c0a397401e8e691352576c3b99295122e2c34c0595871cc101b62b7871500da2114429867680db1d3c3ae8b4f03a251da02bc8e5003e0004bee801f269e00440a08562803f007c02b8001312a5224a8d81652815015e342816c803f189c316801f00da1b3438d83dd00fe0ec4385839b0cae015a036c0d9269e18bc0a0817b015e02f4313862d036a0ea49a780e300e201b409981a7098e185c35888e501b62ce45988131013e065c0c787190fa61fe206dc0e300da04cc0a340bd82f6038c05780d9269e01c426380ff017a036a071c8e50021036e0bd80d9015e0d6407f86270c5a06d406d88e5002204c407e853081b702bc0bd80d906b203fc06b806d0266189c31681b507520ab407180fd024a049c07a8e1501b623945e8412791ca2f1a092c321169503f606b8367269e01c40bd85bf0ea61d649769281052a204407e8267041e065406d80f5024e053c64540ffa69e01c4313862d036a069c1d480ff035631f44728bbd01c7038c45440ff80da189c31681a7098e141c40b87570a62156c30788e5176903d619a9305112d02f606b83110a0d02be06c86270c5a05ec0da81a7075216fc036934f015e0bac17b82f304961c641ac8de30606204c47280db25da004417f826706560a540e89348815f03649a7806d026618bc0a086270c5a05ec0da84c7017a02bc1ac80f4815f0d2c14083510e3259c41a788e5066a02bc1a240bd81b24d3c038806d026618bc0a086270c5a05ec0da81a70752131c06d8e15017a03d603882750a0e205c3ab855b0c1e09ea05ec8e504ce004407a82db017a093a07ac01104ce03d49ed889306e903d63ca87990eae206c80b82d7065603b45a583350599036e313812526260cd40eb931881b3189c316817b036a069c1d485bf098e01b4317934f0c2e1ac406c83e904fe0b24174839106b2036c4728011057e10ec2838719275a204c3fc92ed0fca4f6c42e83f281b3189c316817b036a069c1d485bf098e4d3c06c8aa5154e2a5c54e81f30e32056cc3f80d703150366313862d02f606d40d383a906b2036458088cb119a2b7c57c82b7160503660f5835900da04d4313862d02f606d49a7862f0282069c2df86d7098e185c35880d901ea2b9c58e850711ca205c409881900221fec97687e52502113c9ed83f301fe21741da8fd081eb036403681350c4e18b40bd934f0c5e05040d385bf098e06fc57288e50e32004455784ad01ea56ac05481c0837f131c0bd81eb06b203642df86cd055a06fc57e88e5157a0714c4180ff15e21d1c19a92ed26324c040eb940c838b131c0bd85bf037e239403c8abc8383090c12b80ed0d0a0cd49b28ece837f) (q (ReplayFast.packedGroup 6 0x54c070d39b15b50286310813509ae536c40b87fb08961024426816d086a19940c88141056618e40f6810f265e0cb4320864702e204ec0b785d90562038405097f482e3129c7e1416f82760fecabc8b43157105b61918a9082cb1a94beb415ba60225643cc415189da5f749f4863308a5051e15685c50f32519c408411b819e044a012c0cf03ee5f6c012811a828b15c402c41398eaa004209bc575022904c6572832118ad049e01b8016824b4d3c95080930281012602581330091046602a900a822b06940824015802a1222086c01508b1012600a8048820b005409840a3802a028a061c0150185040e00a814481ff00540b740fd802a05f207dc015070103d600a832681df00545ba40e9802a0c32071c01504b1038600a96cc81b700541c840d9802a2b9a068c0151625032e00a8af2818b005455340c1802a320a05fc01504d102de00a824e816b005463140b3802a31f2058c01516c502be00a8c58809700545924019815e02c44ca92b3016611d448d97ef016a02c40a88119015e012caf089950166118448d80b70aca00641d5822f204502de12f800900225124785833a803300640598461016e02bc4ca80b10096246c23a83db086202d40a8841d30da00ac21a86170aca0eaca7492ad080e54bc381939b27820e24380802b063a276405f878d0bc60e2a05fc24516da52d42f78b790ece329a00cc0150166118405b80af132a02c4025891b07b610c405a8151083a61b430b831d0032097c2b283ab29d24ab4203952f0c821c0c065939b27820f3458d8b21082e566449b4019802a02a40438ac31526006455d81310e220d7c5c840b7aa2e02c205ac0af1236050423a8e8a816702bc0a040b1815e0504057891b005611d4239846101620fc4bf783ed009a2c341fb825f27fe0a9400440b1815e0fc423a81fe815f02bc23a891b016202b47fb40b180ce044a057c0af269e18e43b58010815f504c48d8ff680430414010408f811e43ea010c3df005a008405783e10b2e00dc7d240af8d1e4b14052c9a903190086803900b004240147d282770386040a010c3dd2012403c21c8fa5082611ac0e180211c0100e61468039014a158c00a812b01aa0d7c061814101260d8c56c8187189902960428b710026077a01cd30b051a029401c80ad802a002c0fc876b066605ba052c015269e0a34052842b03f24c2a052c28d005a158c74a80ad014a4d3c61c819105de09e47609411009e3ffc3e9844320060f5c80440ad8ac600b40c8828d086a13bc05682ef1d82401c23591311ffe4c747f693d9261d02b62b18e95014b029480740398ac63a5401680390d76029602a9136810b0054042409380025f72045c3050585021e00084ed077a5f743158633050e015cc0692ff2fae625419d81db0d4254ec36582a480ff005403f405f8226017c00a800b03f2104a02fc0150002002414680850825017602a930b0461015648d805512ca21c402d911905de43fa02dc905086a103202ac02b006e019c11882611236014613c835700770b540484037806e0bbc76d803705ba00b42a3803b0df2164c4528191096a0f54873403b806e0bbc9c14037805a00dc01d9887166e0f541ee912b035a44f201dc91b282600b44d497ab0efa014471d8e4703a638f450d8e41086e39141eb81f50075014600a802d13525eac3be82650262014448283b51c7a286c897843722720f5c0fa912880a300b4bd58777091e1dcc94a846d0a8e0144886857f027206b483685a10322294c83b4051a22a43c43bf83b322162c341fb9055210e49d402a90dd05f6439201bcee72b7a0142016d13f006e392401691350326448c43883af222d00de0168037222e504c8a1804f201a44d423582dd282243aa01bc3b5227d00b67b3900d05da441a00ac05b002a00dc01682090bba0a344498401001602ac22b8bad174a1c5c1e384ac80b7005401b802d04120a34200800b3016016c04483dd2d1e23ac20c405b805a002c5a9403583fe521a00ac0350e4210044688335063a05d4016801127be0ca405b80b1002a17241e481e502e22f6c17a80ac807f0ed40214037805a022401b4039a01a3ff435d900e806f0f8408a802d27ba075c1f283db080200d40fb80090166130c71e80f93016224c0d740318c420b64048402d818200b4018803707c200fc03384a700b6547c01c403f805a0504018805b07c200b401b951f094e00e67d7823905da089a016c031006e0384104805b008a00fc02f83a3005a547c02e808707c2129424c803908aa15540da80e8810f00c4a8f823280bf109c02dc03107c202fc01fc031006e04da01dd10d076a38fa01cd75b094900c601a803b041200fc02f80311c92016c5674031807200ec018805f007e08bc2ee808b010e0ecc88d8e8f2001021e71f8e8f1c0100e602f803f0076375c1d9805b1dbd00c61ea80a500be00fc059803b0412177499b80af077604341eb80f900a238f4bf7913b161a02d401c80b10b1a1a141378087310e17a405c86b900625f3465a4039894e129421a80312a6e389a018c0930b021f64a03882f106a38ec887908710561dfc3a1803100aa51e41be855904d600e417c90e504020cf4a8d80c4816b3c342438229094902be02f803f2fde08241f6805f041200ec01f913b00a208bc2ee80af086a02d41da81ce816b08bc8868e8f002d) (ReplayFast.packedGroup 6 0x30c0248c15005e15c400483ca80930c54017800901120564562833500ea0cac71b402f805e2ef201bc129004203b2017caaf06ea0414004802f0156012c036402f86ea041438c8009005e2cac5578089020201dc083819b006500be02b8bc306ea002445e8aaf063a018a016c1151c8d008600f80210016104c199833901fe007c010800b08260ce41998019009204940aa944f031229cc0298291003603bcb3b4021803e017c01e8141086a007c00995e107c204e404b8b7115f6008401689052b4e0192016d01d076a3fa2010c02b031221ac146401f805a070c02a802d13520994010808f2b7a11b404e80f9022a007c0008397006e033c02e402180aa00b44d4809d004200bc2424055805a0154010801680ab56f400b402d814e0064015802d013a01549a1900f1c36023c00b83e10df20f547608ff92006080c2fd837b0afe4a448d582a707de1564800980b1fad029e02a819310e24db2047c08f0232070a047c09d2272402c02a89a9011e56f488a89051c7a10dc50d912e813b000423483e507ba049a03ec07d02d5026e10d90b880f701e403d801a812b01ec03b8105074e1bd416b4091894e3a82046c04300ca045203ec8d30fa901a6332813680cf0a6c03f404b865606ca024c0cd261602f2014c049005208c401ec067261500a601483e1007a0f9403480d308ce2dcc05380de809301240eb988d007a00c2014c0570051012601e80310e4649ec02480cd007a0cd4054841d0096027418e800b02b2030c06a8aad175a04bc03e811e80970cd40f3404988a200f601e876b0092019c0698029015a4efc2b14049a61600f6024803d0732023404d81a906a900f6024891f00920db447f86fb0079012620e83332efa02142b1979b022d00f620e803d010a0cccbcd977d022d00f601e80e50742099201ec02906d6075c1aa95432bdd00a69a780290063002c071402981ee1c7c20e8ad103620db200dc03d00360afc0188247072a0124172869901b61c44014827f02f2105ca6b404980ae0afc012829e807b00c4123802904fe133415f401b86ba006c0b282e5057e0d7400d84350062091c34c8029082e036c38c939b059217141b3827f06fe0e0c46d84b31026205440c809502464b9c423883f193e0b4c3aa829f1e2a1914323859b0b32145c398841506be04b200dc2bf066e00a413f801b2dc20b9200dc001005209fc06d84ed06b247bc00d910280630d7415f802904fe00c417296e1066e00f41ca800109c6116c9c4403d886a00c4172802904fe0fa40a0835f033100c635184e9278100a69a782e501b60afc38c988526160a7c18e802502ee0e544288183103606e412340258c4210d43328025006200f40258049081210bc04881fd019600a406897f7102e213419980c480531884018803d009210243328435004a10bc04880288197032c15a409185a24d3c31c80908197191c33988511006120c9a781c72b360b92025c0310e2e1884332804b056a0ac41d294a710a2212c40187a7095e511412382b928620f02025c62101d6012c06588170646213454840eba69e00f2024c03d0cca10d401884a1004a04ac9a7863900921eca062c6750ae22ae2024c3dd088100f601880250142188421a827f082e031455097f7192e206c18e832d1bc20164b898147152d00c60508621086a199401e803104fe0314bfb8817109a05b4bc38a9880634d3c018403d80624d3c01880250142188421a827f018a5fdc40b884d02da2a6401e88570e5e0c7419981450ce900f6000989527ae13a40c24031814200f4075803110ae012406288ab115a03549cd82b7152d01263328621004a10d431c803d01d6012c40b884d02da042406540318c4203ac0258817109a05b406584350cca18e4012812b012200c439782d10c3a19d4024857106662b0a084c15f0cc604ac21a84a7092e01fc1fb810909d6582c6ea4109825610d42628dd481d7009409580a105ca09fca2a833701c3034c1f289de807b199438b8621007a032c1918a9110a2206c02582e509aa1412025c1f32fee58a402540cb8562032c46188c515ee5154070403d886a5e1a012c4350c42199408786390566050401e802509420ad41ae8285048e10b43644025821e00f41728025086a188433286390566050438b80eb05620e94a07864915225ac419b884b038e1e9c084830081d710d428288170ff6112c2049786807b188401281f30a12205c426816d007a032c3fd844b081210d43329787007a07cc01284350cca043c31c862101d6034201ec621004a07cc2848817109a05b438b87f906ee04eca2a803d118603865768ac7056e038201ec0250c4207cc28488170ff6112c20487170ff210d4332810f0c720acc0a080a1026a06dc2538387000249544d2803d07ae48dc0fa87452a4904ee310802503e6142440b87fb08961024426816d086a1994087863915ee5e1c58a80eb82960c740754135a49e5e1c2504025886a1884332810f0c720acc0a084c709aa009456c410f8142043c26384c9269e2a8c35193c101a9043e332862101421c5c28288170ff6112c426816d269e102421a814115325e1c2508aa11f86102c2748aa2814301fc38b813509ae10d4332862103220504159863903da1fe41bb94db102a4b9c40b884d02da1d2c08780a11686040a087c1ed05622bb406588c3158e)))) (q (q (ReplayFast.packedGroup 6 0xe448291cf21fe012e05180428093086c4b280bb0d1a247c01597d5053205fc2b1804301460f945324037a5962412017c4350499001e037800705c20b3c8a5402d85c20842014c02905da3b42014c47f0331009e9cd8004803b07dca34802927b100560248089006e00741d38015001600249cd802700ee117c14982d72dc20d12013c011022a02ac004810500fe4d8413380270726612c1db8bff16721ef45e8402781ea06bc0174015803a022400a80ab022a00b4899809502c600847b24015806e04140138bff0e320052013c1050e22005400e804b00ee01240448037293a00ca00ac04b0092022400e949f01ba041c06b831d02560014086802700b2467c173801526e9012e391801d0092022401b829305ae0dbc025835f01020fe401081670f75012e00e803705ea0a4a024c037003a0e9c024829305ae012cc4281050156123437a404b820a1c4482d8011261602ac08a831d1682010c35d94c88093022400e80490016004408a80771d4202440108a8880936214044801d00ee00b201bd34f006e00741d38b39025e015c07480ab301a4bfc0ec804909da13a45f281410c424e7c0cc82b317da0d649f28bd1030a3112024d80d000262543708bd100322d4201bc1050e3200749a7803700ae012c0248b2f2e9e0d12024c03700024d3c024828704ce007402b80ab25fe0764c06833b00960e9c082939b312a4f5c0b28ad1000a131c27486170612056c0a5960b188a0de2024c001029a62545d14037867a4d3c08287190002007402b980d0156012c19d8037028201640cc835915520dbc59982870d2e570c3108267102e204c0e5884d0f6219cc376834905aa2c2201bd2ff03b260349a7871f000213b4bee83bd003217ac0a8803700120124a7289c70832021c20e4049801200640458116806f088c9ce401d820a006c55e88b311622ab400e8057158600dc54988672dc22acc9cd88e9000900dec42801d955a041400d8abd0156040c34b8817109a0074549930b269e0c74561804329921aec51d401d820a00749cd8ab306b2010a017c0fb1d4d007ebfb881b028d001600f802f0eaa00dc000801f005e02cc002806301720154038804900ba4f5c38a8ae50c2e4d3c5b089a700ea315a02acc1100c602e4185801f005e01543aa8ae5066601740f781331816315a031cc11000a018c43d801f005e018c97f8c8100aa0ccc62b875500ba2b943938b6080c700140b281f716c2007c017875500ba2b9402a833318ae1c9c6404055803e00bc0028ae50eaa01741978001050e09cc985980d06d60db45b080551902075c37d90ef01020d4c009899517dd017601b8c7e80930174640400580da0014024405d80ba018a024c04915d6023c01b8ae4811f621457296e1152d01265728057006d0016002804919020014024807100da007c017800118fe30445a18c57269e0a1c15d8b6104ce48941ac94d5068101c600f802f11ca3202024c01f005e1d5401bc05d0092018a002c6b1003e00bc01b81f7000a4c2ca668096800b07dc00f802f299a001201bc01f005e01c401b8b610eaa001201bc037011d025e00f802f06665282047c00518fe1ac400f802f294201d6199805e806f01b403a87110002007c01783392dc253340eb81d9073a04bc05c8037026261d407982b910ae4dbc26384d318f211dc31896c880eb007c01780b3000a0ce498596e1016101b60368c6500ba3182036c05718ce007c017833900da22f45ac406d98c201b41c680b509b2252c40a92e715ba51d409781cd03962a0404c406d803e00bc1af876b16b1018e0028c868093007c017804916864c22024c05d00c6030438c8ae92e9e012202ec00500ba2bac024800500ba1c5c0f9801f005e5a6440b806d06660d9462e406d800a01749858b6700bf04bc197803680bb017400f802f00be0cbc9a780d5025e00dc199814880bf2b1402ec71700020a1c9a7826700ba2a5c05080b9131a2b8c46d88130f62017c0b28adc80bf0d649cc405d803e00bc9a78b4326121c5c024974f2c2e2d5a024c005003e00bc05b82c7061e1c549a7831903da012440b8b4306260d9400d4049816e07b48234005800a0c5400282c700361c4c02e80492d720c62024c01f005e017c985801b06660c4cb468508800b007c01781f3000a01240fb8ae900da4c2c18e833318b6053cae280b9030631eca7188130f6221dc43d8c6480db3054024c005003e00bc024930b01b20cccb0b80ae80935fdc40b884d0ade001430f848d0ce900160028b65016215bc30f8a97065e1e32002c00509b201249a896e1102a4b9c0368c1518ca2ba413e808118f60944a18406d86be1364b5c861f29ea028457180b909c6440a002c00500930124060400586be13643899351102e204c40a884d108e01d409f86c50bbe178c37686f3000a01b203ac61f00db2a045744063a69e2d9202ec4d909960c64142831e803f08bc00f405599020d7c5b0401f803e01ec0174049ad72036200fc04900aa0024044803300ba007c6f5819b00c6375a00fc0090112007c72140638066067c1f28e4480bb0224017800901620c6454b8719043a2d9439188ff06e2017418e889303b21adcb5f840f16bd012608d804880bf07cc0f8801a80bb06f458c405580aa6214044805702d101560598009005e0f3c63f4049805e012403c83148093) (q (ReplayFast.packedGroup 5 0x18e001955880c3000c11c405d851e423202dc0032df50016a24800480b3000c7924055ae260012028c0031d91013e00196ba8097000cb36404980063cda023c2a5000900fe001900a807b000c799403b8006401a01cc0031e5500de0018e00806b000c7fd4033800637a2017c0031c2500b60018e0c8057000c82b402980063cd2011c26d0009004e0019036801b0034001c0030026011a00ec07b0029000e00182650027008c00989e30086006400e4023802600a401a8023007a00640a08051005e2bea014c02b002600cc063802c8047004c01483b5004500d6015801314ca00b4019c021006900b600981170066028c0164035803241d2019c2d5041900b6009915305da3de2011c013000600cc17682d51bd9007600982ef0075004e00e8003005a004c1f0802b003a004c0118553046a00e2011c023003b004c0018265006a00dc009800304ca4abc0c080850ac60f74027811d28ba007409e4039860e11bc02440238002004c0018023051a00e4027941100ca11c40ae403787c2004a01ac0010aa60ce419980492bfa546c23798948027000c01b8013003200d4117889300ca4bc4176843d08f500d600a803700260064015803500065dd4a8d93c3010a0162009c003002601941778e168027004c00a40238006086c2b1806500865f542f18104802700dc015803500065dd412f8219007e0084011945d019a039401c8bef0026440201ac035006e016c08e801920ce0154025405b806a002402cc00327060bb421440558006389400a404b8006387400a40498c76015cb164035806e000c12f908d006a088201fc00304361aa401f8032808f000c016403780060994016c9a90029001e00881148007000c0a180068007000c024802d005202eca839630805b000c024820712ca00dca054007808e00b400c800312ca504c02d8006808f000c103811700560a34042402d8006498c028802b051a00e402180a300e60b748a9400380aa00b400c844700aa00b400c8047282211d421a89650096010c1708002809700b40108001051a0154a859275255a011ca0884750032012c00580a30426388a025c055005a011ca088475086a008400c89650c320b84880402d805a02ec1768055000226641f0828d08320af4051806a805b012c01680592a3e3eba02cc2ed2a3e0da2016c055009600b4342842725665e6c03096c3257900b6000802d01da0bb48bf83e50449012e0008055051a012c02c808522020bb47b0405980020a3434292eb010a1062025c28d005a03b410a82ed009643ba02ac0490002015405d814300710156024804728220154be7838480ab10d40008965051a) (ReplayFast.packedGroup 4 0x2b1a00ac00306c1004e0018c4c8023000c56b400d80060b02004c0031835001e0018c4a800b2b4c001c003001a022400e802e800700440068005000e224c004802704aa094c04f808b00060064044803302160232002c011001a00fc08a81a500d202fc03c8023006d000e0098011001a00540108065000624848658893022a00fc004804d00090056009801700220034038801480470044006803f12ca045200bc011001a005c010806b0112029200bc011001a004c4d4811500f9004e044800d80020a34009800d00420f84032401380020a34064800c800b00149ff8046801b044c1f081130026000400b800d04be0194078805900960f942938b0d009200a401189e300c6178c1da95a10059008e304830500ba57b40118420805301940089344801b044c0098017001a547c030400d808a00441d18427001a4af422a807f094a0f6c073400d8002547c02883e500de003404d82f10bc600f402d83af005200ac0208478802f158c0088043002e613c01d40438ac6010ca83803a8087004c2b1800100da00ec95e84652a3e019a008c043002201ce00e8089006d010e19c801380020994223828c801b003402183af002501c611e833a8007000c0d14009851e0022037c00302ad01b6001936c802f000c00b406b800619aa032c0032095))) (q (ReplayFast.packedGroup 3 0x7e30b8092803b00cc3aa8001003a007c02a980d004500760188004800300cc00e8001009e00ec00ec02b007e0ccc19c8021007200a40f98955102e213400e4029800a00a409780e1004d007600e8032805700cc0208055005e07cc4aa8817109a23fc00ec01d02ee00aa017c00500120c840178034808300cc00f800500660ab40a380d7010500c6003801300be24bc013400b801601ca001c003006100fe0018084807b000c19f403780060582019c003018500be0018052801f000c007402d80060442015c00301f900a60018edc8017000c005402780060352011c00314e5007600188ee8033000c1b140178006) (q (ReplayFast.packedGroup 2 0xc000801b000a003401e833300be4c2c013400580ae000400d8015001e0062000c00b00661d54000801d063a0ccc00297f7006e205c42680070022009400b850b003e2a42003c033003a001401f871902410016019801d06661d5400080050026001c00481ef269e1c540a78649004e4e5c097802d2876) (ReplayFast.packedGroup 0 0xa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36147 : (runProg 6 (evenMask 217) (s36147,get4 s36147 0) p36147).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4227 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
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
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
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
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6189 := (m.poolC false [17, 29] [30] 0 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h26 h36 h44 h76 h82 h88 h90 h94 h96 h100 h102 h104 h112 h116
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s36147 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3719,(R (R Z7206 u82 82) u88 88),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4749 u76 76),(R Z7743 u44 44),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 (R u102 Z2059 102) 104),Z5310,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u49 Z2932 49),(R (R Z6750 u82 82) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z179,Z3978,(R Z7292 u82 82),Z179⟩,⟨Z1075,(R Z4890 u112 112),Z1075,Z1075⟩,⟨Z2189,(R Z5505 u112 112),Z2189,Z2189⟩,⟨Z3109,(R Z6843 u44 44),Z3109,Z3109⟩⟩,⟨⟨(R Z379 u40 40),Z4144,(R (R (R Z7517 u44 44) u88 88) u94 94),(R Z379 u40 40)⟩,⟨Z1364,(R (R Z5032 u76 76) u112 112),Z1364,Z1364⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6027,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3251 127),(R (R Z6987 u44 44) u94 94),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4354 u112 112),(R Z7634 u94 94),(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5174 u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2707 49),(R Z6495 u94 94),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3500,Z7109,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3765,(R Z7226 u82 82),(R u65 Z27 65)⟩,⟨Z960,Z4771,Z7786,Z960⟩,⟨Z2115,(R Z5351 u22 22),Z2115,Z2115⟩,⟨(R u26 Z2981 26),(R Z6776 u116 116),(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4036 u112 112),(R (R Z7389 u44 44) u116 116),(R u65 Z237 65)⟩,⟨(R (R Z1177 u88 88) u95 95),(R Z4915 u76 76),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨(R (R Z2291 u76 76) u112 112),Z5652,(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨(R u127 Z3152 127),(R (R Z6875 u44 44) u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4204,(R (R Z7536 u88 88) u116 116),(R u65 Z446 65)⟩,⟨(R u26 Z1397 26),(R (R Z5053 u76 76) u112 112),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u113 Z2529 113),(R Z6103 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3295 127),(R Z7031 u116 116),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z691,Z4484,Z7661,Z691⟩,⟨Z1808,(R Z5195 u22 22),Z1808,Z1808⟩,⟨(R (R Z2778 u22 22) u38 38),Z6587,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3551,(R Z7127 u94 94),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3830,(R (R (R Z7245 u82 82) u94 94) u116 116),(R u1 Z44 1)⟩,⟨Z979,(R Z4794 u22 22),(R Z7833 u44 44),Z979⟩,⟨Z2146,(R (R Z5408 u22 22) u112 112),Z2146,Z2146⟩,⟨Z3018,(R Z6800 u88 88),Z3018,Z3018⟩⟩,⟨⟨Z284,(R Z4064 u76 76),(R Z7436 u94 94),Z284⟩,⟨Z1280,(R Z4935 u76 76),Z1280,Z1280⟩,⟨Z2344,(R Z5839 u112 112),Z2344,Z2344⟩,⟨Z3198,(R (R Z6903 u82 82) u88 88),Z3198,Z3198⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4252,(R (R Z7565 u88 88) u116 116),(R (R Z508 u76 76) u90 90)⟩,⟨Z1468,(R Z5073 u22 22),Z1468,Z1468⟩,⟨(R u49 Z2545 49),(R Z6195 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3376,(R Z7052 u82 82),Z3376,Z3376⟩⟩,⟨⟨(R Z722 u94 94),(R Z4660 u112 112),(R Z7686 u116 116),(R Z722 u94 94)⟩,⟨(R Z1893 u38 38),Z5220,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 Z2808 63),(R (R Z6679 u44 44) u116 116),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3632,Z7162,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3877,(R Z7268 u82 82),(R u65 Z118 65)⟩,⟨(R (R Z1020 u82 82) u116 116),Z4831,(R (R Z1020 u82 82) u116 116),(R (R Z1020 u82 82) u116 116)⟩,⟨Z2172,(R Z5450 u112 112),Z2172,Z2172⟩,⟨(R u127 Z3062 127),Z6821,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4108 u76 76) u112 112),(R Z7487 u116 116),(R u79 Z334 79)⟩,⟨(R u26 Z1299 26),(R Z4959 u76 76),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R Z2372 u38 38),(R Z5869 u112 112),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R Z3228 u94 94),(R (R Z6954 u44 44) u88 88),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4300 u22 22) u112 112),(R Z7602 u116 116),(R Z562 u76 76)⟩,⟨(R (R Z1524 u22 22) u32 32),(R Z5098 u112 112),(R (R Z1524 u22 22) u32 32),(R (R Z1524 u22 22) u32 32)⟩,⟨(R u113 Z2634 113),(R Z6363 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3452,(R (R Z7090 u44 44) u88 88),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z748 79),Z4724,(R (R Z7720 u94 94) u116 116),(R u79 Z748 79)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z5292,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨Z2866,(R Z6726 u44 44),Z2866,Z2866⟩,⟨Z3668,(R Z7180 u82 82),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3742,(R (R Z7211 u82 82) u88 88),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4753,Z7758,(R u113 (R u65 Z857 65) 113)⟩,⟨Z2083,(R Z5315 u22 22),Z2083,Z2083⟩,⟨(R u113 Z2947 113),(R Z6754 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3984,(R (R Z7315 u44 44) u88 88),(R (R Z191 u76 76) u100 100)⟩,⟨(R (R Z1125 u82 82) u88 88),(R Z4899 u112 112),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2219,Z5591,Z2219,Z2219⟩,⟨(R Z3118 u116 116),Z6847,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z390,Z4172,(R (R Z7521 u88 88) u94 94),Z390⟩,⟨Z1371,(R (R Z5038 u76 76) u112 112),Z1371,Z1371⟩,⟨(R Z2477 u44 44),Z6051,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3260 127),Z6992,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4364,(R (R Z7640 u94 94) u116 116),(R u79 Z658 79)⟩,⟨(R u36 Z1726 36),(R Z5179 u112 112),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u113 Z2732 113),(R Z6527 u94 94),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3510,Z7114,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3774,(R Z7232 u82 82),(R u65 Z31 65)⟩,⟨Z966,Z4778,(R Z7790 u44 44),Z966⟩,⟨Z2125,(R Z5361 u22 22),Z2125,Z2125⟩,⟨Z2994,Z6783,Z2994,Z2994⟩⟩,⟨⟨Z247,Z4048,(R (R Z7400 u88 88) u94 94),Z247⟩,⟨Z1188,(R Z4919 u76 76),Z1188,Z1188⟩,⟨Z2295,Z5701,Z2295,Z2295⟩,⟨(R u127 Z3163 127),Z6880,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4227,(R (R Z7543 u88 88) u116 116),(R u65 Z452 65)⟩,⟨Z1404,(R Z5057 u22 22),Z1404,Z1404⟩,⟨(R u113 Z2533 113),Z6131,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3318,Z7036,Z3318,Z3318⟩⟩,⟨⟨Z695,(R Z4500 u112 112),Z7666,Z695⟩,⟨(R Z1814 u100 100),(R Z5202 u22 22),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u102 Z2787 102),Z6607,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3574,Z7133,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3854,(R Z7251 u82 82),(R u65 Z65 65)⟩,⟨Z983,(R Z4798 u22 22),Z7842,Z983⟩,⟨Z2156,(R (R Z5412 u22 22) u112 112),Z2156,Z2156⟩,⟨(R u63 Z3025 63),(R Z6804 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u102 Z289 102),(R Z4076 u76 76),(R Z7448 u44 44),(R u102 Z289 102)⟩,⟨(R Z1286 u90 90),(R (R Z4940 u22 22) u76 76),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2349,(R Z5847 u112 112),Z2349,Z2349⟩,⟨Z3203,(R Z6913 u82 82),Z3203,Z3203⟩⟩,⟨⟨Z512,(R Z4264 u22 22),Z7577,Z512⟩,⟨Z1473,(R Z5081 u22 22),Z1473,Z1473⟩,⟨(R u49 Z2549 49),(R (R Z6215 u44 44) u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3394,(R Z7063 u44 44),Z3394,Z3394⟩⟩,⟨⟨(R u15 Z730 15),(R Z4680 u112 112),(R (R Z7692 u44 44) u94 94),(R u15 Z730 15)⟩,⟨(R u102 Z1900 102),Z5244,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u127 Z2834 127),Z6695,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3641,(R Z7166 u44 44),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3881,(R Z7279 u82 82),(R u65 Z129 65)⟩,⟨(R Z1046 u22 22),Z4837,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2176,Z5481,Z2176,Z2176⟩,⟨Z3080,(R Z6826 u116 116),Z3080,Z3080⟩⟩,⟨⟨(R u79 Z343 79),(R Z4116 u76 76),(R (R Z7498 u88 88) u116 116),(R u79 Z343 79)⟩,⟨(R u26 Z1303 26),(R Z4964 u76 76),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R u102 Z2382 102),Z5955,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3234 63),(R Z6966 u44 44),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4304 u22 22),(R Z7618 u44 44),(R Z588 u44 44)⟩,⟨(R u96 Z1651 96),Z5115,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u36 Z2653 36),(R Z6399 u88 88),(R u36 Z2653 36),(R u36 Z2653 36)⟩,⟨Z3460,(R Z7094 u88 88),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z759 15),(R Z4733 u76 76),(R (R Z7725 u44 44) u94 94),(R u15 Z759 15)⟩,⟨(R u102 Z1969 102),Z5296,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R Z2882 u40 40),(R Z6731 u82 82),(R Z2882 u40 40),(R Z2882 u40 40)⟩,⟨Z3684,(R Z7186 u82 82),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3756,(R Z7215 u82 82),(R u65 Z19 65)⟩,⟨Z922,Z4761,(R Z7762 u44 44),Z922⟩,⟨Z2104,(R (R Z5323 u22 22) u112 112),Z2104,Z2104⟩,⟨(R u113 Z2956 113),(R Z6760 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z195 1),(R Z3988 u22 22),Z7331,(R u1 Z195 1)⟩,⟨Z1130,Z4903,Z1130,Z1130⟩,⟨Z2236,Z5635,Z2236,Z2236⟩,⟨(R Z3122 u116 116),Z6854,(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R Z400 u88 88),Z4178,(R (R Z7526 u44 44) u88 88),(R Z400 u88 88)⟩,⟨Z1382,(R (R Z5043 u76 76) u112 112),Z1382,Z1382⟩,⟨(R u49 Z2514 49),Z6067,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3266 63),(R Z7004 u44 44),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z671,Z4444,Z7644,Z671⟩,⟨(R Z1762 u100 100),Z5186,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2743 113),(R Z6551 u44 44),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3525,(R Z7118 u94 94),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3811,(R Z7236 u82 82),(R u1 Z36 1)⟩,⟨Z971,Z4782,Z7796,Z971⟩,⟨Z2134,(R Z5398 u22 22),Z2134,Z2134⟩,⟨Z3005,(R Z6790 u116 116),Z3005,Z3005⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4053 u76 76),(R Z7407 u88 88),(R (R Z270 u22 22) u38 38)⟩,⟨(R (R Z1203 u22 22) u32 32),(R Z4924 u76 76),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2315,(R Z5819 u112 112),Z2315,Z2315⟩,⟨Z3177,Z6889,Z3177,Z3177⟩⟩,⟨⟨Z472,(R Z4238 u112 112),(R Z7556 u88 88),Z472⟩,⟨Z1414,Z5065,Z1414,Z1414⟩,⟨(R u113 Z2537 113),Z6155,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3324,(R (R Z7042 u82 82) u94 94),Z3324,Z3324⟩⟩,⟨⟨Z704,Z4508,Z7676,Z704⟩,⟨(R u36 Z1822 36),(R Z5206 u22 22),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u102 Z2793 102),Z6623,(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3589,(R Z7142 u116 116),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3863,(R Z7255 u82 82),(R Z87 u82 82)⟩,⟨Z987,Z4806,(R (R Z7846 u44 44) u116 116),Z987⟩,⟨Z2163,(R Z5416 u22 22),Z2163,Z2163⟩,⟨(R u63 Z3037 63),Z6809,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z294,(R Z4093 u76 76),(R Z7458 u116 116),Z294⟩,⟨(R u26 Z1291 26),(R (R Z4947 u22 22) u76 76),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2355,(R Z5853 u112 112),Z2355,Z2355⟩,⟨Z3214,(R Z6929 u116 116),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z519 15),(R Z4285 u22 22),(R (R Z7585 u94 94) u116 116),(R u15 Z519 15)⟩,⟨(R (R Z1495 u94 94) u95 95),(R Z5085 u22 22),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u113 Z2573 113),(R Z6231 u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3412,Z7074,Z3412,Z3412⟩⟩,⟨⟨(R u15 Z735 15),Z4698,(R Z7696 u94 94),(R u15 Z735 15)⟩,⟨Z1911,(R Z5254 u112 112),Z1911,Z1911⟩,⟨(R u127 Z2846 127),Z6711,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3649,(R Z7170 u116 116),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3886,(R (R (R Z7284 u44 44) u82 82) u116 116),(R u36 Z150 36)⟩,⟨Z1053,Z4846,Z1053,Z1053⟩,⟨Z2180,(R Z5490 u112 112),Z2180,Z2180⟩,⟨Z3093,(R Z6831 u94 94),Z3093,Z3093⟩⟩,⟨⟨Z354,Z4124,(R Z7502 u88 88),Z354⟩,⟨(R u26 Z1307 26),(R (R Z4987 u76 76) u112 112),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2393,(R Z5987 u94 94),Z2393,Z2393⟩,⟨(R u63 Z3239 63),(R Z6971 u94 94),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z618,(R Z4308 u22 22),(R Z7625 u44 44),Z618⟩,⟨(R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96),Z5125,(R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96),(R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96)⟩,⟨Z2665,(R Z6439 u116 116),Z2665,Z2665⟩,⟨Z3467,Z7098,Z3467,Z3467⟩⟩,⟨⟨(R u15 Z765 15),(R Z4738 u76 76),(R Z7729 u94 94),(R u15 Z765 15)⟩,⟨Z1990,Z5302,Z1990,Z1990⟩,⟨(R u104 Z2888 104),(R Z6737 u94 94),(R u104 Z2888 104),(R u104 Z2888 104)⟩,⟨Z3701,(R Z7194 u82 82),Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3761,(R (R Z7222 u44 44) u82 82),(R u65 Z23 65)⟩,⟨Z949,Z4766,(R Z7766 u116 116),Z949⟩,⟨Z2109,(R Z5345 u22 22),Z2109,Z2109⟩,⟨Z2966,(R Z6765 u88 88),Z2966,Z2966⟩⟩,⟨⟨(R u65 Z221 65),Z4002,(R (R Z7350 u94 94) u116 116),(R u65 Z221 65)⟩,⟨Z1155,(R Z4908 u76 76),Z1155,Z1155⟩,⟨Z2241,(R Z5648 u112 112),Z2241,Z2241⟩,⟨(R u63 Z3127 63),Z6870,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4188,(R Z7530 u88 88),(R u65 Z434 65)⟩,⟨(R Z1392 u95 95),(R Z5049 u76 76),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u113 Z2525 113),Z6087,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3272 63),(R Z7022 u44 44),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z686,Z4460,Z7650,Z686⟩,⟨(R u36 Z1773 36),Z5190,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2755,Z6567,Z2755,Z2755⟩,⟨Z3542,(R (R Z7123 u44 44) u94 94),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3823,(R (R Z7240 u82 82) u94 94),(R u1 Z40 1)⟩,⟨Z975,(R Z4787 u22 22),(R Z7812 u116 116),Z975⟩,⟨Z2142,(R Z5402 u22 22),Z2142,Z2142⟩,⟨(R Z3014 u90 90),(R (R Z6795 u88 88) u94 94),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨Z275,(R (R Z4058 u22 22) u76 76),(R Z7418 u44 44),Z275⟩,⟨Z1235,(R Z4931 u76 76),Z1235,Z1235⟩,⟨Z2327,(R Z5828 u112 112),Z2327,Z2327⟩,⟨Z3194,(R Z6898 u116 116),Z3194,Z3194⟩⟩,⟨⟨Z492,Z4245,(R (R Z7561 u88 88) u116 116),Z492⟩,⟨(R u96 Z1438 96),(R Z5069 u112 112),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2541,(R Z6171 u82 82),Z2541,Z2541⟩,⟨Z3355,(R (R Z7048 u44 44) u82 82),Z3355,Z3355⟩⟩,⟨⟨(R Z718 u94 94),Z4644,(R Z7681 u44 44),(R Z718 u94 94)⟩,⟨(R (R (R u36 Z1844 36) u40 40) u44 44),Z5214,(R (R (R u36 Z1844 36) u40 40) u44 44),(R (R (R u36 Z1844 36) u40 40) u44 44)⟩,⟨(R u102 Z2798 102),(R Z6663 u116 116),(R u102 Z2798 102),(R u102 Z2798 102)⟩,⟨Z3596,Z7151,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3873,(R (R Z7262 u82 82) u116 116),(R u1 Z104 1)⟩,⟨Z995,Z4810,(R Z7850 u116 116),Z995⟩,⟨Z2168,Z5440,Z2168,Z2168⟩,⟨(R u127 Z3051 127),Z6817,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4098 u76 76),Z7466,(R u15 Z309 15)⟩,⟨(R u26 Z1295 26),(R (R Z4951 u22 22) u76 76),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2364,(R Z5864 u112 112),Z2364,Z2364⟩,⟨Z3224,(R Z6946 u88 88),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z551 79),(R Z4296 u22 22),(R Z7592 u44 44),(R u79 Z551 79)⟩,⟨(R u26 Z1506 26),Z5090,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 Z2598 49),(R Z6283 u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3436,(R Z7083 u88 88),Z3436,Z3436⟩⟩,⟨⟨(R u79 Z743 79),(R Z4716 u112 112),(R (R Z7707 u44 44) u94 94),(R u79 Z743 79)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z5285,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u127 Z2852 127),Z6719,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3661,(R Z7176 u82 82),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z3973 u76 76),(R Z7288 u82 82),(R u36 Z160 36)⟩,⟨Z1064,(R Z4885 u112 112),Z1064,Z1064⟩,⟨Z2184,(R Z5499 u112 112),Z2184,Z2184⟩,⟨(R Z3097 u44 44),(R (R Z6836 u94 94) u116 116),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z367,(R Z4128 u22 22),(R Z7508 u88 88),Z367⟩,⟨Z1341,(R Z4994 u76 76),Z1341,Z1341⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6011 u44 44),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3247 63),Z6978,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4320,Z7629,(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5137,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2700,Z6459,Z2700,Z2700⟩,⟨Z3493,Z7105,Z3493,Z3493⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R Z4745 u76 76),(R Z7736 u44 44),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u104 Z2006 104),Z5306,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u49 Z2920 49),Z6744,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3708,(R (R Z7202 u82 82) u88 88),Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3722,(R (R Z7207 u82 82) u88 88),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4750 u76 76),(R Z7745 u116 116),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 (R u102 Z2060 102) 104),Z5311,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u113 Z2940 113),(R Z6751 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z188 u76 76),Z3980,Z7299,(R Z188 u76 76)⟩,⟨Z1112,(R Z4894 u112 112),Z1112,Z1112⟩,⟨(R Z2212 u44 44),Z5506,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3110,Z6844,Z3110,Z3110⟩⟩,⟨⟨Z380,Z4160,(R (R Z7518 u88 88) u94 94),Z380⟩,⟨Z1366,(R Z5033 u76 76),Z1366,Z1366⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6031,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3253 127),(R Z6988 u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4356 u112 112),(R Z7635 u94 94),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5175,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2719 49),(R Z6503 u94 94),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3501,Z7110,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3769,(R (R Z7227 u82 82) u94 94),(R u65 Z28 65)⟩,⟨Z961,Z4772,(R Z7787 u44 44),Z961⟩,⟨Z2116,(R Z5356 u22 22),Z2116,Z2116⟩,⟨(R u26 Z2984 26),Z6777,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u65 Z238 65),Z4038,(R Z7395 u116 116),(R u65 Z238 65)⟩,⟨(R (R Z1179 u88 88) u95 95),(R Z4916 u76 76),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z5683 u112 112),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨(R u127 Z3153 127),(R Z6876 u44 44),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4206,(R Z7537 u88 88),(R u65 Z447 65)⟩,⟨(R u26 Z1398 26),(R Z5054 u76 76),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u113 Z2530 113),(R Z6115 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 (R u96 Z3297 96) 127),Z7032,(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩,⟨⟨Z692,Z4488,(R Z7662 u44 44),Z692⟩,⟨Z1809,(R Z5196 u22 22),Z1809,Z1809⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6591 u116 116),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3564,Z7128,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3831,(R (R Z7246 u82 82) u94 94),(R u1 Z45 1)⟩,⟨Z980,(R (R Z4795 u22 22) u112 112),(R Z7836 u44 44),Z980⟩,⟨Z2153,(R Z5409 u22 22),Z2153,Z2153⟩,⟨(R u63 Z3019 63),(R (R Z6801 u44 44) u88 88),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u102 Z286 102),(R Z4069 u76 76),(R (R Z7441 u94 94) u116 116),(R u102 Z286 102)⟩,⟨(R Z1282 u90 90),(R Z4936 u76 76),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2345,Z5840,Z2345,Z2345⟩,⟨Z3199,(R Z6905 u82 82),Z3199,Z3199⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4254 u22 22),(R Z7566 u88 88),(R (R Z509 u76 76) u90 90)⟩,⟨Z1469,(R Z5075 u22 22),Z1469,Z1469⟩,⟨(R u49 Z2546 49),(R Z6199 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3378,(R Z7054 u88 88),Z3378,Z3378⟩⟩,⟨⟨(R Z723 u94 94),Z4668,Z7687,(R Z723 u94 94)⟩,⟨(R Z1894 u38 38),Z5221,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z2814 63),(R Z6683 u44 44),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3635,(R Z7163 u44 44),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3878,(R (R Z7269 u82 82) u116 116),(R u65 Z126 65)⟩,⟨(R (R Z1021 u88 88) u116 116),(R Z4834 u112 112),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2173,Z5451,Z2173,Z2173⟩,⟨(R u127 Z3063 127),Z6823,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4110 u76 76),(R (R Z7490 u88 88) u94 94),(R u79 Z335 79)⟩,⟨(R u26 Z1300 26),(R Z4961 u76 76),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R u102 Z2379 102),(R Z5870 u112 112),(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R Z3229 u94 94),(R Z6955 u88 88),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨Z579,(R Z4301 u22 22),Z7604,Z579⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5099,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2635 113),(R Z6367 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3454,(R Z7091 u88 88),Z3454,Z3454⟩⟩,⟨⟨(R u79 Z751 79),Z4728,(R Z7722 u94 94),(R u79 Z751 79)⟩,⟨(R u104 (R u102 Z1964 102) 104),Z5293,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨Z2872,Z6727,Z2872,Z2872⟩,⟨Z3670,(R (R Z7183 u44 44) u82 82),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3745,(R (R (R Z7212 u82 82) u88 88) u116 116),(R u1 Z12 1)⟩,⟨(R u26 Z878 26),Z4755,(R Z7759 u44 44),(R u26 Z878 26)⟩,⟨Z2084,(R Z5319 u22 22),Z2084,Z2084⟩,⟨(R u113 Z2952 113),(R Z6755 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R Z3985 u22 22),(R (R Z7317 u88 88) u116 116),(R (R Z192 u76 76) u100 100)⟩,⟨(R (R Z1126 u88 88) u94 94),(R Z4900 u112 112),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2223,(R Z5594 u112 112),Z2223,Z2223⟩,⟨(R Z3119 u116 116),(R Z6851 u44 44),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u104 Z392 104),(R Z4173 u112 112),(R Z7522 u88 88),(R u104 Z392 104)⟩,⟨Z1375,(R Z5039 u76 76),Z1375,Z1375⟩,⟨(R Z2478 u40 40),Z6055,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 (R Z3263 u95 95) 127),(R Z6996 u44 44),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4366,(R Z7641 u94 94),(R u79 Z659 79)⟩,⟨(R Z1737 u38 38),(R Z5183 u112 112),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2733 113),Z6535,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3517,(R Z7115 u116 116),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3794,(R (R Z7233 u44 44) u82 82),(R u65 Z32 65)⟩,⟨Z967,Z4779,(R Z7791 u116 116),Z967⟩,⟨Z2130,(R (R Z5393 u22 22) u112 112),Z2130,Z2130⟩,⟨Z2997,Z6784,Z2997,Z2997⟩⟩,⟨⟨Z249,(R Z4049 u76 76),(R Z7401 u88 88),Z249⟩,⟨Z1189,(R Z4920 u76 76),Z1189,Z1189⟩,⟨Z2300,(R Z5702 u112 112),Z2300,Z2300⟩,⟨(R u127 Z3164 127),(R Z6881 u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z459,Z4232,(R Z7545 u88 88),Z459⟩,⟨(R u26 Z1408 26),Z5058,(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R u113 Z2534 113),Z6135,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3320,(R (R Z7039 u82 82) u88 88),Z3320,Z3320⟩⟩,⟨⟨Z696,Z4502,(R Z7673 u44 44),Z696⟩,⟨(R Z1815 u100 100),(R Z5203 u22 22),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u102 Z2789 102),(R Z6611 u44 44),(R u102 Z2789 102),(R u102 Z2789 102)⟩,⟨Z3575,(R Z7134 u116 116),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3858,(R (R Z7252 u44 44) u82 82),(R u65 Z66 65)⟩,⟨Z984,Z4800,(R (R Z7843 u44 44) u116 116),Z984⟩,⟨(R Z2159 u44 44),(R (R Z5413 u22 22) u112 112),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u63 Z3030 63),(R Z6805 u88 88),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4089 u76 76),(R Z7450 u116 116),(R u102 Z291 102)⟩,⟨Z1287,(R (R Z4944 u22 22) u76 76),Z1287,Z1287⟩,⟨Z2351,(R Z5849 u112 112),Z2351,Z2351⟩,⟨Z3208,(R (R Z6914 u82 82) u116 116),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z513 15),(R Z4266 u22 22),(R Z7578 u94 94),(R u15 Z513 15)⟩,⟨Z1490,(R Z5082 u22 22),Z1490,Z1490⟩,⟨(R u49 Z2550 49),(R Z6219 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3395,Z7067,Z3395,Z3395⟩⟩,⟨⟨(R u15 Z731 15),Z4692,(R Z7693 u94 94),(R u15 Z731 15)⟩,⟨(R u102 Z1901 102),Z5245,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u127 Z2837 127),Z6699,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3642,(R Z7167 u116 116),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3883,(R Z7281 u82 82),(R u65 Z130 65)⟩,⟨(R Z1048 u22 22),Z4841,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2177,(R Z5484 u112 112),Z2177,Z2177⟩,⟨Z3086,Z6827,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z344 79),(R Z4118 u76 76),(R Z7499 u88 88),(R u79 Z344 79)⟩,⟨(R u26 Z1304 26),(R Z4965 u76 76),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R u102 Z2383 102),Z5959,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3235 63),(R Z6968 u116 116),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4305 u22 22),Z7622,(R Z589 u44 44)⟩,⟨(R u96 (R (R (R Z1653 u88 88) u94 94) u95 95) 96),Z5120,(R u96 (R (R (R Z1653 u88 88) u94 94) u95 95) 96),(R u96 (R (R (R Z1653 u88 88) u94 94) u95 95) 96)⟩,⟨(R u36 Z2655 36),Z6411,(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3462,Z7095,Z3462,Z3462⟩⟩,⟨⟨(R u15 Z760 15),(R Z4734 u76 76),(R (R Z7726 u44 44) u94 94),(R u15 Z760 15)⟩,⟨(R u102 Z1970 102),Z5297,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R Z2883 u40 40),(R Z6734 u88 88),(R Z2883 u40 40),(R Z2883 u40 40)⟩,⟨Z3686,(R Z7187 u82 82),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3758,(R (R Z7216 u82 82) u94 94),(R u65 Z20 65)⟩,⟨Z940,Z4763,(R Z7763 u116 116),Z940⟩,⟨Z2105,(R Z5324 u22 22),Z2105,Z2105⟩,⟨(R u113 Z2958 113),(R (R Z6761 u82 82) u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3990,(R Z7338 u44 44),(R u1 Z200 1)⟩,⟨Z1132,(R Z4904 u76 76),Z1132,Z1132⟩,⟨Z2237,(R Z5639 u112 112),Z2237,Z2237⟩,⟨(R Z3123 u116 116),Z6855,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u1 Z414 1),Z4180,(R Z7527 u88 88),(R u1 Z414 1)⟩,⟨(R Z1388 u95 95),(R Z5044 u76 76),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u49 Z2515 49),Z6071,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3267 63),(R Z7006 u116 116),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z676,Z4452,(R Z7647 u44 44),Z676⟩,⟨Z1765,(R Z5187 u112 112),Z1765,Z1765⟩,⟨(R u113 Z2744 113),Z6555,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3536,(R Z7119 u94 94),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3813,(R Z7237 u82 82),(R u1 Z37 1)⟩,⟨Z972,Z4783,(R Z7808 u44 44),Z972⟩,⟨Z2135,(R (R Z5399 u22 22) u112 112),Z2135,Z2135⟩,⟨Z3008,Z6791,Z3008,Z3008⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4055 u76 76),(R (R Z7408 u88 88) u116 116),(R (R Z271 u22 22) u38 38)⟩,⟨(R (R Z1204 u22 22) u32 32),(R Z4925 u76 76),(R (R Z1204 u22 22) u32 32),(R (R Z1204 u22 22) u32 32)⟩,⟨Z2318,Z5820,Z2318,Z2318⟩,⟨Z3182,(R Z6890 u94 94),Z3182,Z3182⟩⟩,⟨⟨(R u26 Z475 26),(R Z4240 u112 112),(R (R (R Z7558 u44 44) u88 88) u116 116),(R u26 Z475 26)⟩,⟨(R u96 Z1425 96),Z5066,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R u113 Z2538 113),(R Z6159 u116 116),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3325,(R Z7043 u82 82),Z3325,Z3325⟩⟩,⟨⟨Z708,Z4512,(R Z7678 u44 44),Z708⟩,⟨(R u36 Z1828 36),(R Z5207 u22 22),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2794,Z6627,Z2794,Z2794⟩,⟨Z3591,Z7144,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z88,Z3864,(R Z7256 u82 82),Z88⟩,⟨Z988,Z4807,(R (R Z7847 u44 44) u116 116),Z988⟩,⟨Z2164,(R Z5417 u22 22),Z2164,Z2164⟩,⟨(R u127 Z3045 127),(R Z6813 u44 44),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z300,(R Z4094 u76 76),Z7459,Z300⟩,⟨(R u26 Z1292 26),(R (R (R Z4948 u22 22) u76 76) u112 112),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2358,(R Z5857 u112 112),Z2358,Z2358⟩,⟨Z3215,(R Z6932 u88 88),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z524 15),(R Z4287 u22 22),(R Z7586 u94 94),(R u15 Z524 15)⟩,⟨(R (R Z1496 u94 94) u95 95),(R Z5086 u22 22),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u113 Z2575 113),Z6255,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3432,(R Z7077 u44 44),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z739 15),Z4704,(R (R Z7700 u44 44) u94 94),(R u15 Z739 15)⟩,⟨Z1923,Z5255,Z1923,Z1923⟩,⟨(R u127 Z2847 127),Z6713,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3654,(R Z7171 u116 116),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3907,(R (R Z7285 u44 44) u82 82),(R u36 Z156 36)⟩,⟨Z1057,Z4847,Z1057,Z1057⟩,⟨Z2181,Z5491,Z2181,Z2181⟩,⟨(R Z3094 u44 44),(R Z6833 u94 94),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z356,(R Z4125 u22 22),(R Z7503 u88 88),Z356⟩,⟨(R u26 Z1308 26),(R Z4988 u76 76),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u102 Z2394 102),Z5991,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3240 63),Z6972,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4310 u22 22),(R Z7626 u44 44),(R u15 Z619 15)⟩,⟨(R u96 (R (R Z1657 u88 88) u95 95) 96),Z5126,(R u96 (R (R Z1657 u88 88) u95 95) 96),(R u96 (R (R Z1657 u88 88) u95 95) 96)⟩,⟨(R u36 Z2666 36),Z6445,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3488,Z7101,Z3488,Z3488⟩⟩,⟨⟨(R u15 Z767 15),(R Z4739 u76 76),(R (R Z7730 u94 94) u116 116),(R u15 Z767 15)⟩,⟨(R Z2001 u40 40),(R Z5303 u112 112),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u104 Z2899 104),Z6738,(R u104 Z2899 104),(R u104 Z2899 104)⟩,⟨Z3703,(R Z7198 u82 82),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3762,(R Z7223 u82 82),(R u65 Z24 65)⟩,⟨Z950,Z4767,(R Z7767 u116 116),Z950⟩,⟨Z2110,(R (R Z5348 u22 22) u112 112),Z2110,Z2110⟩,⟨Z2976,Z6767,Z2976,Z2976⟩⟩,⟨⟨(R u65 Z225 65),Z4024,(R Z7357 u44 44),(R u65 Z225 65)⟩,⟨Z1167,(R Z4909 u76 76),Z1167,Z1167⟩,⟨Z2271,(R Z5649 u112 112),Z2271,Z2271⟩,⟨(R u63 Z3128 63),(R Z6871 u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4190 u22 22),(R Z7531 u88 88),(R u65 Z437 65)⟩,⟨(R Z1393 u95 95),(R Z5050 u76 76),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u113 Z2526 113),(R Z6091 u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3291 127),(R Z7027 u44 44),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z688,Z4464,(R Z7655 u44 44),Z688⟩,⟨(R u36 Z1774 36),Z5191,(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨Z2764,Z6571,Z2764,Z2764⟩,⟨Z3545,(R Z7124 u94 94),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3826,(R (R Z7242 u82 82) u94 94),(R u1 Z41 1)⟩,⟨Z976,(R Z4791 u22 22),(R Z7815 u116 116),Z976⟩,⟨Z2143,(R (R Z5404 u22 22) u112 112),Z2143,Z2143⟩,⟨(R Z3015 u90 90),(R Z6796 u88 88),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u102 Z277 102),(R (R Z4059 u22 22) u76 76),Z7422,(R u102 Z277 102)⟩,⟨(R u26 Z1236 26),(R Z4932 u76 76),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2338,(R Z5832 u112 112),Z2338,Z2338⟩,⟨Z3195,Z6899,Z3195,Z3195⟩⟩,⟨⟨Z503,Z4246,(R Z7562 u88 88),Z503⟩,⟨(R (R Z1444 u76 76) u90 90),Z5070,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u49 Z2542 49),(R (R Z6179 u82 82) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3357,(R Z7049 u82 82),Z3357,Z3357⟩⟩,⟨⟨Z719,Z4648,(R Z7682 u116 116),Z719⟩,⟨Z1871,Z5215,Z1871,Z1871⟩,⟨(R u102 Z2799 102),Z6667,(R u102 Z2799 102),(R u102 Z2799 102)⟩,⟨Z3602,(R Z7158 u44 44),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3874,(R Z7263 u82 82),(R u65 Z115 65)⟩,⟨Z1004,Z4811,Z7851,Z1004⟩,⟨Z2169,Z5441,Z2169,Z2169⟩,⟨(R u127 Z3056 127),(R Z6818 u94 94),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4100 u76 76),Z7467,(R u15 Z320 15)⟩,⟨(R u26 Z1296 26),(R Z4953 u76 76),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2367,(R Z5865 u112 112),Z2367,Z2367⟩,⟨(R Z3225 u94 94),(R (R Z6948 u88 88) u94 94),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4297 u22 22) u112 112),(R Z7594 u116 116),(R u79 Z555 79)⟩,⟨(R u26 Z1507 26),Z5094,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u49 Z2610 49),Z6291,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3437,(R (R Z7084 u88 88) u94 94),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z744 79),(R Z4718 u112 112),(R Z7708 u94 94),(R u79 Z744 79)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z5288 u112 112),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨Z2855,(R Z6720 u94 94),Z2855,Z2855⟩,⟨Z3663,(R (R Z7177 u82 82) u94 94),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z3974 u76 76),(R Z7289 u82 82),(R u36 Z161 36)⟩,⟨Z1071,Z4886,Z1071,Z1071⟩,⟨Z2186,Z5501,Z2186,Z2186⟩,⟨Z3100,(R Z6837 u94 94),Z3100,Z3100⟩⟩,⟨⟨(R Z375 u40 40),Z4130,(R (R Z7509 u88 88) u116 116),(R Z375 u40 40)⟩,⟨Z1343,(R Z4995 u76 76),Z1343,Z1343⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6015,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3248 127),Z6980,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4322,(R Z7631 u116 116),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5168 u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2701 49),Z6463,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3495,Z7106,Z3495,Z3495⟩⟩,⟨⟨Z811,(R Z4746 u76 76),Z7737,Z811⟩,⟨(R u104 Z2009 104),(R Z5307 u112 112),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u49 Z2921 49),(R Z6745 u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3710,(R (R Z7203 u82 82) u88 88),Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3733,(R (R Z7209 u82 82) u88 88),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4751,(R Z7754 u44 44),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 (R u102 Z2072 102) 104),Z5312,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u113 Z2943 113),(R Z6752 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3981,(R (R Z7309 u88 88) u94 94),(R (R Z189 u76 76) u100 100)⟩,⟨(R (R (R Z1123 u82 82) u88 88) u94 94),Z4897,(R (R (R Z1123 u82 82) u88 88) u94 94),(R (R (R Z1123 u82 82) u88 88) u94 94)⟩,⟨(R Z2214 u44 44),Z5507,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3113,(R Z6845 u116 116),Z3113,Z3113⟩⟩,⟨⟨(R u104 Z383 104),Z4164,(R (R (R Z7519 u88 88) u94 94) u116 116),(R u104 Z383 104)⟩,⟨Z1369,(R Z5034 u76 76),Z1369,Z1369⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z6035 u82 82),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u127 Z3254 127),(R (R Z6989 u94 94) u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4358,(R (R Z7638 u44 44) u94 94),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5176,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2727 113),(R (R Z6515 u44 44) u94 94),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3503,Z7112,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3771,(R Z7228 u82 82),(R u65 Z29 65)⟩,⟨Z964,Z4776,(R (R Z7788 u44 44) u116 116),Z964⟩,⟨Z2121,(R (R Z5359 u22 22) u112 112),Z2121,Z2121⟩,⟨Z2986,Z6778,Z2986,Z2986⟩⟩,⟨⟨(R u65 Z239 65),Z4042,(R Z7396 u116 116),(R u65 Z239 65)⟩,⟨(R (R Z1180 u88 88) u95 95),(R (R Z4917 u76 76) u112 112),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),(R Z5689 u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,⟨(R u127 Z3154 127),(R Z6877 u44 44),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4208,(R Z7538 u88 88),(R u65 Z449 65)⟩,⟨Z1402,(R Z5055 u76 76),Z1402,Z1402⟩,⟨(R u113 Z2531 113),Z6119,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 (R u96 Z3299 96) 127),(R Z7034 u116 116),(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩,⟨⟨Z693,Z4492,Z7663,Z693⟩,⟨(R Z1812 u100 100),(R Z5200 u22 22),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2781,Z6595,Z2781,Z2781⟩,⟨Z3566,Z7131,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3832,(R (R Z7247 u82 82) u94 94),(R u65 Z62 65)⟩,⟨Z981,(R Z4796 u22 22),Z7839,Z981⟩,⟨Z2154,(R Z5410 u22 22),Z2154,Z2154⟩,⟨(R u63 Z3023 63),(R Z6802 u88 88),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z287,(R Z4071 u76 76),Z7444,Z287⟩,⟨(R Z1283 u90 90),(R (R Z4937 u22 22) u76 76),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2347,(R Z5843 u112 112),Z2347,Z2347⟩,⟨Z3200,(R (R Z6906 u82 82) u94 94),Z3200,Z3200⟩⟩,⟨⟨(R Z510 u90 90),(R Z4256 u22 22),(R Z7567 u94 94),(R Z510 u90 90)⟩,⟨Z1470,(R Z5076 u22 22),Z1470,Z1470⟩,⟨(R u49 Z2547 49),(R Z6203 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3380,Z7056,Z3380,Z3380⟩⟩,⟨⟨(R u15 Z726 15),Z4672,(R Z7688 u94 94),(R u15 Z726 15)⟩,⟨(R Z1896 u38 38),Z5240,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z2815 63),(R Z6687 u44 44),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3637,(R (R Z7164 u44 44) u116 116),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3879,(R Z7270 u82 82),(R u65 Z127 65)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),Z4835,(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨Z2174,Z5452,Z2174,Z2174⟩,⟨Z3071,(R Z6824 u44 44),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z340 79),(R Z4112 u76 76),(R Z7491 u88 88),(R u79 Z340 79)⟩,⟨(R u26 Z1301 26),(R (R Z4962 u76 76) u112 112),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2380,(R Z5871 u112 112),Z2380,Z2380⟩,⟨(R u63 Z3232 63),(R (R Z6956 u88 88) u116 116),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z586,(R Z4302 u22 22),(R Z7607 u44 44),Z586⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5100,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2636 113),(R Z6387 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3456,(R (R Z7092 u88 88) u116 116),Z3456,Z3456⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z4730,(R (R Z7723 u44 44) u94 94),(R (R u79 Z757 79) u95 95)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z5294 u112 112),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨Z2874,(R Z6728 u116 116),Z2874,Z2874⟩,⟨Z3680,(R Z7184 u82 82),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3746,(R (R Z7213 u82 82) u88 88),(R u1 Z15 1)⟩,⟨(R Z887 u22 22),Z4756,(R (R Z7760 u44 44) u116 116),(R Z887 u22 22)⟩,⟨Z2095,(R Z5320 u22 22),Z2095,Z2095⟩,⟨(R u113 Z2953 113),(R Z6756 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R Z3986 u22 22),(R Z7321 u94 94),(R (R Z193 u76 76) u100 100)⟩,⟨(R (R (R Z1128 u82 82) u88 88) u94 94),Z4901,(R (R (R Z1128 u82 82) u88 88) u94 94),(R (R (R Z1128 u82 82) u88 88) u94 94)⟩,⟨Z2224,(R Z5628 u112 112),Z2224,Z2224⟩,⟨Z3120,Z6852,Z3120,Z3120⟩⟩,⟨⟨(R u104 Z394 104),(R Z4174 u112 112),(R Z7523 u88 88),(R u104 Z394 104)⟩,⟨Z1376,(R Z5040 u76 76),Z1376,Z1376⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6059 u94 94),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3264,(R Z6998 u116 116),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z660 79),Z4424,(R Z7642 u94 94),(R u79 Z660 79)⟩,⟨(R u102 Z1755 102),Z5184,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2738 113),Z6539,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3521,Z7116,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3797,(R Z7234 u82 82),(R u65 Z34 65)⟩,⟨Z969,(R Z4780 u112 112),(R Z7794 u116 116),Z969⟩,⟨Z2131,(R Z5394 u22 22),Z2131,Z2131⟩,⟨Z3002,Z6785,Z3002,Z3002⟩⟩,⟨⟨Z258,(R Z4051 u76 76),(R Z7403 u88 88),Z258⟩,⟨Z1192,(R (R Z4921 u22 22) u76 76),Z1192,Z1192⟩,⟨Z2303,(R Z5704 u112 112),Z2303,Z2303⟩,⟨(R u127 Z3165 127),(R Z6882 u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u26 Z465 26),Z4234,(R Z7553 u88 88),(R u26 Z465 26)⟩,⟨(R u26 Z1409 26),Z5060,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u113 Z2535 113),Z6139,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3321,(R Z7040 u82 82),Z3321,Z3321⟩⟩,⟨⟨Z697,Z4504,Z7674,Z697⟩,⟨Z1817,(R (R Z5204 u22 22) u112 112),Z1817,Z1817⟩,⟨Z2790,Z6615,Z2790,Z2790⟩,⟨Z3578,Z7136,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3860,(R Z7253 u82 82),(R u65 Z68 65)⟩,⟨Z985,Z4801,(R Z7844 u44 44),Z985⟩,⟨(R Z2160 u44 44),(R (R Z5414 u22 22) u112 112),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u63 Z3031 63),(R Z6807 u94 94),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u102 Z292 102),(R Z4091 u76 76),Z7451,(R u102 Z292 102)⟩,⟨(R u26 Z1289 26),(R (R Z4945 u22 22) u76 76),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2352,Z5850,Z2352,Z2352⟩,⟨Z3209,(R Z6915 u82 82),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z517 15),(R Z4268 u22 22),(R (R Z7583 u44 44) u94 94),(R u15 Z517 15)⟩,⟨Z1491,(R Z5083 u22 22),Z1491,Z1491⟩,⟨(R u49 Z2551 49),(R (R Z6223 u82 82) u116 116),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3397,(R Z7068 u88 88),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z732 15),(R Z4694 u112 112),(R (R Z7694 u94 94) u116 116),(R u15 Z732 15)⟩,⟨(R u102 Z1905 102),Z5246,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 Z2840 127),(R Z6703 u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3644,Z7168,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z139,Z3884,(R Z7282 u82 82),Z139⟩,⟨Z1051,Z4842,Z1051,Z1051⟩,⟨Z2178,Z5486,Z2178,Z2178⟩,⟨Z3089,(R Z6829 u94 94),Z3089,Z3089⟩⟩,⟨⟨(R u79 Z346 79),(R Z4120 u76 76),(R Z7500 u88 88),(R u79 Z346 79)⟩,⟨(R u26 Z1305 26),(R Z4979 u76 76),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R u102 Z2391 102),(R Z5963 u82 82),(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R u63 Z3237 63),Z6969,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4306 u22 22),(R Z7623 u44 44),(R Z590 u44 44)⟩,⟨(R u96 (R (R (R Z1654 u88 88) u94 94) u95 95) 96),(R Z5123 u112 112),(R u96 (R (R (R Z1654 u88 88) u94 94) u95 95) 96),(R u96 (R (R (R Z1654 u88 88) u94 94) u95 95) 96)⟩,⟨(R u36 Z2663 36),Z6419,(R u36 Z2663 36),(R u36 Z2663 36)⟩,⟨Z3463,(R Z7096 u94 94),Z3463,Z3463⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4735 u22 22) u76 76),(R (R Z7727 u94 94) u116 116),(R u15 Z762 15)⟩,⟨(R u102 Z1975 102),(R Z5299 u112 112),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R Z2884 u40 40),Z6735,(R Z2884 u40 40),(R Z2884 u40 40)⟩,⟨Z3688,(R (R Z7188 u82 82) u88 88),Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3759,(R Z7217 u82 82),(R u65 Z21 65)⟩,⟨Z941,(R Z4764 u112 112),Z7764,Z941⟩,⟨Z2107,(R Z5325 u22 22),Z2107,Z2107⟩,⟨Z2961,(R Z6762 u82 82),Z2961,Z2961⟩⟩,⟨⟨(R u1 Z201 1),Z3998,(R Z7340 u116 116),(R u1 Z201 1)⟩,⟨Z1153,(R (R Z4905 u22 22) u76 76),Z1153,Z1153⟩,⟨Z2238,(R Z5643 u112 112),Z2238,Z2238⟩,⟨Z3124,(R Z6860 u116 116),Z3124,Z3124⟩⟩,⟨⟨(R u1 Z415 1),Z4182,(R (R Z7528 u88 88) u116 116),(R u1 Z415 1)⟩,⟨(R Z1389 u95 95),(R Z5046 u76 76),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u49 Z2518 49),Z6079,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3269 63),Z7007,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z679,(R Z4456 u112 112),Z7648,Z679⟩,⟨(R u36 Z1770 36),(R Z5188 u112 112),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2745 113),(R Z6559 u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3539,(R Z7120 u94 94),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3816,(R (R Z7238 u82 82) u94 94),(R u1 Z38 1)⟩,⟨Z973,(R Z4784 u22 22),(R (R Z7809 u44 44) u116 116),Z973⟩,⟨Z2136,(R Z5400 u22 22),Z2136,Z2136⟩,⟨Z3012,(R Z6793 u88 88),Z3012,Z3012⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4056 u76 76),(R Z7412 u94 94),(R (R Z272 u22 22) u38 38)⟩,⟨(R Z1205 u22 22),(R Z4929 u76 76),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2319,Z5822,Z2319,Z2319⟩,⟨Z3185,(R Z6896 u44 44),Z3185,Z3185⟩⟩,⟨⟨(R u26 Z478 26),Z4242,(R (R Z7559 u44 44) u88 88),(R u26 Z478 26)⟩,⟨(R u96 Z1427 96),Z5067,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u113 Z2539 113),Z6163,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3326,(R Z7044 u82 82),Z3326,Z3326⟩⟩,⟨⟨Z710,(R Z4634 u112 112),(R (R Z7679 u44 44) u116 116),Z710⟩,⟨(R u36 Z1834 36),Z5209,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u102 Z2795 102),(R Z6655 u44 44),(R u102 Z2795 102),(R u102 Z2795 102)⟩,⟨Z3593,(R Z7147 u44 44),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3866,(R (R Z7260 u44 44) u82 82),(R u1 Z91 1)⟩,⟨Z989,Z4808,(R Z7848 u44 44),Z989⟩,⟨Z2165,Z5436,Z2165,Z2165⟩,⟨(R u127 Z3049 127),Z6814,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4095 u76 76),(R Z7463 u44 44),(R u15 Z302 15)⟩,⟨(R u26 Z1293 26),(R (R Z4949 u22 22) u76 76),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2360,(R Z5859 u112 112),Z2360,Z2360⟩,⟨Z3217,Z6938,Z3217,Z3217⟩⟩,⟨⟨(R u15 Z531 15),(R Z4290 u22 22),(R Z7587 u94 94),(R u15 Z531 15)⟩,⟨(R (R Z1497 u94 94) u95 95),(R Z5087 u22 22),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R (R Z2593 u82 82) u116 116),Z6259,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3433,Z7081,Z3433,Z3433⟩⟩,⟨⟨(R u15 Z741 15),Z4708,(R Z7701 u94 94),(R u15 Z741 15)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5256,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u127 Z2849 127),Z6715,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3656,Z7172,Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z158,(R Z3958 u112 112),(R (R Z7286 u44 44) u82 82),Z158⟩,⟨Z1058,(R Z4879 u112 112),Z1058,Z1058⟩,⟨Z2182,Z5492,Z2182,Z2182⟩,⟨(R Z3095 u44 44),(R (R Z6834 u44 44) u94 94),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z359,(R Z4126 u22 22),(R Z7506 u88 88),Z359⟩,⟨(R u26 Z1311 26),(R Z4989 u76 76),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R Z2397 u112 112),Z5999,(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨(R u63 Z3241 63),Z6976,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4312 u22 22),(R Z7627 u116 116),(R u15 Z620 15)⟩,⟨Z1659,(R Z5134 u112 112),Z1659,Z1659⟩,⟨(R u36 Z2667 36),Z6447,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3489,(R Z7102 u44 44),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z786 79),(R Z4743 u76 76),(R (R Z7731 u94 94) u116 116),(R u79 Z786 79)⟩,⟨(R Z2002 u40 40),Z5304,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R Z2907 u88 88) u116 116),Z6739,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,⟨Z3704,(R (R Z7199 u82 82) u116 116),Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3763,(R (R Z7224 u82 82) u116 116),(R u65 Z25 65)⟩,⟨Z951,(R Z4768 u22 22),Z7768,Z951⟩,⟨Z2112,(R Z5349 u22 22),Z2112,Z2112⟩,⟨Z2977,(R Z6768 u94 94),Z2977,Z2977⟩⟩,⟨⟨(R u65 Z226 65),Z4028,(R Z7359 u116 116),(R u65 Z226 65)⟩,⟨Z1168,(R Z4913 u76 76),Z1168,Z1168⟩,⟨(R (R Z2289 u100 100) u112 112),Z5650,(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,⟨(R u63 Z3140 63),Z6873,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4192 u22 22),(R (R Z7534 u44 44) u88 88),(R u65 Z440 65)⟩,⟨Z1394,(R (R Z5051 u76 76) u112 112),Z1394,Z1394⟩,⟨(R u113 Z2527 113),Z6095,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3292 127),(R (R Z7028 u44 44) u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z689,Z4466,Z7656,Z689⟩,⟨Z1782,Z5192,Z1782,Z1782⟩,⟨(R (R Z2776 u22 22) u38 38),Z6579,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3546,(R (R Z7125 u94 94) u116 116),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3827,(R (R (R Z7243 u44 44) u82 82) u94 94),(R u1 Z42 1)⟩,⟨Z977,(R Z4792 u22 22),(R Z7816 u116 116),Z977⟩,⟨Z2144,(R Z5405 u22 22),Z2144,Z2144⟩,⟨(R Z3016 u90 90),(R Z6797 u88 88),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u102 Z282 102),(R (R Z4060 u22 22) u76 76),Z7426,(R u102 Z282 102)⟩,⟨Z1273,(R (R Z4933 u76 76) u112 112),Z1273,Z1273⟩,⟨Z2342,(R Z5833 u112 112),Z2342,Z2342⟩,⟨Z3196,Z6900,Z3196,Z3196⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4247,(R Z7563 u88 88),(R (R Z506 u76 76) u90 90)⟩,⟨Z1447,Z5071,Z1447,Z1447⟩,⟨(R u49 Z2543 49),(R (R Z6189 u82 82) u94 94),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3372,(R (R Z7050 u82 82) u116 116),Z3372,Z3372⟩⟩,⟨⟨(R Z720 u94 94),Z4652,Z7683,(R Z720 u94 94)⟩,⟨Z1885,(R Z5218 u112 112),Z1885,Z1885⟩,⟨Z2801,Z6671,Z2801,Z2801⟩,⟨Z3613,Z7159,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3875,(R Z7264 u82 82),(R u65 Z116 65)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),Z4812,(R Z7852 u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨Z2170,Z5442,Z2170,Z2170⟩,⟨(R u127 Z3057 127),Z6819,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4104 u76 76),(R (R Z7480 u44 44) u116 116),(R u79 Z328 79)⟩,⟨(R u26 Z1297 26),(R Z4954 u76 76),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R Z2369 u38 38),Z5867,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R Z3226 u94 94),(R Z6949 u88 88),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4298 u22 22) u112 112),Z7596,(R u79 Z556 79)⟩,⟨Z1510,Z5095,Z1510,Z1510⟩,⟨(R u113 Z2632 113),Z6347,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3439,(R Z7085 u88 88),Z3439,Z3439⟩⟩,⟨⟨(R u79 Z746 79),(R Z4720 u112 112),(R (R Z7709 u94 94) u116 116),(R u79 Z746 79)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z5290,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨Z2859,Z6721,Z2859,Z2859⟩,⟨Z3665,(R Z7178 u82 82),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z162,(R Z3975 u76 76),(R (R Z7290 u82 82) u116 116),Z162⟩,⟨Z1072,Z4887,Z1072,Z1072⟩,⟨Z2187,(R Z5503 u112 112),Z2187,Z2187⟩,⟨Z3101,(R Z6838 u94 94),Z3101,Z3101⟩⟩,⟨⟨(R Z377 u40 40),Z4138,(R Z7511 u88 88),(R Z377 u40 40)⟩,⟨Z1362,(R (R Z4998 u76 76) u112 112),Z1362,Z1362⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6019 u116 116),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3249 127),Z6981,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4348,Z7632,(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5172,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2705 49),(R Z6476 u44 44),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3496,(R Z7107 u94 94),Z3496,Z3496⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4747 u76 76) u112 112),Z7739,(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 Z2010 104),(R Z5308 u112 112),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u49 Z2926 49),Z6747,(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3716,(R (R (R Z7204 u82 82) u88 88) u94 94),Z3716,Z3716⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3735,(R (R (R Z7210 u44 44) u82 82) u88 88),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4752 u22 22),Z7755,(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R u104 (R Z2081 u100 100) 104) u112 112),(R Z5314 u22 22),(R (R u104 (R Z2081 u100 100) 104) u112 112),(R (R u104 (R Z2081 u100 100) 104) u112 112)⟩,⟨(R u113 Z2946 113),(R (R Z6753 u82 82) u94 94),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z190 u100 100),Z3982,(R Z7310 u88 88),(R Z190 u100 100)⟩,⟨(R (R (R Z1124 u82 82) u88 88) u94 94),(R Z4898 u112 112),(R (R (R Z1124 u82 82) u88 88) u94 94),(R (R (R Z1124 u82 82) u88 88) u94 94)⟩,⟨Z2217,Z5508,Z2217,Z2217⟩,⟨Z3116,Z6846,Z3116,Z3116⟩⟩,⟨⟨(R u104 Z386 104),Z4168,(R (R Z7520 u88 88) u94 94),(R u104 Z386 104)⟩,⟨Z1370,(R Z5037 u76 76),Z1370,Z1370⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z6047 u88 88),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u127 Z3257 127),(R Z6990 u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4362,(R Z7639 u94 94),(R u79 Z657 79)⟩,⟨Z1712,Z5177,Z1712,Z1712⟩,⟨(R u113 Z2731 113),(R Z6519 u94 94),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3505,(R Z7113 u44 44),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3773,(R Z7230 u82 82),(R u65 Z30 65)⟩,⟨Z965,Z4777,(R Z7789 u44 44),Z965⟩,⟨Z2122,(R Z5360 u22 22),Z2122,Z2122⟩,⟨Z2992,(R Z6779 u88 88),Z2992,Z2992⟩⟩,⟨⟨Z244,Z4044,Z7397,Z244⟩,⟨(R Z1181 u95 95),(R Z4918 u76 76),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),(R Z5698 u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,⟨(R u127 Z3162 127),(R Z6878 u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4225,(R (R Z7541 u44 44) u88 88),(R u65 Z450 65)⟩,⟨Z1403,(R Z5056 u76 76),Z1403,Z1403⟩,⟨(R u113 Z2532 113),(R Z6127 u94 94),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3317,(R Z7035 u116 116),Z3317,Z3317⟩⟩,⟨⟨Z694,Z4496,Z7665,Z694⟩,⟨(R Z1813 u100 100),(R Z5201 u22 22),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u102 Z2782 102),Z6599,(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3572,(R Z7132 u44 44),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3847,(R Z7248 u82 82),(R u65 Z63 65)⟩,⟨Z982,(R Z4797 u22 22),(R Z7840 u116 116),Z982⟩,⟨Z2155,(R Z5411 u22 22),Z2155,Z2155⟩,⟨(R u63 Z3024 63),(R (R Z6803 u88 88) u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u102 Z288 102),(R Z4072 u76 76),Z7445,(R u102 Z288 102)⟩,⟨(R Z1285 u90 90),(R (R Z4939 u22 22) u76 76),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2348,Z5846,Z2348,Z2348⟩,⟨Z3201,(R (R Z6912 u44 44) u82 82),Z3201,Z3201⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4262 u22 22),(R Z7575 u116 116),(R (R Z511 u76 76) u90 90)⟩,⟨Z1471,(R Z5080 u22 22),Z1471,Z1471⟩,⟨(R u49 Z2548 49),(R Z6211 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3392,(R Z7057 u94 94),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z727 15),Z4676,(R Z7691 u94 94),(R u15 Z727 15)⟩,⟨(R u102 Z1899 102),(R Z5243 u112 112),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u63 Z2826 63),(R Z6691 u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3639,(R Z7165 u44 44),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3880,(R (R Z7278 u44 44) u82 82),(R u65 Z128 65)⟩,⟨Z1023,Z4836,Z1023,Z1023⟩,⟨Z2175,Z5453,Z2175,Z2175⟩,⟨Z3073,Z6825,Z3073,Z3073⟩⟩,⟨⟨(R u79 Z341 79),(R Z4114 u76 76),(R Z7493 u88 88),(R u79 Z341 79)⟩,⟨(R u26 Z1302 26),(R Z4963 u76 76),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2381,Z5872,Z2381,Z2381⟩,⟨(R u63 Z3233 63),(R Z6958 u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4303 u22 22),Z7611,(R Z587 u44 44)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5101,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2645 u116 116),(R Z6395 u88 88),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3458,(R Z7093 u88 88),Z3458,Z3458⟩⟩,⟨⟨Z758,Z4732,(R (R (R Z7724 u44 44) u94 94) u116 116),Z758⟩,⟨(R u104 (R u102 Z1966 102) 104),Z5295,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R Z2880 u40 40),Z6729,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3683,(R (R Z7185 u82 82) u116 116),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3747,(R (R Z7214 u82 82) u88 88),(R u1 Z18 1)⟩,⟨Z917,Z4760,(R Z7761 u44 44),Z917⟩,⟨Z2096,(R Z5321 u22 22),Z2096,Z2096⟩,⟨(R u113 Z2955 113),(R (R Z6759 u44 44) u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z194,(R Z3987 u22 22),Z7330,Z194⟩,⟨Z1129,Z4902,Z1129,Z1129⟩,⟨Z2230,(R Z5634 u112 112),Z2230,Z2230⟩,⟨(R Z3121 u116 116),(R Z6853 u116 116),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u104 Z397 104),(R Z4176 u112 112),(R Z7525 u88 88),(R u104 Z397 104)⟩,⟨Z1381,(R Z5041 u76 76),Z1381,Z1381⟩,⟨(R u49 Z2510 49),Z6063,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3265 63),Z6999,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z669,Z4440,Z7643,Z669⟩,⟨(R u102 Z1757 102),Z5185,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u113 Z2739 113),Z6547,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3524,Z7117,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z35,Z3810,(R (R Z7235 u82 82) u116 116),Z35⟩,⟨Z970,Z4781,(R Z7795 u116 116),Z970⟩,⟨Z2133,(R Z5397 u22 22),Z2133,Z2133⟩,⟨Z3003,(R Z6788 u44 44),Z3003,Z3003⟩⟩,⟨⟨(R Z269 u38 38),(R Z4052 u76 76),(R (R Z7406 u44 44) u88 88),(R Z269 u38 38)⟩,⟨Z1201,(R Z4922 u76 76),Z1201,Z1201⟩,⟨Z2304,Z5707,Z2304,Z2304⟩,⟨(R u127 Z3166 127),(R Z6887 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u26 Z471 26),Z4236,(R (R Z7554 u88 88) u116 116),(R u26 Z471 26)⟩,⟨(R u26 Z1410 26),Z5061,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u113 Z2536 113),Z6147,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3322,(R Z7041 u82 82),Z3322,Z3322⟩⟩,⟨⟨Z702,Z4506,(R Z7675 u116 116),Z702⟩,⟨(R u36 Z1821 36),(R Z5205 u22 22),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u102 Z2791 102),(R Z6619 u116 116),(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3579,(R Z7140 u44 44),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3861,(R (R Z7254 u82 82) u116 116),(R u65 Z70 65)⟩,⟨Z986,Z4805,(R Z7845 u44 44),Z986⟩,⟨(R Z2162 u44 44),(R Z5415 u22 22),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u63 Z3036 63),Z6808,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u102 Z293 102),(R Z4092 u76 76),Z7453,(R u102 Z293 102)⟩,⟨(R u26 Z1290 26),(R (R Z4946 u22 22) u76 76),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2354,Z5851,Z2354,Z2354⟩,⟨Z3211,(R Z6927 u44 44),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z518 15),(R Z4284 u22 22),(R Z7584 u94 94),(R u15 Z518 15)⟩,⟨(R (R Z1494 u94 94) u95 95),(R (R Z5084 u22 22) u112 112),(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R u113 Z2572 113),(R Z6227 u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3399,(R Z7071 u94 94),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z734 15),(R Z4696 u112 112),(R Z7695 u94 94),(R u15 Z734 15)⟩,⟨(R u102 Z1906 102),Z5251,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u127 Z2841 127),(R Z6707 u116 116),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3645,Z7169,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z141,Z3885,(R (R Z7283 u44 44) u82 82),Z141⟩,⟨Z1052,(R Z4845 u112 112),Z1052,Z1052⟩,⟨Z2179,Z5488,Z2179,Z2179⟩,⟨(R Z3092 u44 44),(R Z6830 u94 94),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z353,Z4122,(R (R Z7501 u88 88) u94 94),Z353⟩,⟨(R u26 Z1306 26),(R Z4984 u76 76),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨(R u102 Z2392 102),Z5983,(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨(R u63 Z3238 63),Z6970,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4307 u22 22),(R (R Z7624 u44 44) u116 116),(R Z591 u44 44)⟩,⟨(R u96 (R (R Z1655 u94 94) u95 95) 96),Z5124,(R u96 (R (R Z1655 u94 94) u95 95) 96),(R u96 (R (R Z1655 u94 94) u95 95) 96)⟩,⟨(R u36 Z2664 36),(R Z6431 u44 44),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3465,Z7097,Z3465,Z3465⟩⟩,⟨⟨(R u15 Z763 15),(R Z4736 u76 76),(R Z7728 u94 94),(R u15 Z763 15)⟩,⟨Z1977,Z5300,Z1977,Z1977⟩,⟨(R Z2885 u40 40),Z6736,(R Z2885 u40 40),(R Z2885 u40 40)⟩,⟨Z3697,(R (R Z7191 u82 82) u94 94),Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3760,(R Z7218 u82 82),(R u65 Z22 65)⟩,⟨Z948,Z4765,Z7765,Z948⟩,⟨Z2108,(R Z5326 u22 22),Z2108,Z2108⟩,⟨Z2965,(R Z6763 u82 82),Z2965,Z2965⟩⟩,⟨⟨(R u1 Z213 1),Z4000,(R (R Z7348 u44 44) u94 94),(R u1 Z213 1)⟩,⟨Z1154,(R Z4906 u76 76),Z1154,Z1154⟩,⟨Z2240,(R Z5647 u112 112),Z2240,Z2240⟩,⟨(R u63 Z3125 63),Z6861,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4184,(R Z7529 u88 88),(R u1 Z426 1)⟩,⟨(R Z1390 u95 95),(R (R Z5047 u76 76) u112 112),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u49 Z2524 49),(R Z6083 u44 44),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3270 63),(R Z7013 u116 116),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z680,Z4458,(R Z7649 u116 116),Z680⟩,⟨(R u36 Z1771 36),(R Z5189 u112 112),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2753,Z6563,Z2753,Z2753⟩,⟨Z3540,(R Z7122 u94 94),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3817,(R (R Z7239 u82 82) u94 94),(R u1 Z39 1)⟩,⟨Z974,(R Z4786 u22 22),(R Z7811 u44 44),Z974⟩,⟨Z2141,(R Z5401 u22 22),Z2141,Z2141⟩,⟨(R Z3013 u90 90),(R Z6794 u88 88),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R (R Z4057 u22 22) u76 76),Z7415,(R (R Z273 u22 22) u38 38)⟩,⟨(R (R Z1208 u22 22) u32 32),(R Z4930 u76 76),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨Z2321,(R Z5824 u112 112),Z2321,Z2321⟩,⟨Z3191,Z6897,Z3191,Z3191⟩⟩,⟨⟨Z481,Z4244,(R (R Z7560 u44 44) u88 88),Z481⟩,⟨Z1429,Z5068,Z1429,Z1429⟩,⟨(R u113 Z2540 113),Z6167,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3352,(R Z7047 u82 82),Z3352,Z3352⟩⟩,⟨⟨Z715,(R Z4636 u112 112),(R Z7680 u44 44),Z715⟩,⟨(R (R (R u36 Z1843 36) u40 40) u44 44),Z5210,(R (R (R u36 Z1843 36) u40 40) u44 44),(R (R (R u36 Z1843 36) u40 40) u44 44)⟩,⟨(R u102 Z2796 102),Z6659,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3595,Z7150,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3868,(R Z7261 u82 82),(R u1 Z92 1)⟩,⟨Z990,(R Z4809 u112 112),(R Z7849 u116 116),Z990⟩,⟨Z2166,(R Z5439 u112 112),Z2166,Z2166⟩,⟨(R u127 Z3050 127),(R Z6815 u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4096 u76 76),(R Z7465 u116 116),(R u15 Z308 15)⟩,⟨(R u26 Z1294 26),(R (R Z4950 u22 22) u76 76),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2361,(R Z5863 u112 112),Z2361,Z2361⟩,⟨Z3220,(R Z6943 u116 116),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z550 79),(R Z4292 u22 22),Z7588,(R u79 Z550 79)⟩,⟨(R Z1499 u95 95),Z5089,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u49 Z2597 49),Z6263,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3434,(R Z7082 u88 88),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z742 79),(R Z4712 u112 112),(R (R Z7702 u94 94) u116 116),(R u79 Z742 79)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z5257,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u127 Z2850 127),(R Z6717 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3658,(R (R Z7174 u82 82) u88 88),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3966,(R (R Z7287 u82 82) u116 116),(R u36 Z159 36)⟩,⟨Z1063,Z4880,Z1063,Z1063⟩,⟨Z2183,Z5493,Z2183,Z2183⟩,⟨(R Z3096 u44 44),(R Z6835 u94 94),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z365,(R Z4127 u22 22),(R (R Z7507 u44 44) u88 88),Z365⟩,⟨(R u26 Z1314 26),(R Z4990 u76 76),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6007,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3244 63),(R Z6977 u44 44),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4318,Z7628,(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5136,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2669,Z6455,Z2669,Z2669⟩,⟨Z3491,(R Z7104 u116 116),Z3491,Z3491⟩⟩,⟨⟨(R u96 (R u79 Z787 79) 96),(R Z4744 u76 76),(R Z7732 u94 94),(R u96 (R u79 Z787 79) 96)⟩,⟨(R u104 Z2004 104),Z5305,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2912,(R Z6743 u44 44),Z2912,Z2912⟩,⟨Z3706,(R Z7200 u82 82),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3764,(R Z7225 u82 82),(R u65 Z26 65)⟩,⟨Z952,Z4769,(R Z7771 u44 44),Z952⟩,⟨Z2113,(R Z5350 u22 22),Z2113,Z2113⟩,⟨(R u26 Z2978 26),(R Z6774 u44 44),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u65 Z232 65),Z4032,(R Z7374 u116 116),(R u65 Z232 65)⟩,⟨(R (R Z1176 u88 88) u95 95),(R Z4914 u76 76),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),Z5651,(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,⟨(R u127 Z3151 127),(R Z6874 u44 44),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4194,(R Z7535 u88 88),(R u65 Z441 65)⟩,⟨(R u26 Z1396 26),(R (R Z5052 u76 76) u112 112),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u113 Z2528 113),Z6099,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 (R u96 Z3294 96) 127),(R Z7030 u44 44),(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨Z690,Z4468,(R Z7657 u116 116),Z690⟩,⟨Z1791,(R Z5193 u22 22),Z1791,Z1791⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6583 u44 44),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3547,(R Z7126 u94 94),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3829,(R (R Z7244 u82 82) u94 94),(R u1 Z43 1)⟩,⟨Z978,(R Z4793 u22 22),Z7817,Z978⟩,⟨Z2145,(R Z5407 u22 22),Z2145,Z2145⟩,⟨(R Z3017 u90 90),(R Z6798 u88 88),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u102 Z283 102),(R Z4062 u76 76),(R Z7429 u44 44),(R u102 Z283 102)⟩,⟨Z1274,(R Z4934 u76 76),Z1274,Z1274⟩,⟨Z2343,(R Z5834 u112 112),Z2343,Z2343⟩,⟨Z3197,(R Z6901 u82 82),Z3197,Z3197⟩⟩,⟨⟨(R Z507 u76 76),Z4250,(R (R Z7564 u88 88) u116 116),(R Z507 u76 76)⟩,⟨Z1452,Z5072,Z1452,Z1452⟩,⟨(R u49 Z2544 49),(R (R Z6191 u82 82) u94 94),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3375,(R Z7051 u82 82),Z3375,Z3375⟩⟩,⟨⟨(R Z721 u94 94),Z4656,Z7684,(R Z721 u94 94)⟩,⟨(R Z1892 u38 38),Z5219,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2806,(R Z6675 u44 44),Z2806,Z2806⟩,⟨Z3620,Z7161,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3876,(R (R Z7267 u44 44) u82 82),(R u65 Z117 65)⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),Z4826,(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨Z2171,Z5447,Z2171,Z2171⟩,⟨(R u127 Z3061 127),Z6820,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4106 u76 76) u112 112),(R Z7486 u116 116),(R u79 Z331 79)⟩,⟨(R u26 Z1298 26),(R Z4958 u76 76),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R Z2370 u38 38),Z5868,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R Z3227 u94 94),(R Z6950 u88 88),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4299 u22 22) u112 112),(R Z7600 u44 44),(R u79 Z557 79)⟩,⟨(R u26 Z1519 26),Z5096,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2633 113),(R Z6355 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3451,(R Z7086 u88 88),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z747 79),Z4722,(R Z7711 u94 94),(R u79 Z747 79)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z5291,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨Z2863,Z6722,Z2863,Z2863⟩,⟨Z3666,(R Z7179 u82 82),Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z173,(R Z3976 u76 76),(R (R Z7291 u82 82) u116 116),Z173⟩,⟨Z1074,Z4888,Z1074,Z1074⟩,⟨Z2188,(R Z5504 u112 112),Z2188,Z2188⟩,⟨Z3107,Z6842,Z3107,Z3107⟩⟩,⟨⟨(R Z378 u40 40),Z4140,(R (R Z7512 u88 88) u94 94),(R Z378 u40 40)⟩,⟨Z1363,(R Z5000 u76 76),Z1363,Z1363⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6023,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3250 127),(R Z6982 u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4350,(R Z7633 u94 94),(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5173,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2706 49),(R Z6483 u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3498,Z7108,Z3498,Z3498⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4748 u76 76),Z7740,(R u49 (R u1 Z827 1) 49)⟩,⟨Z2029,(R Z5309 u112 112),Z2029,Z2029⟩,⟨(R u49 Z2929 49),(R Z6748 u82 82),(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3718,(R (R Z7205 u82 82) u88 88),Z3718,Z3718⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36147 ok36147)
