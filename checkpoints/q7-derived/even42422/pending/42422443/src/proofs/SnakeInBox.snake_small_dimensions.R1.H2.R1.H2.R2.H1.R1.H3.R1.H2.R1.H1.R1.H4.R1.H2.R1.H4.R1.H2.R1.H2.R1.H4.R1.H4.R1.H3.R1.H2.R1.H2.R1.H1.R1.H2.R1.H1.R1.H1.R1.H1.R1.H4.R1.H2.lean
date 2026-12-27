import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s30560 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342685) (lf 1098997070428012626) (lf 90117)) (node (lf 88859811120682653817520134) (lf 8855392004271011168284) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8634058124478159274122) (lf 134155384815628) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7718199347) (lf 1098979471933243404) (lf 7718199347) (lf 7718199347))) (node (node (lf 756683911430455428) (lf 13087604776) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 33538124849165) (lf 113261241024556) (lf 33538124849165) (lf 33538124849165)) (node (lf 121510599237781) (lf 882803389875388466) (lf 121510599237781) (lf 121510599237781)) (node (lf 1153058410315284664) (lf 891794097059708948) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 46731190509573) (lf 6346436645261274316816) (lf 46731190509573) (lf 46731190509573)) (node (lf 35737953558569) (lf 116562057658446) (lf 35737953558569) (lf 35737953558569)) (node (lf 12839366271999406669852) (lf 115455969452114) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2105473) (lf 115455969345572) (lf 2105473) (lf 2105473))) (node (node (lf 85837127663780156267462668) (lf 13825064984) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1135011022429847708) (lf 9298239993616737894484) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 7047274535) (lf 7453331357280361742344) (lf 7047274535) (lf 7047274535)) (node (lf 3260711) (lf 990893080339775544) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1335431) (lf 3178861) (lf 1335431) (lf 1335431)) (node (lf 7046766631) (lf 6862963506918730334248) (lf 7046766631) (lf 7046766631)) (node (lf 1695889) (lf 81371108990996) (lf 1695889) (lf 1695889)) (node (lf 13724936103172250681444) (lf 1098993765584617484) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 15944059559947) (lf 107213927219244) (lf 15944059559947) (lf 15944059559947)) (node (lf 15973269646) (lf 9297978762848117375020) (lf 15973269646) (lf 15973269646)) (node (lf 12618104422856248672278) (lf 882808887433527356) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16846119099) (lf 1098959680724369428) (lf 16846119099) (lf 16846119099))) (node (node (lf 1677910035) (lf 105562780467216) (lf 1677910035) (lf 1677910035)) (node (lf 136352328261814) (lf 138553095848026) (lf 136352328261814) (lf 136352328261814)) (node (lf 778319) (lf 134155384815720) (lf 778319) (lf 778319)) (node (lf 17248952513) (lf 882796793409601574) (lf 17248952513) (lf 17248952513))) (node (node (lf 270351) (lf 1116994970222805016) (lf 270351) (lf 270351)) (node (lf 565315) (lf 14967046207) (lf 565315) (lf 565315)) (node (lf 8121032745) (lf 9002902895471056437256) (lf 8121032745) (lf 8121032745)) (node (lf 3424567) (lf 945859283089244220) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630683653) (lf 3473785) (lf 4630683653) (lf 4630683653)) (node (lf 12349415590) (lf 131952670539816) (lf 12349415590) (lf 12349415590)) (node (lf 118211795902611) (lf 122609640030244) (lf 118211795902611) (lf 118211795902611)) (node (lf 2023543) (lf 81370840072212) (lf 2023543) (lf 2023543))) (node (node (lf 13892722831) (lf 14631329882) (lf 13892722831) (lf 13892722831)) (node (lf 11216124835160998084624) (lf 9298122878036193493036) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 136354006221012) (lf 107759388057668) (lf 136354006221012) (lf 136354006221012)) (node (lf 139105067049149) (lf 882806686598234148) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 10330428900450345598996) (lf 981863890047156240) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 138001394393259) (lf 9298023804341949300790) (lf 138001394393259) (lf 138001394393259)) (node (lf 1892581) (lf 7231790284410349322248) (lf 1892581) (lf 1892581)) (node (lf 3260685) (lf 972885283597484082) (lf 3260685) (lf 3260685))) (node (node (lf 1826967) (lf 138546787385368) (lf 1826967) (lf 1826967)) (node (lf 5839118407) (lf 1004418174752014344) (lf 5839118407) (lf 5839118407)) (node (lf 110016824881924623630630956) (lf 828743699054886924) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3227973) (lf 972892981386952772) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11208351879) (lf 9664225296) (lf 11208351879) (lf 11208351879)) (node (lf 129205167022219) (lf 8855301938875533361192) (lf 129205167022219) (lf 129205167022219)) (node (lf 64327135158293) (lf 909818390569893926) (lf 64327135158293) (lf 64327135158293)) (node (lf 2039929) (lf 9002839851673342902292) (lf 2039929) (lf 2039929))) (node (node (lf 5570453523) (lf 1117012562409111587) (lf 5570453523) (lf 5570453523)) (node (lf 93696104730989123407855638) (lf 138550679928886) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8191345281055680184474) (lf 945866978798223434) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1007711) (lf 891820483057057828) (lf 1007711) (lf 1007711))) (node (node (lf 14698111115) (lf 1080956277062172696) (lf 14698111115) (lf 14698111115)) (node (lf 68723839311901) (lf 9298239982621621616704) (lf 68723839311901) (lf 68723839311901)) (node (lf 7315726437) (lf 1098953083654012936) (lf 7315726437) (lf 7315726437)) (node (lf 3490077) (lf 972886383511781432) (lf 3490077) (lf 3490077))) (node (node (lf 12953329809) (lf 105563585773596) (lf 12953329809) (lf 12953329809)) (node (lf 4765294601) (lf 107758515421196) (lf 4765294601) (lf 4765294601)) (node (lf 1974385) (lf 6979616780) (lf 1974385) (lf 1974385)) (node (lf 3490127) (lf 118760544206918) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 90119) (lf 3440993) (lf 120960775422044) (lf 90119)) (node (lf 100616656707719) (lf 963856088607408156) (lf 100616656707719) (lf 100616656707719)) (node (lf 14765605060) (lf 1004396185324437524) (lf 14765605060) (lf 14765605060)) (node (lf 16443662515) (lf 103361341259788) (lf 16443662515) (lf 16443662515))) (node (node (lf 92368641532038) (lf 11543085091) (lf 92368641532038) (lf 92368641532038)) (node (lf 12617883818) (lf 11543511084) (lf 12617883818) (lf 12617883818)) (node (lf 134705007206597) (lf 118759201955890) (lf 134705007206597) (lf 134705007206597)) (node (lf 1153058410180837560) (lf 972892978165727252) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 10182981044251920580612) (lf 8855193839290336739344) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 66524279136297) (lf 117661971955796) (lf 66524279136297) (lf 66524279136297)) (node (lf 121510733455517) (lf 14967046248) (lf 121510733455517) (lf 121510733455517)) (node (lf 8658067521) (lf 14496399396) (lf 8658067521) (lf 8658067521))) (node (node (lf 121508719730843) (lf 786456) (lf 121508719730843) (lf 121508719730843)) (node (lf 516151) (lf 9298239994716249522262) (lf 516151) (lf 516151)) (node (lf 16577781959) (lf 846751503716155400) (lf 16577781959) (lf 16577781959)) (node (lf 3260715) (lf 1098979471933669432) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1597579) (lf 3342701) (lf 1597579) (lf 1597579)) (node (lf 3825541157) (lf 8043555127638289121320) (lf 3825541157) (lf 3825541157)) (node (lf 50033618231379) (lf 122606955348004) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104933028083) (lf 134154915053580) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 9887580933094851559428) (lf 13087719478) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 7583670313) (lf 7600923344060025405484) (lf 7583670313) (lf 7583670313)) (node (lf 119311441748119) (lf 891820484734795844) (lf 119311441748119) (lf 119311441748119)) (node (lf 68727732084829) (lf 909818389160312868) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 5838659603) (lf 9664462864) (lf 5838659603) (lf 5838659603)) (node (lf 1531963) (lf 136355548954736) (lf 1531963) (lf 1531963)) (node (lf 1585337444088922204) (lf 765686706262343688) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 3219847) (lf 118758396723238) (lf 3219847) (lf 3219847))) (node (node (lf 778267) (lf 1116998268757737496) (lf 778267) (lf 778267)) (node (lf 1614019) (lf 122604673400840) (lf 1614019) (lf 1614019)) (node (lf 7315742763) (lf 8117513223126915891208) (lf 7315742763) (lf 7315742763)) (node (lf 3359035) (lf 1098997068951617596) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221666949) (lf 3219847) (lf 13221666949) (lf 13221666949)) (node (lf 12349415560) (lf 7822239234749645635624) (lf 12349415560) (lf 12349415560)) (node (lf 133605092909203) (lf 122610311200804) (lf 133605092909203) (lf 133605092909203)) (node (lf 8121147447) (lf 6936723450620822208532) (lf 8121147447) (lf 8121147447))) (node (node (lf 1187857) (lf 16107724912) (lf 1187857) (lf 1187857)) (node (lf 11289920813158002606098) (lf 1080958476085887020) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1794139) (lf 909835982755938374) (lf 1794139) (lf 1794139)) (node (lf 139104664395965) (lf 118759604289572) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1269787) (lf 864776894657298456) (lf 1269787) (lf 1269787)) (node (lf 1126003273486450858) (lf 1080963973644025910) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1876131) (lf 666607518621007880) (lf 1876131) (lf 1876131)) (node (lf 3178773) (lf 7231970454783723536440) (lf 3178773) (lf 3178773))) (node (node (lf 2214830105) (lf 756690505747988508) (lf 2214830105) (lf 2214830105)) (node (lf 5839052807) (lf 122604674154504) (lf 5839052807) (lf 5839052807)) (node (lf 13429788193594314358828) (lf 118757188075532) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3162439) (lf 990910678431400004) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13356032135) (lf 548888) (lf 13356032135) (lf 13356032135)) (node (lf 4094009387) (lf 963862685677174824) (lf 4094009387) (lf 4094009387)) (node (lf 64327135043605) (lf 1004423674323501094) (lf 64327135043605) (lf 64327135043605)) (node (lf 13872528070710259515448) (lf 7748479269057321205780) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14161191059) (lf 702640708586242064) (lf 14161191059) (lf 14161191059)) (node (lf 101717107957911) (lf 12483035194) (lf 101717107957911) (lf 101717107957911)) (node (lf 1810525) (lf 990902975072010314) (lf 1810525) (lf 1810525)) (node (lf 115457138689183988937637950) (lf 107759387836452) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 15944730714125) (lf 819749693805658136) (lf 15944730714125) (lf 15944730714125)) (node (lf 139101174472891) (lf 963883576398102606) (lf 139101174472891) (lf 139101174472891)) (node (lf 7852630117) (lf 765686710423339016) (lf 7852630117) (lf 7852630117)) (node (lf 3440927) (lf 8117477220718175928376) (lf 3440927) (lf 3440927))) (node (node (lf 417827) (lf 10469769244) (lf 417827) (lf 417827)) (node (lf 180326886834184) (lf 111057050353676) (lf 180326886834184) (lf 180326886834184)) (node (lf 70926084186217) (lf 91266713174028) (lf 70926084186217) (lf 70926084186217)) (node (lf 3293523) (lf 108858899759174) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539297) (lf 134154915053672) (lf 77978150488493595035746308)) (node (lf 8486322021408760414342) (lf 9298140883638609985564) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12322920488879339913230) (lf 909808494965243924) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16846315699) (lf 107759387836428) (lf 16846315699) (lf 16846315699))) (node (node (lf 5033271307) (lf 878304193461829676) (lf 5033271307) (lf 5033271307)) (node (lf 12617883818) (lf 6863008545114027376684) (lf 12617883818) (lf 12617883818)) (node (lf 9003002018649834406084) (lf 1099000916571226162) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8389615675) (lf 990910675210174484) (lf 8389615675) (lf 8389615675))) (node (node (lf 117108525670533) (lf 6862963493724590800912) (lf 117108525670533) (lf 117108525670533)) (node (lf 66524816023577) (lf 138552693194836) (lf 66524816023577) (lf 66524816023577)) (node (lf 14832803997) (lf 120953259155548) (lf 14832803997) (lf 14832803997)) (node (lf 8657969249) (lf 7248609316) (lf 8657969249) (lf 8657969249))) (node (node (lf 121508719730837) (lf 837769590141796376) (lf 121508719730837) (lf 121508719730837)) (node (lf 106115557171361) (lf 9298239996915272777818) (lf 106115557171361) (lf 106115557171361)) (node (lf 7584161895) (lf 972885280778911752) (lf 7584161895) (lf 7584161895)) (node (lf 3211569) (lf 972886383780216892) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1089541) (lf 3482023) (lf 1089541) (lf 1089541)) (node (lf 57728185999397) (lf 9297933724652820332584) (lf 57728185999397) (lf 57728185999397)) (node (lf 50033618214931) (lf 122608163455012) (lf 50033618214931) (lf 50033618214931)) (node (lf 139104933028053) (lf 7248609292) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 9887652997286160605188) (lf 12885450816) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 4362412049) (lf 9150449846254446313516) (lf 4362412049) (lf 4362412049)) (node (lf 9076798002144061571270) (lf 945863680263340100) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 68727329235005) (lf 91266713174052) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12282159239) (lf 7084369458605781860368) (lf 12282159239) (lf 12282159239)) (node (lf 94905178124558541550665770) (lf 8855274924974350483510) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1585337444088922144) (lf 891787497707765768) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3285391) (lf 846770195413827626) (lf 3285391) (lf 3285391))) (node (node (lf 1319067) (lf 1135020364117164056) (lf 1319067) (lf 1319067)) (node (lf 1613893) (lf 1004393985495842824) (lf 1613893) (lf 1613893)) (node (lf 16846250187) (lf 118756383490056) (lf 16846250187) (lf 16846250187)) (node (lf 3522875) (lf 1098981670956892220) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2617368583) (lf 3473789) (lf 2617368583) (lf 2617368583)) (node (lf 12550774955) (lf 7084387486198430908456) (lf 12550774955) (lf 12550774955)) (node (lf 8929206032956583854226) (lf 14966161444) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16712130791) (lf 7231952420594004721684) (lf 16712130791) (lf 16712130791))) (node (node (lf 10035172900632860393480) (lf 16644595832) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1089973376620322978) (lf 9298239971626505338924) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 104576584825607806998102042) (lf 122610043633734) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1153060609606779068) (lf 1098979471933243428) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 6107389979) (lf 1134992876326060056) (lf 6107389979) (lf 6107389979)) (node (lf 1548349) (lf 954865382027067450) (lf 1548349) (lf 1548349)) (node (lf 1892515) (lf 828737101985251336) (lf 1892515) (lf 1892515)) (node (lf 3375385) (lf 7305793459875714990136) (lf 3375385) (lf 3375385))) (node (node (lf 2214797329) (lf 6715389547731715719196) (lf 2214797329) (lf 2214797329)) (node (lf 127008023109831) (lf 1099000913752653832) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175194347) (lf 1098959680723648524) (lf 16175194347) (lf 16175194347)) (node (lf 3162443) (lf 990899677141106756) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13745036271621) (lf 954870333855924252) (lf 13745036271621) (lf 13745036271621)) (node (lf 59926403964965) (lf 1080956277062631464) (lf 59926403964965) (lf 59926403964965)) (node (lf 119311307530389) (lf 1099000915765919782) (lf 119311307530389) (lf 119311307530389)) (node (lf 136905775554777) (lf 846758101054357524) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 14161240211) (lf 819734300642705424) (lf 14161240211) (lf 14161240211)) (node (lf 100617327796375) (lf 113262583201856) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725718605909) (lf 111057922941002) (lf 68725718605909) (lf 68725718605909)) (node (lf 2105567) (lf 108858631045156) (lf 2105567) (lf 2105567))) (node (node (lf 33537050976269) (lf 963864884028997656) (lf 33537050976269) (lf 33537050976269)) (node (lf 106115557073053) (lf 963886874932985940) (lf 106115557073053) (lf 106115557073053)) (node (lf 7852564517) (lf 7305739390291907379208) (lf 7852564517) (lf 7852564517)) (node (lf 3195173) (lf 945857083797553208) (lf 3195173) (lf 3195173))) (node (node (lf 10773096719422698307588) (lf 8043600157037493141532) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 12175328519692063694914) (lf 14967046156) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 17181843694) (lf 93465468026892) (lf 17181843694) (lf 17181843694)) (node (lf 3359067) (lf 118760812642378) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1335429) (lf 3309923) (lf 134148204101736) (lf 1335429)) (node (lf 22542605918217) (lf 9298239962830412316700) (lf 22542605918217) (lf 22542605918217)) (node (lf 13893165199) (lf 122610043224084) (lf 13893165199) (lf 13893165199)) (node (lf 68727597867123) (lf 108858899480588) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 11476885643) (lf 954870334929666092) (lf 11476885643) (lf 11476885643)) (node (lf 16040386703) (lf 7896026213243641315372) (lf 16040386703) (lf 16040386703)) (node (lf 9003002017000365523092) (lf 1004418177973239864) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16980599003) (lf 990873288862040084) (lf 16980599003) (lf 16980599003))) (node (node (lf 116558232961156) (lf 9150359758868735950864) (lf 116558232961156) (lf 116558232961156)) (node (lf 136902151184567) (lf 138552827412566) (lf 136902151184567) (lf 136902151184567)) (node (lf 1826911) (lf 1099000919389798492) (lf 1826911) (lf 1826911)) (node (lf 17249050865) (lf 828753597881057318) (lf 17249050865) (lf 17249050865))) (node (node (lf 990895282651873428) (lf 1080963973643681816) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1153027620096901280) (lf 9298276037806919712880) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 8121032805) (lf 9002893888271801679880) (lf 8121032805) (lf 8121032805)) (node (lf 3195187) (lf 909830485801779260) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1409392645) (lf 3252619) (lf 1409392645) (lf 1409392645)) (node (lf 7046766601) (lf 116559507521576) (lf 7046766601) (lf 7046766601)) (node (lf 102158438020455122562727954) (lf 122608834625572) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1135043461982863572) (lf 882786895388770324) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 5301723143) (lf 14227767363) (lf 5301723143) (lf 5301723143)) (node (lf 1369129474045837328) (lf 8855392013067104190508) (lf 1369129474045837328) (lf 1369129474045837328)) (node (lf 9076798001593970114710) (lf 990899676537126980) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852675792889672121417788) (lf 93465468026916) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 31337759301653) (lf 9150449830861283524624) (lf 31337759301653) (lf 31337759301653)) (node (lf 103916399648939) (lf 7896071254737473241142) (lf 103916399648939) (lf 103916399648939)) (node (lf 876647) (lf 74774038544392) (lf 876647) (lf 876647)) (node (lf 3260681) (lf 118758665191466) (lf 3260681) (lf 3260681))) (node (node (lf 1269911) (lf 119853210615832) (lf 1269911) (lf 1269911)) (node (lf 14295801989) (lf 1004411577682149384) (lf 14295801989) (lf 14295801989)) (node (lf 68727060930667) (lf 74774039298056) (lf 68727060930667) (lf 68727060930667)) (node (lf 3522881) (lf 891820485607211076) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9597689991) (lf 3441023) (lf 9597689991) (lf 9597689991)) (node (lf 129205167038635) (lf 7822284270745919422504) (lf 129205167038635) (lf 129205167038635)) (node (lf 64327672045651) (lf 1004403883113906214) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577880247) (lf 972878684514353172) (lf 16577880247) (lf 16577880247))) (node (node (lf 1204243) (lf 981901280086278228) (lf 1204243) (lf 1204243)) (node (lf 31339772796967) (lf 116560447045686) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003407855819) (lf 108858899685446) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056887) (lf 990895278289027108) (lf 1056887) (lf 1056887))) (node (node (lf 14698127515) (lf 864783491727163416) (lf 14698127515) (lf 14698127515)) (node (lf 33539064438813) (lf 9150548936441364922432) (lf 33539064438813) (lf 33539064438813)) (node (lf 1990851) (lf 118756382900232) (lf 1990851) (lf 1990851)) (node (lf 3490073) (lf 8117450199120411656248) (lf 3490073) (lf 3490073))) (node (node (lf 6509830161) (lf 8855211860285916020764) (lf 6509830161) (lf 6509830161)) (node (lf 1035941177349128326) (lf 14965571596) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1958123) (lf 103358119837708) (lf 1958123) (lf 1958123)) (node (lf 3342667) (lf 972888583474593862) (lf 3342667) (lf 3342667)))) (node (node (node (lf 2751668233) (lf 774711505823563816) (lf 2751668233) (lf 2751668233)) (node (lf 7315234853) (lf 9298275998224501112872) (lf 7315234853) (lf 7315234853)) (node (lf 117112149942421) (lf 1004423674591936554) (lf 117112149942421) (lf 117112149942421)) (node (lf 141303956283577) (lf 8117450179329202356244) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 15944596496403) (lf 6346382602065745772560) (lf 15944596496403) (lf 15944596496403)) (node (lf 1107986675685277846) (lf 12885688384) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 53332555767837) (lf 122610043732050) (lf 53332555767837) (lf 53332555767837)) (node (lf 2023663) (lf 111057922768932) (lf 2023663) (lf 2023663))) (node (node (lf 85835946946058649289785356) (lf 1135001672419213336) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 864795044787617948) (lf 9298140914424935563348) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1892455) (lf 828737105206640648) (lf 1892455) (lf 1892455)) (node (lf 3326245) (lf 118759604682808) (lf 3326245) (lf 3326245))) (node (node (lf 10773348923200854310916) (lf 8043708243428550230044) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14698537163) (lf 14966128652) (lf 14698537163) (lf 14698537163)) (node (lf 7986896979) (lf 118759604289548) (lf 7986896979) (lf 7986896979)) (node (lf 3178845) (lf 1098989367538286666) (lf 3178845) (lf 3178845)))))) (node (node (node (node (node (lf 155653) (lf 3318163) (lf 990907373722501202) (lf 155653)) (node (lf 12282306727) (lf 9150539909450900865052) (lf 12282306727) (lf 12282306727)) (node (lf 1663173) (lf 81370236092436) (lf 1663173) (lf 1663173)) (node (lf 16577896691) (lf 118759872757772) (lf 16577896691) (lf 16577896691))) (node (node (lf 79174032212100) (lf 878304193193394216) (lf 79174032212100) (lf 79174032212100)) (node (lf 59927477723173) (lf 116559775957036) (lf 59927477723173) (lf 59927477723173)) (node (lf 134704738771141) (lf 1004410480989077554) (lf 134704738771141) (lf 134704738771141)) (node (lf 9445854497302812229816) (lf 891794097328144404) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10182728842672787832836) (lf 92368640737296) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 35737953558553) (lf 13825212494) (lf 35737953558553) (lf 35737953558553)) (node (lf 12839492374438441861148) (lf 1099000918718709842) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 8658067577) (lf 1098993765584617508) (lf 8658067577) (lf 8658067577))) (node (node (lf 85837127663781805736230924) (lf 14227767320) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1135012671898615964) (lf 9298276022413756923988) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 6912794663) (lf 7748479262460251439112) (lf 6912794663) (lf 6912794663)) (node (lf 3309863) (lf 9003002001051137835064) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597575) (lf 3244397) (lf 1597575) (lf 1597575)) (node (lf 31338833174537) (lf 7084324435803647606824) (lf 31338833174537) (lf 31338833174537)) (node (lf 1974417) (lf 122605479493652) (lf 1974417) (lf 1974417)) (node (lf 13724918087124272316500) (lf 120960775323660) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 15944059559941) (lf 1135014320024813612) (lf 15944059559941) (lf 15944059559941)) (node (lf 130853293572238) (lf 7084387488397454164012) (lf 130853293572238) (lf 130853293572238)) (node (lf 12618104422856248573974) (lf 909830485197799484) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 9298289549712696230074) (lf 828753594659684388) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1677910023) (lf 116557896908816) (lf 1677910023) (lf 1677910023)) (node (lf 136351858475176) (lf 16107044960) (lf 136351858475176) (lf 136351858475176)) (node (lf 1827035) (lf 134148204101727) (lf 1827035) (lf 1827035)) (node (lf 1157563659344281792) (lf 9002893904764476096550) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 778273) (lf 963875879145439256) (lf 778273) (lf 778273)) (node (lf 581699) (lf 122610311200831) (lf 581699) (lf 581699)) (node (lf 108807751488355205487820840) (lf 972888579313844232) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3506487) (lf 990910677894529084) (lf 3506487) (lf 3506487)))) (node (node (node (lf 4630814725) (lf 3506553) (lf 4630814725) (lf 4630814725)) (node (lf 11342758024) (lf 136350717116456) (lf 11342758024) (lf 11342758024)) (node (lf 133605361361107) (lf 14496292900) (lf 133605361361107) (lf 133605361361107)) (node (lf 8121147507) (lf 81371108507668) (lf 8121147507) (lf 8121147507))) (node (node (lf 1171595) (lf 786467) (lf 1171595) (lf 1171595)) (node (lf 1466419) (lf 981879283209945132) (lf 1466419) (lf 1466419)) (node (lf 136354006221012) (lf 122608700719172) (lf 136354006221012) (lf 136354006221012)) (node (lf 141304224719069) (lf 891813885987192868) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10330428896601853558792) (lf 9150666003643397701648) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 102816351084699) (lf 927841585239539766) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925349) (lf 7305577260705321746440) (lf 1925349) (lf 1925349)) (node (lf 3293453) (lf 882803390479368242) (lf 3293453) (lf 3293453))) (node (node (lf 1826959) (lf 6346436651858344083484) (lf 1826959) (lf 1826959)) (node (lf 6912860231) (lf 122610043125768) (lf 6912860231) (lf 6912860231)) (node (lf 13429734148749317144620) (lf 846758097832804364) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3260741) (lf 8117513256112264724548) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13355835527) (lf 13087408144) (lf 13355835527) (lf 13355835527)) (node (lf 8633913990596238000266) (lf 9150449844055423057960) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 64327672045637) (lf 1004413778718703654) (lf 64327672045637) (lf 64327672045637)) (node (lf 70926621122665) (lf 7231970434992514236436) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10134659219) (lf 131954482479200) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407757334) (lf 105565599039546) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956933029675162) (lf 1004418179181199434) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 974959) (lf 118760409694244) (lf 974959) (lf 974959))) (node (node (lf 14698373275) (lf 1116985074618007576) (lf 14698373275) (lf 14698373275)) (node (lf 68723570745373) (lf 8043735292514105196622) (lf 68723570745373) (lf 68723570745373)) (node (lf 7852597349) (lf 6789149491433807593480) (lf 7852597349) (lf 7852597349)) (node (lf 3522845) (lf 891813888269008952) (lf 3522845) (lf 3522845))) (node (node (lf 303139) (lf 116558702215196) (lf 303139) (lf 303139)) (node (lf 7047012361) (lf 122608700391436) (lf 7047012361) (lf 7047012361)) (node (lf 62129856946281) (lf 7248052236) (lf 62129856946281) (lf 62129856946281)) (node (lf 3162451) (lf 118760544239686) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 155655) (lf 3473761) (lf 120960775454812) (lf 155655)) (node (lf 127005875314855) (lf 981870487116922908) (lf 127005875314855) (lf 127005875314855)) (node (lf 1695823) (lf 882786897200971796) (lf 1695823) (lf 1695823)) (node (lf 16577880275) (lf 891820483057057804) (lf 16577880275) (lf 16577880275))) (node (node (lf 92368641532036) (lf 11543273516) (lf 92368641532036) (lf 92368641532036)) (node (lf 12617883818) (lf 131952938975276) (lf 12617883818) (lf 12617883818)) (node (lf 121510330671253) (lf 122610043469874) (lf 121510330671253) (lf 121510330671253)) (node (lf 8389615731) (lf 8117513229723985657876) (lf 8389615731) (lf 8389615731))) (node (node (lf 10182981046450943836164) (lf 9150341744470226436112) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 66524279136281) (lf 119860995244116) (lf 66524279136281) (lf 66524279136281)) (node (lf 16980353243) (lf 14496399455) (lf 16980353243) (lf 16980353243)) (node (lf 8658034801) (lf 120953259130916) (lf 8658034801) (lf 8658034801))) (node (node (lf 103914654638229) (lf 16107044888) (lf 103914654638229) (lf 103914654638229)) (node (lf 1581121) (lf 1080983764853325914) (lf 1581121) (lf 1581121)) (node (lf 16577781927) (lf 846751503984590856) (lf 16577781927) (lf 16577781927)) (node (lf 3309867) (lf 7305793462074738245692) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1335443) (lf 3285391) (lf 1335443) (lf 1335443)) (node (lf 2751766537) (lf 774711501327269928) (lf 2751766537) (lf 2751766537)) (node (lf 63227757764691) (lf 122607492284452) (lf 63227757764691) (lf 63227757764691)) (node (lf 136905641320661) (lf 120953259130892) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 9887652990688889487364) (lf 13087752250) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 4362444817) (lf 7896071249239915102252) (lf 4362444817) (lf 4362444817)) (node (lf 135804250415303) (lf 1004411581708681284) (lf 135804250415303) (lf 135804250415303)) (node (lf 70926889558109) (lf 118758396182564) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 5838921751) (lf 131951059927056) (lf 5838921751) (lf 5838921751)) (node (lf 33539064487979) (lf 138554572243056) (lf 33539064487979) (lf 33539064487979)) (node (lf 1585320401457348640) (lf 828737101985054728) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3227907) (lf 91266713714726) (lf 3227907) (lf 3227907))) (node (node (lf 188431) (lf 1135012667535654936) (lf 188431) (lf 188431)) (node (lf 1630403) (lf 1004384089891045384) (lf 1630403) (lf 1630403)) (node (lf 7181262891) (lf 9002956938666584981512) (lf 7181262891) (lf 7181262891)) (node (lf 3391803) (lf 990895279094595644) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1105927) (lf 3375485) (lf 1105927) (lf 1105927)) (node (lf 1400875) (lf 819747497601056808) (lf 1400875) (lf 1400875)) (node (lf 8929206034056162730178) (lf 6980100132) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 7986798647) (lf 7231871355800711905300) (lf 7986798647) (lf 7986798647))) (node (node (lf 1140973581) (lf 16643981347) (lf 1140973581) (lf 1140973581)) (node (lf 11289920815357025861650) (lf 1116987273641721900) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 51133398278219) (lf 1004413780866187334) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153060609606975708) (lf 990893079265738788) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1946378259) (lf 981870486713761816) (lf 1946378259) (lf 1946378259)) (node (lf 1126003273486450842) (lf 1116992771199860790) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1925351) (lf 666607518889443336) (lf 1925351) (lf 1925351)) (node (lf 3277077) (lf 7305757431078695960632) (lf 3277077) (lf 3277077))) (node (node (lf 2214830097) (lf 8855193845887406506012) (lf 2214830097) (lf 2214830097)) (node (lf 47834057990151) (lf 74774039224328) (lf 47834057990151) (lf 47834057990151)) (node (lf 1957999) (lf 990873288056143884) (lf 1957999) (lf 1957999)) (node (lf 3293511) (lf 118760409989188) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1122313) (lf 1597464) (lf 1122313) (lf 1122313)) (node (lf 3020251149) (lf 8855401018067335692328) (lf 3020251149) (lf 3020251149)) (node (lf 121510599237843) (lf 122606687420454) (lf 121510599237843) (lf 121510599237843)) (node (lf 13872496543863466164280) (lf 972880883537641492) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12013723795) (lf 756683904919994384) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669491) (lf 131953878499386) (lf 135802102669491) (lf 135802102669491)) (node (lf 53332555817045) (lf 1004423676739420234) (lf 53332555817045) (lf 53332555817045)) (node (lf 2105595) (lf 1098986069003108388) (lf 2105595) (lf 2105595))) (node (node (lf 33537051025429) (lf 864785690750451736) (lf 33537051025429) (lf 33537051025429)) (node (lf 103916399599773) (lf 981897974907617358) (lf 103916399599773) (lf 103916399599773)) (node (lf 7315693637) (lf 765686710691774472) (lf 7315693637) (lf 7315693637)) (node (lf 3490079) (lf 909828287046959160) (lf 3490079) (lf 3490079))) (node (node (lf 1368227) (lf 131951865233436) (lf 1368227) (lf 1368227)) (node (lf 1663051) (lf 115455096930316) (lf 1663051) (lf 1663051)) (node (lf 7584194665) (lf 846770192460890124) (lf 7584194665) (lf 7584194665)) (node (lf 3359063) (lf 1098987168515031110) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1106053) (lf 3162467) (lf 134154915053676) (lf 1106053)) (node (lf 1384489) (lf 1080949679992864796) (lf 1384489) (lf 1384489)) (node (lf 13893198023) (lf 1004413777510744084) (lf 13893198023) (lf 13893198023)) (node (lf 16309182643) (lf 118760543928332) (lf 16309182643) (lf 16309182643))) (node (node (lf 2885804043) (lf 878307491996762156) (lf 2885804043) (lf 2885804043)) (node (lf 1540269) (lf 7084369473998944649260) (lf 1540269) (lf 1540269)) (node (lf 8117540287063797563540) (lf 882806688410271800) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8255135803) (lf 118757188763668) (lf 8255135803) (lf 8255135803))) (node (node (lf 85771907383428) (lf 7600833256674315042832) (lf 85771907383428) (lf 85771907383428)) (node (lf 66524279021593) (lf 14362083414) (lf 66524279021593) (lf 66524279021593)) (node (lf 139103053717661) (lf 122610311299164) (lf 139103053717661) (lf 139103053717661)) (node (lf 8657969217) (lf 134148204068900) (lf 8657969217) (lf 8657969217))) (node (node (lf 846764701413228692) (lf 864791188308672536) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 141300197728441) (lf 9298276025712291807322) (lf 141300197728441) (lf 141300197728441)) (node (lf 8121032807) (lf 8117450172732132589576) (lf 8121032807) (lf 8121032807)) (node (lf 3244337) (lf 8117459208518689669180) (lf 3244337) (lf 3244337)))) (node (node (node (lf 872488965) (lf 3178869) (lf 872488965) (lf 872488965)) (node (lf 57727112224777) (lf 100066832859176) (lf 57727112224777) (lf 57727112224777)) (node (lf 102158438020456222141603906) (lf 107758515421220) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 136905641205973) (lf 134148204101644) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1140973575) (lf 13087801408) (lf 1140973575) (lf 1140973575)) (node (lf 7583834153) (lf 9298023798844391161900) (lf 7583834153) (lf 7583834153)) (node (lf 8191327264458147414166) (lf 1004418178778546244) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 68726792364093) (lf 1098969576328445988) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14429642887) (lf 8855256889685120040976) (lf 14429642887) (lf 14429642887)) (node (lf 94905178124558541550665754) (lf 9150422830154240180278) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 843877) (lf 118756382703624) (lf 843877) (lf 843877)) (node (lf 3293443) (lf 846770195682263082) (lf 3293443) (lf 3293443))) (node (node (lf 1319063) (lf 1080980466318344216) (lf 1319063) (lf 1319063)) (node (lf 6778691653) (lf 1004403881100640264) (lf 6778691653) (lf 6778691653)) (node (lf 16846250155) (lf 990866691792273416) (lf 16846250155) (lf 16846250155)) (node (lf 3350935) (lf 7748524331441874059332) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764852231) (lf 3506557) (lf 4764852231) (lf 4764852231)) (node (lf 11611234443) (lf 8855274917277769089064) (lf 11611234443) (lf 11611234443)) (node (lf 8929206034056095482002) (lf 134148203995172) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130775) (lf 7305739396888977145876) (lf 16712130775) (lf 16712130775))) (node (node (lf 9731956873) (lf 16913031292) (lf 9731956873) (lf 9731956873)) (node (lf 1089971177395601554) (lf 9298276000423524368428) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 138003542139091) (lf 990900776048754758) (lf 138003542139091) (lf 138003542139091)) (node (lf 1139548161054572732) (lf 882808885621522468) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 10537361555) (lf 774711497837576216) (lf 10537361555) (lf 10537361555)) (node (lf 35738222026797) (lf 981886979791339578) (lf 35738222026797) (lf 35738222026797)) (node (lf 1990891) (lf 846751500763168776) (lf 1990891) (lf 1990891)) (node (lf 3408153) (lf 7453367412465659838520) (lf 3408153) (lf 3408153))) (node (node (lf 4362346521) (lf 7084324429206577840156) (lf 4362346521) (lf 4362346521)) (node (lf 127008023044231) (lf 81370235961356) (lf 127008023044231) (lf 127008023044231)) (node (lf 16175194343) (lf 91262015537164) (lf 16175194343) (lf 16175194343)) (node (lf 3244363) (lf 9003002007648207601732) (lf 3244363) (lf 3244363)))) (node (node (node (lf 22541666230281) (lf 981870486713819164) (lf 22541666230281) (lf 22541666230281)) (node (lf 59926403964941) (lf 1116985074618466344) (lf 59926403964941) (lf 59926403964941)) (node (lf 134705007206611) (lf 882798991828877354) (lf 134705007206611) (lf 134705007206611)) (node (lf 136905775554745) (lf 7305793440084505690132) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14161436819) (lf 864770297587499024) (lf 14161436819) (lf 14161436819)) (node (lf 135801968418983) (lf 116561118134336) (lf 135801968418983) (lf 135801968418983)) (node (lf 51133398294557) (lf 1098989367538212938) (lf 51133398294557) (lf 51133398294557)) (node (lf 2056439) (lf 108858899480612) (lf 2056439) (lf 2056439))) (node (node (lf 51129237020685) (lf 94564442800152) (lf 51129237020685) (lf 51129237020685)) (node (lf 139101174472877) (lf 8855401042256591503444) (lf 139101174472877) (lf 139101174472877)) (node (lf 6778560549) (lf 7453313342881852227592) (lf 6778560549) (lf 6778560549)) (node (lf 3227941) (lf 945857084065988664) (lf 3227941) (lf 3227941))) (node (node (lf 10773348923201055662114) (lf 8855256896282189807644) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 12175256455500754599946) (lf 120952655151116) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1990771) (lf 93465736462348) (lf 1990771) (lf 1990771)) (node (lf 3391835) (lf 990902975675990090) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1597573) (lf 3342691) (lf 1597573) (lf 1597573)) (node (lf 57727112241189) (lf 9298275991627431346204) (lf 57727112241189) (lf 57727112241189)) (node (lf 131405532717255) (lf 990873288258060308) (lf 131405532717255) (lf 131405532717255)) (node (lf 68727597867109) (lf 111057654333452) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 13624369291) (lf 963877534184423468) (lf 13624369291) (lf 13624369291)) (node (lf 11409866894) (lf 819749696624312364) (lf 11409866894) (lf 11409866894)) (node (lf 9003002018649834291348) (lf 122610043519032) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16980598971) (lf 9003001981259928535060) (lf 16980598971) (lf 16980598971))) (node (node (lf 954848892909928580) (lf 9297933711458680799248) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 136901614297257) (lf 14630518874) (lf 136901614297257) (lf 136901614297257)) (node (lf 794719) (lf 7248609375) (lf 794719) (lf 794719)) (node (lf 17249050817) (lf 846767996390572070) (lf 17249050817) (lf 17249050817))) (node (node (lf 990895282853224596) (lf 1116992771199516696) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 140750441906336) (lf 14965792804) (lf 140750441906336) (lf 140750441906336)) (node (lf 8121098345) (lf 972886380290555912) (lf 8121098345) (lf 8121098345)) (node (lf 3277107) (lf 909830486070214716) (lf 3277107) (lf 3277107)))) (node (node (node (lf 2483134469) (lf 3375481) (lf 2483134469) (lf 2483134469)) (node (lf 57728185999369) (lf 117659019165736) (lf 57728185999369) (lf 57728185999369)) (node (lf 102158438020456222074355730) (lf 111057050353700) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1117027414004498644) (lf 891794094777729044) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 9731956875) (lf 14228676692) (lf 9731956875) (lf 9731956875)) (node (lf 1369155863667114024) (lf 9298113870836938735660) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 136903762043093) (lf 1004423676336767044) (lf 136903762043093) (lf 136903762043093)) (node (lf 114852675792886373586534460) (lf 93465736462372) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 31337759285257) (lf 927820694518611984) (lf 31337759285257) (lf 31337759285257)) (node (lf 103916399648923) (lf 864791190456238134) (lf 103916399648923) (lf 103916399648923)) (node (lf 942183) (lf 666607514057605128) (lf 942183) (lf 942183)) (node (lf 3178765) (lf 93465736970282) (lf 3178765) (lf 3178765))) (node (node (lf 1269903) (lf 1117012562409111576) (lf 1269903) (lf 1269903)) (node (lf 15369543813) (lf 909801897895477256) (lf 15369543813) (lf 15369543813)) (node (lf 68727060930661) (lf 1098953083654569992) (lf 68727060930661) (lf 68727060930661)) (node (lf 3547567) (lf 9002902928456405270596) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10134560903) (lf 3506559) (lf 10134560903) (lf 10134560903)) (node (lf 12550758539) (lf 7896071247040891846696) (lf 12550758539) (lf 12550758539)) (node (lf 51132995624981) (lf 882796792805621798) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577781975) (lf 8117396136133673811988) (lf 16577781975) (lf 16577781975))) (node (node (lf 3422724115) (lf 116561319559252) (lf 3422724115) (lf 3422724115)) (node (lf 31339772796951) (lf 12214599734) (lf 31339772796951) (lf 31339772796951)) (node (lf 138003407855771) (lf 122608834936902) (lf 138003407855771) (lf 138003407855771)) (node (lf 1056863) (lf 103361072824356) (lf 1056863) (lf 1056863))) (node (node (lf 12550627475) (lf 954855485616750616) (lf 12550627475) (lf 12550627475)) (node (lf 68723570860061) (lf 981890278326222912) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990819) (lf 990866690986508296) (lf 1990819) (lf 1990819)) (node (lf 3375389) (lf 882806689014251576) (lf 3375389) (lf 3375389))) (node (node (lf 6510092321) (lf 9297933718055750565916) (lf 6510092321) (lf 6510092321)) (node (lf 1035945575395639430) (lf 122606686879756) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040911055) (lf 107756703219724) (lf 16040911055) (lf 16040911055)) (node (lf 3359055) (lf 909835983359918150) (lf 3359055) (lf 3359055)))) (node (node (node (lf 79790579942186610048679940) (lf 878296496611885096) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 4094009357) (lf 100067101294636) (lf 4094009357) (lf 4094009357)) (node (lf 134704470319253) (lf 122606955855914) (lf 134704470319253) (lf 134704470319253)) (node (lf 136905641107641) (lf 882786897804951572) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 46730922074131) (lf 85771570872336) (lf 46730922074131) (lf 46730922074131)) (node (lf 1107986675685179542) (lf 131954281152576) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 68725987057693) (lf 990907373118521426) (lf 68725987057693) (lf 68725987057693)) (node (lf 2023647) (lf 118761349333028) (lf 2023647) (lf 2023647))) (node (node (lf 85837127537679366701088780) (lf 12214255640) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1135012671898730668) (lf 1080980466318442580) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 7449944167) (lf 828737105475076104) (lf 7449944167) (lf 7449944167)) (node (lf 3162407) (lf 118759604715576) (lf 3162407) (lf 3162407))) (node (node (lf 1368103) (lf 927827291588378652) (lf 1368103) (lf 1368103)) (node (lf 15772278987) (lf 7248535564) (lf 15772278987) (lf 15772278987)) (node (lf 7986896947) (lf 990893079265738764) (lf 7986896947) (lf 7986896947)) (node (lf 3244381) (lf 990910679370924114) (lf 3244381) (lf 3244381)))))) (node (node (node (node (node (lf 286725) (lf 3375457) (lf 9003002015344788996178) (lf 286725)) (node (lf 11342766215) (lf 9298113862040845713436) (lf 11342766215) (lf 11342766215)) (node (lf 1810635) (lf 122605478903828) (lf 1810635) (lf 1810635)) (node (lf 16846332147) (lf 990895278289027084) (lf 16846332147) (lf 16846332147))) (node (node (lf 756683911430455428) (lf 878307491728326696) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 59926403915789) (lf 117659287601196) (lf 59926403915789) (lf 59926403915789)) (node (lf 119311307415701) (lf 1004411580500721714) (lf 119311307415701) (lf 119311307415701)) (node (lf 1121531563521802424) (lf 9002902902068126203924) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 83418980732527781374738436) (lf 7084306408210998558736) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 66524816023607) (lf 131955220676686) (lf 66524816023607) (lf 66524816023607)) (node (lf 14832853205) (lf 120960775348316) (lf 14832853205) (lf 14832853205)) (node (lf 8658067569) (lf 120960775323684) (lf 8658067569) (lf 8658067569))) (node (node (lf 103914386186389) (lf 14362001432) (lf 103914386186389) (lf 103914386186389)) (node (lf 532543) (lf 981902372954128470) (lf 532543) (lf 532543)) (node (lf 16040911047) (lf 972880882732335112) (lf 16040911047) (lf 16040911047)) (node (lf 3162411) (lf 101162318364728) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1204363) (lf 3260781) (lf 1204363) (lf 1204363)) (node (lf 57728185999399) (lf 7822194198753371848744) (lf 57728185999399) (lf 57728185999399)) (node (lf 16107815056) (lf 1099000914557960212) (lf 16107815056) (lf 16107815056)) (node (lf 13724936101522781798484) (lf 14496366604) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 24740957921293) (lf 12214255651) (lf 24740957921293) (lf 24740957921293)) (node (lf 4362444841) (lf 8855274919476792344620) (lf 4362444841) (lf 4362444841)) (node (lf 119311441748167) (lf 1004423675799896124) (lf 119311441748167) (lf 119311441748167)) (node (lf 2072701) (lf 846767993437601828) (lf 2072701) (lf 2072701))) (node (node (lf 3691192343) (lf 117657408552976) (lf 3691192343) (lf 3691192343)) (node (lf 1116998273120780456) (lf 16643981408) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1827031) (lf 666607512983797768) (lf 1827031) (lf 1827031)) (node (lf 3162371) (lf 909818391173873702) (lf 3162371) (lf 3162371))) (node (node (lf 221207) (lf 105559559241752) (lf 221207) (lf 221207)) (node (lf 614467) (lf 14966128703) (lf 614467) (lf 614467)) (node (lf 1925227) (lf 909801898767892488) (lf 1925227) (lf 1925227)) (node (lf 3522871) (lf 118759873118268) (lf 3522871) (lf 3522871)))) (node (node (node (lf 10000343173) (lf 3539321) (lf 10000343173) (lf 10000343173)) (node (lf 101166412513416) (lf 138549740404776) (lf 101166412513416) (lf 101166412513416)) (node (lf 133604958691475) (lf 14967046180) (lf 133604958691475) (lf 133604958691475)) (node (lf 8121147495) (lf 1098959680723779604) (lf 8121147495) (lf 8121147495))) (node (node (lf 1171591) (lf 786499) (lf 1171591) (lf 1171591)) (node (lf 32439284424723) (lf 8855419034664868462636) (lf 32439284424723) (lf 32439284424723)) (node (lf 16644776150) (lf 1098986069003329604) (lf 16644776150) (lf 16644776150)) (node (lf 141304224719037) (lf 909828284765110308) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10330428900450345598984) (lf 10469212184) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 138001260044443) (lf 7896161326730020814902) (lf 138001260044443) (lf 138001260044443)) (node (lf 1990885) (lf 7748299118475156291592) (lf 1990885) (lf 1990885)) (node (lf 3326221) (lf 909824988243640370) (lf 3326221) (lf 3326221))) (node (node (lf 999887088542466190) (lf 92369446043676) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 5302181895) (lf 990866691188293640) (lf 5302181895) (lf 5302181895)) (node (lf 13429788193594314407980) (lf 882786895388639244) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3293509) (lf 945863680867319876) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11208417415) (lf 94568939094040) (lf 11208417415) (lf 11208417415)) (node (lf 1417261) (lf 9298023796645367906344) (lf 1417261) (lf 1417261)) (node (lf 51132995510293) (lf 1004418176765280294) (lf 51132995510293) (lf 51132995510293)) (node (lf 66528306077753) (lf 7305757411287486660628) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10403094675) (lf 136352529055840) (lf 10403094675) (lf 10403094675)) (node (lf 93696104730988573316399126) (lf 116560715481146) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9224371956933029609626) (lf 118760812568650) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 974943) (lf 990899676335603748) (lf 974943) (lf 974943))) (node (node (lf 8043618171440365453450) (lf 1134999473395925016) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115557187757) (lf 954876377143345230) (lf 106115557187757) (lf 106115557187757)) (node (lf 7047258181) (lf 747672311913824264) (lf 7047258181) (lf 7047258181)) (node (lf 3359007) (lf 891813888537444408) (lf 3359007) (lf 3359007))) (node (node (lf 319523) (lf 117658213859356) (lf 319523) (lf 319523)) (node (lf 7046995977) (lf 108858027065356) (lf 7046995977) (lf 7046995977)) (node (lf 7584211053) (lf 134148203511820) (lf 7584211053) (lf 7584211053)) (node (lf 3227987) (lf 990900776652734534) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 155659) (lf 3490145) (lf 1098999269853921372) (lf 155659)) (node (lf 12282290311) (lf 8855419025868775440412) (lf 12282290311) (lf 12282290311)) (node (lf 12322848423038629232654) (lf 1004410478975811604) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16577880243) (lf 118760409694220) (lf 16577880243) (lf 16577880243))) (node (node (lf 1138699) (lf 13087637548) (lf 1138699) (lf 1138699)) (node (lf 1417386) (lf 136350985551916) (lf 1417386) (lf 1417386)) (node (lf 134705007206549) (lf 1004423675128807474) (lf 134705007206549) (lf 134705007206549)) (node (lf 8389615723) (lf 945837292588253204) (lf 8389615723) (lf 8389615723))) (node (node (lf 10182981046451145187332) (lf 94567664025616) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 35737953443865) (lf 14227865684) (lf 35737953443865) (lf 35737953443865)) (node (lf 14832853149) (lf 14967046252) (lf 14832853149) (lf 14832853149)) (node (lf 8658034785) (lf 120953527566372) (lf 8658034785) (lf 8658034785))) (node (node (lf 121506840682645) (lf 16643981336) (lf 121506840682645) (lf 121506840682645)) (node (lf 4362575929) (lf 1117012562409160794) (lf 4362575929) (lf 4362575929)) (node (lf 15503777959) (lf 9002857859474782650376) (lf 15503777959) (lf 15503777959)) (node (lf 3326251) (lf 972885284268572732) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1597587) (lf 3408241) (lf 1597587) (lf 1597587)) (node (lf 7046766629) (lf 8855211866882985787432) (lf 7046766629) (lf 7046766629)) (node (lf 63228026200147) (lf 101159298072612) (lf 63228026200147) (lf 63228026200147)) (node (lf 139104664576213) (lf 120953527566348) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 9887652997286160605194) (lf 12885426211) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 7583834157) (lf 864785692898099244) (lf 7583834157) (lf 7583834157)) (node (lf 119311441649815) (lf 909834883244310596) (lf 119311441649815) (lf 119311441649815)) (node (lf 68727329366109) (lf 990883183660941348) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12282159251) (lf 136349106503696) (lf 12282159251) (lf 12282159251)) (node (lf 67624059232307) (lf 138555109113976) (lf 67624059232307) (lf 67624059232307)) (node (lf 12987084341976450695200) (lf 846751500762972168) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3252619) (lf 972878685990748202) (lf 3252619) (lf 3252619))) (node (node (lf 778263) (lf 113256140750872) (lf 778263) (lf 778263)) (node (lf 1663171) (lf 74773166325768) (lf 1663171) (lf 1663171)) (node (lf 16040943819) (lf 990910674404868104) (lf 16040943819) (lf 16040943819)) (node (lf 3440955) (lf 990895279363031100) (lf 3440955) (lf 3440955)))) (node (node (node (lf 2617319431) (lf 3391869) (lf 2617319431) (lf 2617319431)) (node (lf 10994736873683535806474) (lf 9150404808059149271080) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8043744303020015894674) (lf 14966128676) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7986667575) (lf 7748380189865518874644) (lf 7986667575) (lf 7986667575))) (node (node (lf 1140973577) (lf 16644333688) (lf 1140973577) (lf 1140973577)) (node (lf 133603213631667) (lf 1135001672419639340) (lf 133603213631667) (lf 133603213631667)) (node (lf 104576584825608357357961242) (lf 945864779774967878) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153060609606975676) (lf 101162049536036) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 3959660571) (lf 85768349646872) (lf 3959660571) (lf 3959660571)) (node (lf 1126003273486385306) (lf 9150449853951027707962) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1990887) (lf 9002677715489687502856) (lf 1990887) (lf 1990887)) (node (lf 3293461) (lf 972880885953560632) (lf 3293461) (lf 3293461))) (node (node (lf 4362346525) (lf 9150341751067296202780) (lf 4362346525) (lf 4362346525)) (node (lf 56630687883271) (lf 122604674187272) (lf 56630687883271) (lf 56630687883271)) (node (lf 7584211047) (lf 81370839941132) (lf 7584211047) (lf 7584211047)) (node (lf 3424585) (lf 118760410021956) (lf 3424585) (lf 3424585)))) (node (node (node (lf 13745036271623) (lf 878296495806578716) (lf 13745036271623) (lf 13745036271623)) (node (lf 7315234859) (lf 981877084186689576) (lf 7315234859) (lf 7315234859)) (node (lf 119311307530437) (lf 122606687453222) (lf 119311307530437) (lf 119311307530437)) (node (lf 13872528070710259417144) (lf 8117414150532183326740) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 14161207443) (lf 774698303697911824) (lf 14161207443) (lf 14161207443)) (node (lf 101717107859607) (lf 136351925076026) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725987057755) (lf 111057654505546) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105591) (lf 118760543928356) (lf 2105591) (lf 2105591))) (node (node (lf 51129237069845) (lf 927836086473162776) (lf 51129237069845) (lf 51129237069845)) (node (lf 139100906021037) (lf 1135020364117311566) (lf 139100906021037) (lf 139100906021037)) (node (lf 7315693605) (lf 6936804508817045258248) (lf 7315693605) (lf 7315693605)) (node (lf 3522847) (lf 9002920936257845018680) (lf 3522847) (lf 3522847))) (node (node (lf 1400995) (lf 136349911810076) (lf 1400995) (lf 1400995)) (node (lf 58829979639883) (lf 122609640030220) (lf 58829979639883) (lf 58829979639883)) (node (lf 8657969257) (lf 891806189405683724) (lf 8657969257) (lf 8657969257)) (node (lf 3424599) (lf 1098987168515063878) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1138821) (lf 3195235) (lf 120953527664732) (lf 1138821)) (node (lf 2751782949) (lf 1116978477548699676) (lf 2751782949) (lf 2751782949)) (node (lf 16040714443) (lf 945837291984273428) (lf 16040714443) (lf 16040714443)) (node (lf 9224480056519836713138) (lf 990900775847247884) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5033517067) (lf 927836092177694764) (lf 5033517067) (lf 5033517067)) (node (lf 11476983951) (lf 7600878308063751618604) (lf 11476983951) (lf 11476983951)) (node (lf 9003002018649834406036) (lf 1004410481391730744) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16980599027) (lf 118757188796436) (lf 16980599027) (lf 16980599027))) (node (node (lf 954848892909928580) (lf 7895981161854204739600) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11511308769138242289688) (lf 131955757547606) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 16980353181) (lf 120953527591004) (lf 16980353181) (lf 16980353181)) (node (lf 8657838145) (lf 134148204101668) (lf 8657838145) (lf 8657838145))) (node (node (lf 990879889489084564) (lf 954863182198259736) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 106115490054304) (lf 1135039055815114848) (lf 106115490054304) (lf 106115490054304)) (node (lf 7047274537) (lf 882780300735184904) (lf 7047274537) (lf 7047274537)) (node (lf 3309873) (lf 891816087292264508) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1409359877) (lf 3277173) (lf 1409359877) (lf 1409359877)) (node (lf 3825541129) (lf 102265856147496) (lf 3825541129) (lf 3825541129)) (node (lf 102157552558725185994768402) (lf 122608700391460) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 139104664461525) (lf 828743699055018004) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 5301739535) (lf 13825064995) (lf 5301739535) (lf 5301739535)) (node (lf 7583637521) (lf 927836087681400876) (lf 7583637521) (lf 7583637521)) (node (lf 9076798002144061571222) (lf 118760409915460) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 114852675792889672658419804) (lf 846770192460890148) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14429905047) (lf 9150404794865009737744) (lf 14429905047) (lf 14429905047)) (node (lf 94905178124558541550600218) (lf 7600923349557583544374) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 876645) (lf 990866690986311688) (lf 876645) (lf 876645)) (node (lf 3318163) (lf 882798992432857130) (lf 3318163) (lf 3318163))) (node (node (lf 1319055) (lf 117654187327512) (lf 1319055) (lf 1319055)) (node (lf 11953940565910645915652) (lf 882780300131205128) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15772246187) (lf 990866692060708872) (lf 15772246187) (lf 15772246187)) (node (lf 3440961) (lf 972886384317087812) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4764917767) (lf 3359103) (lf 4764917767) (lf 4764917767)) (node (lf 15772000427) (lf 9150422822457658785832) (lf 15772000427) (lf 15772000427)) (node (lf 1744981) (lf 134155384815652) (lf 1744981) (lf 1744981)) (node (lf 16712130743) (lf 7453313349478921994260) (lf 16712130743) (lf 16712130743))) (node (node (lf 10805715081) (lf 878307492667850806) (lf 10805715081) (lf 10805715081)) (node (lf 1089973376418857106) (lf 102266795671606) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 121510733439131) (lf 1004423676470984774) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153060609204125884) (lf 891816085010481188) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 10537361547) (lf 11274616856) (lf 10537361547) (lf 10537361547)) (node (lf 35738222026781) (lf 927847082797678656) (lf 35738222026781) (lf 35738222026781)) (node (lf 1925315) (lf 882780298319003656) (lf 1925315) (lf 1925315)) (node (lf 3424537) (lf 7748515317645549535288) (lf 3424537) (lf 3424537))) (node (node (lf 6509830169) (lf 8043555121041219354652) (lf 6509830169) (lf 6509830169)) (node (lf 1035945575865442498) (lf 122605478772748) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1974511) (lf 93461307228172) (lf 1974511) (lf 1974511)) (node (lf 3260747) (lf 107759388131396) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1677860873) (lf 107212853477404) (lf 1677860873) (lf 1677860873)) (node (lf 4094009381) (lf 9150666016837537234984) (lf 4094009381) (lf 4094009381)) (node (lf 121510330785941) (lf 1004410480452206634) (lf 121510330785941) (lf 121510330785941)) (node (lf 136905775325369) (lf 7748515297854340235284) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 7748434236364146507923) (lf 79171279847440) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 828762948696850582) (lf 117660629778496) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 68725718605853) (lf 1099000918181838922) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056431) (lf 118760812396580) (lf 2056431) (lf 2056431))) (node (node (lf 51131384569877) (lf 1080958476085461016) (lf 51131384569877) (lf 51131384569877)) (node (lf 139101174472861) (lf 981901273442500692) (lf 139101174472861) (lf 139101174472861)) (node (lf 16443547845) (lf 972878683709046792) (lf 16443547845) (lf 16443547845)) (node (lf 3260709) (lf 9002956965054864048184) (lf 3260709) (lf 3260709))) (node (node (lf 88255274378863047984037892) (lf 9150404801462079504412) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12175328513094792527882) (lf 122610311200780) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7852679251) (lf 882806686598234124) (lf 7852679251) (lf 7852679251)) (node (lf 3440987) (lf 990902975944425546) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1138823) (lf 3211625) (lf 1138823) (lf 1138823)) (node (lf 3825541159) (lf 94569274638376) (lf 3825541159) (lf 3825541159)) (node (lf 8781650092016033906830) (lf 1004423673115541524) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727597867093) (lf 118761349333004) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 13624500363) (lf 981891932693938220) (lf 13624500363) (lf 13624500363)) (node (lf 15973302438) (lf 8855256905078282829868) (lf 15973302438) (lf 15973302438)) (node (lf 1761367) (lf 122607895412792) (lf 1761367) (lf 1761367)) (node (lf 16846315739) (lf 81371109064724) (lf 16846315739) (lf 16846315739))) (node (node (lf 116558702747780) (lf 100065222246416) (lf 116558702747780) (lf 116558702747780)) (node (lf 136902151184553) (lf 131956025983066) (lf 136902151184553) (lf 136902151184553)) (node (lf 778331) (lf 14966161512) (lf 778331) (lf 778331)) (node (lf 17249018097) (lf 7748515307749944885286) (lf 17249018097) (lf 17249018097))) (node (node (lf 270363) (lf 1135007169977434136) (lf 270363) (lf 270363)) (node (lf 140750441873568) (lf 122606687084582) (lf 140750441873568) (lf 140750441873568)) (node (lf 66528037642281) (lf 8117459179931387346952) (lf 66528037642281) (lf 66528037642281)) (node (lf 3309875) (lf 972892980850081852) (lf 3309875) (lf 3309875)))) (node (node (node (lf 4630618117) (lf 3424633) (lf 4630618117) (lf 4630618117)) (node (lf 101716168335497) (lf 119858042454056) (lf 101716168335497) (lf 101716168335497)) (node (lf 120410953392339) (lf 122609103093796) (lf 120410953392339) (lf 120410953392339)) (node (lf 1135041812513980628) (lf 945837291111481364) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 9731956871) (lf 14362001475) (lf 9731956871) (lf 9731956871)) (node (lf 1369155862324903952) (lf 963864884700430380) (lf 1369155862324903952) (lf 1369155862324903952)) (node (lf 136354006221012) (lf 107759119622212) (lf 136354006221012) (lf 136354006221012)) (node (lf 139105067245789) (lf 97863783039012) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 84626873552489231146975240) (lf 954842292282884112) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 138001394393267) (lf 8855301946572114755638) (lf 138001394393267) (lf 138001394393267)) (node (lf 942187) (lf 6789068426640514777096) (lf 942187) (lf 942187)) (node (lf 3195149) (lf 972878686527619122) (lf 3195149) (lf 3195149))) (node (node (lf 1826971) (lf 1135026961187029016) (lf 1826971) (lf 1826971)) (node (lf 1026937276495052932) (lf 1004413776705437704) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 68727060930605) (lf 1098953083654602760) (lf 68727060930605) (lf 68727060930605)) (node (lf 3178821) (lf 972888583340376132) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11208302727) (lf 3539327) (lf 11208302727) (lf 11208302727)) (node (lf 15772115115) (lf 8043645199630836695080) (lf 15772115115) (lf 15772115115)) (node (lf 64327135158341) (lf 1004410480183771174) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577781943) (lf 828743702276407316) (lf 16577781943) (lf 16577781943))) (node (node (lf 5570207763) (lf 1135023667417153620) (lf 5570207763) (lf 5570207763)) (node (lf 65424767508531) (lf 131953610063926) (lf 65424767508531) (lf 65424767508531)) (node (lf 138003407790235) (lf 1098987168514957382) (lf 138003407790235) (lf 138003407790235)) (node (lf 1007735) (lf 103361341259812) (lf 1007735) (lf 1007735))) (node (node (lf 14698111123) (lf 981877083783626776) (lf 14698111123) (lf 14698111123)) (node (lf 35738221912093) (lf 1116998268757999680) (lf 35738221912093) (lf 35738221912093)) (node (lf 8929278100447367282850) (lf 74773770305544) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3391773) (lf 882806689282687032) (lf 3391773) (lf 3391773))) (node (node (lf 10805813393) (lf 100066027552796) (lf 10805813393) (lf 10805813393)) (node (lf 8486466157489704943750) (lf 122607894986764) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1958119) (lf 108856349065228) (lf 1958119) (lf 1958119)) (node (lf 3440975) (lf 972892981521170502) (lf 3440975) (lf 3440975)))) (node (node (node (lf 92918464454791) (lf 11274616867) (lf 92918464454791) (lf 92918464454791)) (node (lf 7315365933) (lf 102266124582956) (lf 7315365933) (lf 7315365933)) (node (lf 121510599237829) (lf 1099000916034355242) (lf 121510599237829) (lf 121510599237829)) (node (lf 141303956054201) (lf 9002893894868871446548) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 15944596496389) (lf 7084252365015470014480) (lf 15944596496389) (lf 15944596496389)) (node (lf 1107986125593821334) (lf 136352327729216) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 68725718556701) (lf 1004423677276291154) (lf 68725718556701) (lf 68725718556701)) (node (lf 1958111) (lf 990907372917112868) (lf 1958111) (lf 1958111))) (node (node (lf 85837127663781805736280084) (lf 12482723864) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1135012671898730652) (lf 1117009263874277460) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7986815079) (lf 7231970428395444469768) (lf 7986815079) (lf 7986815079)) (node (lf 3211559) (lf 1098997068683182136) (lf 3211559) (lf 3211559))) (node (node (lf 10846928731713944436742) (lf 8043735265026314502172) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 13893197963) (lf 14966161420) (lf 13893197963) (lf 13893197963)) (node (lf 8255332435) (lf 101162049536012) (lf 8255332435) (lf 8255332435)) (node (lf 3277149) (lf 118761349513298) (lf 3277149) (lf 3277149)))))) (node (node (node (node (node (lf 548869) (lf 3408225) (lf 1098993765584797778) (lf 548869)) (node (lf 15503532199) (lf 8043744272225569259548) (lf 15503532199) (lf 15503532199)) (node (lf 1810629) (lf 1004393986301149204) (lf 1810629) (lf 1810629)) (node (lf 16443662547) (lf 103361072824332) (lf 16443662547) (lf 16443662547))) (node (node (lf 92368171745412) (lf 92365419733032) (lf 92368171745412) (lf 92368171745412)) (node (lf 59927477723149) (lf 119858310889516) (lf 59927477723149) (lf 59927477723149)) (node (lf 134704738771093) (lf 1004418177570586674) (lf 134704738771093) (lf 134704738771093)) (node (lf 1153058410315055288) (lf 9002920916466635718676) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 10182981046451145187346) (lf 756683908678221840) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 31339772715033) (lf 136353267253326) (lf 31339772715033) (lf 31339772715033)) (node (lf 139103053766869) (lf 122610312216668) (lf 139103053766869) (lf 139103053766869)) (node (lf 8658067553) (lf 14496366628) (lf 8658067553) (lf 8658067553))) (node (node (lf 121506572230805) (lf 14630469656) (lf 121506572230805) (lf 121506572230805)) (node (lf 516155) (lf 1135024762163822678) (lf 516155) (lf 516155)) (node (lf 16040911015) (lf 8117414143935113560072) (lf 16040911015) (lf 16040911015)) (node (lf 3195179) (lf 1098979471933636664) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1335435) (lf 3309933) (lf 1335435) (lf 1335435)) (node (lf 57727112241161) (lf 7895981175048344272936) (lf 57727112241161) (lf 57727112241161)) (node (lf 1728595) (lf 122606686879780) (lf 1728595) (lf 1728595)) (node (lf 13724936103172250566740) (lf 14496399372) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 80999653353768227677749252) (lf 12214362166) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3020234769) (lf 9150422824656682041388) (lf 3020234769) (lf 3020234769)) (node (lf 135804250415315) (lf 103361341546556) (lf 135804250415315) (lf 135804250415315)) (node (lf 68727732084845) (lf 882796790993436708) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 5838675991) (lf 119856431841296) (lf 5838675991) (lf 5838675991)) (node (lf 136352328261800) (lf 16912449632) (lf 136352328261800) (lf 136352328261800)) (node (lf 1827023) (lf 74769206706184) (lf 1827023) (lf 1827023)) (node (lf 3187075) (lf 9002956955159259398182) (lf 3187075) (lf 3187075))) (node (node (lf 221199) (lf 1080969471201902616) (lf 221199) (lf 221199)) (node (lf 680003) (lf 74773166129160) (lf 680003) (lf 680003)) (node (lf 7315742795) (lf 972892977360420872) (lf 7315742795) (lf 7315742795)) (node (lf 3178809) (lf 118759873151036) (lf 3178809) (lf 3178809)))) (node (node (node (lf 13221568645) (lf 3187075) (lf 13221568645) (lf 13221568645)) (node (lf 101166412513416) (lf 7084369471799921393704) (lf 101166412513416) (lf 101166412513416)) (node (lf 120410953375891) (lf 120952655151140) (lf 120410953375891) (lf 120410953375891)) (node (lf 8121147479) (lf 6789149498030877360148) (lf 8121147479) (lf 8121147479))) (node (node (lf 1695887) (lf 1597536) (lf 1695887) (lf 1695887)) (node (lf 63225878470707) (lf 9298140892434703007788) (lf 63225878470707) (lf 63225878470707)) (node (lf 16644776148) (lf 1099000917779185732) (lf 16644776148) (lf 16644776148)) (node (lf 141304224522429) (lf 945857082320945188) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10330428900450345582600) (lf 819740897712504856) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 846779546229620890) (lf 981884780768084022) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1876163) (lf 8117233999950018412552) (lf 1876163) (lf 1876163)) (node (lf 3457297) (lf 97863783481394) (lf 3457297) (lf 3457297))) (node (node (lf 1318945) (lf 7084306414808068325404) (lf 1318945) (lf 1318945)) (node (lf 6912925767) (lf 1004423672310235144) (lf 6912925767) (lf 6912925767)) (node (lf 13429788191944845590572) (lf 945837291111350284) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3342661) (lf 9002956971651933814852) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13355901063) (lf 107213926793240) (lf 13355901063) (lf 13355901063)) (node (lf 3020251173) (lf 927833888658145320) (lf 3020251173) (lf 3020251173)) (node (lf 64327672045589) (lf 122610043371558) (lf 64327672045589) (lf 64327672045589)) (node (lf 13872528070710259515496) (lf 7453331363877431509012) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 12013707411) (lf 1117024662070427760) (lf 12013707411) (lf 12013707411)) (node (lf 101717107957927) (lf 117660227125306) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956382669815962) (lf 122610043666506) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 909407) (lf 107759119400996) (lf 909407) (lf 909407))) (node (node (lf 1286173) (lf 11543085080) (lf 1286173) (lf 1286173)) (node (lf 106115557187741) (lf 8855392031758801862734) (lf 106115557187741) (lf 106115557187741)) (node (lf 7047258149) (lf 747672312182259720) (lf 7047258149) (lf 7047258149)) (node (lf 3408159) (lf 972888582535069752) (lf 3408159) (lf 3408159))) (node (node (lf 352291) (lf 119857237147676) (lf 352291) (lf 352291)) (node (lf 180326886850568) (lf 122608834625548) (lf 180326886850568) (lf 180326886850568)) (node (lf 7584211049) (lf 91266444738572) (lf 7584211049) (lf 7584211049)) (node (lf 3277139) (lf 990900776921169990) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 286739) (lf 3514795) (lf 14496399464) (lf 286739)) (node (lf 15503646887) (lf 9150566931048665137180) (lf 15503646887) (lf 15503646887)) (node (lf 12322920488879339945998) (lf 1004411578487455764) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16846315731) (lf 107759119400972) (lf 16846315731) (lf 16846315731))) (node (node (lf 2885787659) (lf 878301994438541356) (lf 2885787659) (lf 2885787659)) (node (lf 12617883818) (lf 138550008840236) (lf 12617883818) (lf 12617883818)) (node (lf 134704470204565) (lf 122607492726834) (lf 134704470204565) (lf 134704470204565)) (node (lf 8389615707) (lf 9002956945263654748180) (lf 8389615707) (lf 8389615707))) (node (node (lf 117108525670547) (lf 6715389541134645952528) (lf 117108525670547) (lf 117108525670547)) (node (lf 66524816023593) (lf 131955623329876) (lf 66524816023593) (lf 66524816023593)) (node (lf 16980353237) (lf 134155385634932) (lf 16980353237) (lf 16980353237)) (node (lf 8658034753) (lf 1098999263142838308) (lf 8658034753) (lf 8658034753))) (node (node (lf 121508719763613) (lf 16912449560) (lf 121508719763613) (lf 121508719763613)) (node (lf 96718788228421268288241696) (lf 1135026961187078234) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1108016365720617126) (lf 7748515291257270468616) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3178801) (lf 882808888037507132) (lf 3178801) (lf 3178801)))) (node (node (node (lf 7158066364012550996100) (lf 3457393) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31338833158153) (lf 9150359772062875484200) (lf 31338833158153) (lf 31338833158153)) (node (lf 63228026216531) (lf 122607894986788) (lf 63228026216531) (lf 63228026216531)) (node (lf 139104933028069) (lf 1098999263142838284) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 9887652997285959254020) (lf 12886237248) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 7583670289) (lf 8855301941074556616748) (lf 7583670289) (lf 7583670289)) (node (lf 135804250415255) (lf 1004413780731969604) (lf 135804250415255) (lf 135804250415255)) (node (lf 68727329366077) (lf 91266444738596) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14429642899) (lf 138548129792016) (lf 14429642899) (lf 14429642899)) (node (lf 94902964506261946789871642) (lf 7084387493895012302902) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 12987084341976450695200) (lf 882780298318807048) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3260675) (lf 828755796904312874) (lf 3260675) (lf 3260675))) (node (node (lf 86441664369572614215221262) (lf 1080977167783411736) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1728707) (lf 122604673597448) (lf 1728707) (lf 1728707)) (node (lf 16040943787) (lf 118756383457288) (lf 16040943787) (lf 16040943787)) (node (lf 3506491) (lf 103361341620284) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4764803079) (lf 3416479) (lf 4764803079) (lf 4764803079)) (node (lf 90068884532266470469812234) (lf 9297978760649094119464) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8929188018558074372242) (lf 7248535588) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16712130803) (lf 9002758786880050085908) (lf 16712130803) (lf 16712130803))) (node (node (lf 1140957193) (lf 16643981379) (lf 1140957193) (lf 1140957193)) (node (lf 837769598262853778) (lf 9150666019036560490540) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 104576584825608357357895706) (lf 1004418178912763974) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445872513900345000124) (lf 101162317971492) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 6107144219) (lf 1116978477548142616) (lf 6107144219) (lf 6107144219)) (node (lf 1126002723126591642) (lf 927843784262795322) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1892547) (lf 747672307484622856) (lf 1892547) (lf 1892547)) (node (lf 3326229) (lf 846777891995222072) (lf 3326229) (lf 3326229))) (node (node (lf 6509830173) (lf 94568469331996) (lf 6509830173) (lf 6509830173)) (node (lf 98531217821735768159698950) (lf 1098953083654496264) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7584211023) (lf 81371108376588) (lf 7584211023) (lf 7584211023)) (node (lf 3457353) (lf 1098997069488488516) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1677795335) (lf 13087506460) (lf 1677795335) (lf 1677795335)) (node (lf 24741897609229) (lf 9150566937645734903848) (lf 24741897609229) (lf 24741897609229)) (node (lf 134704738771155) (lf 1098969576328912934) (lf 134704738771155) (lf 134704738771155)) (node (lf 13872528070710125199416) (lf 846758100785922068) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 12013756563) (lf 9663873040) (lf 12013756563) (lf 12013756563)) (node (lf 135802102669479) (lf 138550948364346) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332555816989) (lf 122609103339594) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105583) (lf 990900775847247908) (lf 2105583) (lf 2105583))) (node (node (lf 51129237069837) (lf 954857684640038936) (lf 51129237069837) (lf 51129237069837)) (node (lf 139100906021021) (lf 9298239990318203011150) (lf 139100906021021) (lf 139100906021021)) (node (lf 7852564549) (lf 7231952413996934955016) (lf 7852564549) (lf 7852564549)) (node (lf 3178789) (lf 972892980581646392) (lf 3178789) (lf 3178789))) (node (node (lf 1466531) (lf 138548935098396) (lf 1466531) (lf 1466531)) (node (lf 58829979607051) (lf 14496292876) (lf 58829979607051) (lf 58829979607051)) (node (lf 13577380161132323242088) (lf 118758664650764) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3490135) (lf 990910678834053194) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1204357) (lf 3260771) (lf 1098999263142936668) (lf 1204357)) (node (lf 31338833174565) (lf 1134992876326617116) (lf 31338833174565) (lf 31338833174565)) (node (lf 16040714439) (lf 1004418175557320724) (lf 16040714439) (lf 16040714439)) (node (lf 2007157) (lf 108858631045132) (lf 2007157) (lf 2007157))) (node (node (lf 11476787339) (lf 927848737165393964) (lf 11476787339) (lf 11476787339)) (node (lf 16040419495) (lf 7822239236948668891180) (lf 16040419495) (lf 16040419495)) (node (lf 9002984002601856041108) (lf 1004411580903374904) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16980599019) (lf 1098997066267262996) (lf 16980599019) (lf 16980599019))) (node (node (lf 116558702747794) (lf 8855211853688846254096) (lf 116558702747794) (lf 116558702747794)) (node (lf 106115288719529) (lf 136353804124246) (lf 106115288719529) (lf 106115288719529)) (node (lf 1135028616763703452) (lf 1098999263142862940) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 17249050873) (lf 972878685722312742) (lf 17249050873) (lf 17249050873))) (node (node (lf 990895282853224602) (lf 100062001020952) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 140750441906360) (lf 1135043453861691488) (lf 140750441906360) (lf 140750441906360)) (node (lf 66528037642341) (lf 882780301003620360) (lf 66528037642341) (lf 66528037642341)) (node (lf 3162419) (lf 8117477222917199183932) (lf 3162419) (lf 3162419)))) (node (node (node (lf 2483101701) (lf 3309941) (lf 2483101701) (lf 2483101701)) (node (lf 7046897705) (lf 105564391079976) (lf 7046897705) (lf 7046897705)) (node (lf 102158438002440724053245970) (lf 108858027065380) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1135043461982863588) (lf 846758097832935444) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5301723147) (lf 13826023502) (lf 5301723147) (lf 5301723147)) (node (lf 7583834129) (lf 954857685445673004) (lf 7583834129) (lf 7583834129)) (node (lf 9076798002144061472918) (lf 122610043617348) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 114852675792889672658288700) (lf 118758664650788) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 963870385950048390) (lf 864770299735310352) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 94905178124557991190806554) (lf 7822284278442500816950) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 827427) (lf 74773770108936) (lf 827427) (lf 827427)) (node (lf 3326211) (lf 891806191956049962) (lf 3326211) (lf 3326211))) (node (node (lf 1826977) (lf 1135024762163740696) (lf 1826977) (lf 1826977)) (node (lf 15369674949) (lf 1004410478170505224) (lf 15369674949) (lf 15369674949)) (node (lf 1126030764498567338) (lf 9003001974662858768392) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3506497) (lf 8117459212916736180292) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4765048839) (lf 3383707) (lf 4765048839) (lf 4765048839)) (node (lf 102815948431499) (lf 7600923341861002149928) (lf 102815948431499) (lf 102815948431499)) (node (lf 51132995625029) (lf 1004400584578973734) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577880279) (lf 7748461254658811691028) (lf 16577880279) (lf 16577880279))) (node (node (lf 87970662170760) (lf 1080971125838446656) (lf 87970662170760) (lf 87970662170760)) (node (lf 1499191) (lf 105565330604086) (lf 1499191) (lf 1499191)) (node (lf 138003542139035) (lf 122608834904134) (lf 138003542139035) (lf 138003542139035)) (node (lf 1056891) (lf 118759872757796) (lf 1056891) (lf 1056891))) (node (node (lf 12550643867) (lf 819747494782369816) (lf 12550643867) (lf 12550643867)) (node (lf 68723839311931) (lf 8855392024062220468288) (lf 68723839311931) (lf 68723839311931)) (node (lf 1925283) (lf 891787497707962376) (lf 1925283) (lf 1925283)) (node (lf 3473689) (lf 972885284000137272) (lf 3473689) (lf 3473689))) (node (node (lf 4362346513) (lf 774704904257503260) (lf 4362346513) (lf 4362346513)) (node (lf 963883583311200390) (lf 6375637004) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040943823) (lf 101158828146700) (lf 16040943823) (lf 16040943823)) (node (lf 3293515) (lf 1098986069003403332) (lf 3293515) (lf 3293515)))) (node (node (node (lf 2751602697) (lf 1080971123422527516) (lf 2751602697) (lf 2751602697)) (node (lf 3020201997) (lf 9298239969427482083368) (lf 3020201997) (lf 3020201997)) (node (lf 134704470319301) (lf 122610043404330) (lf 134704470319301) (lf 134704470319301)) (node (lf 141303956283609) (lf 972885281584218132) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1220629) (lf 1116971880478343184) (lf 1220629) (lf 1220629)) (node (lf 1107986675685277862) (lf 119859653066816) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 68725987057749) (lf 118761349439570) (lf 68725987057749) (lf 68725987057749)) (node (lf 2056415) (lf 111057654333476) (lf 2056415) (lf 2056415))) (node (node (lf 51131384569869) (lf 1116987273641295896) (lf 51131384569869) (lf 51131384569869)) (node (lf 139100905906333) (lf 9150566961834990714964) (lf 139100905906333) (lf 139100905906333)) (node (lf 16376438980) (lf 8117396129536604045320) (lf 16376438980) (lf 16376438980)) (node (lf 3309861) (lf 990910677626093624) (lf 3309861) (lf 3309861))) (node (node (lf 10773348921001831055364) (lf 864776896805077020) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12175328519691862294538) (lf 6980100108) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7852679219) (lf 909828284765110284) (lf 7852679219) (lf 7852679219)) (node (lf 3539291) (lf 111057923014730) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1204359) (lf 3260777) (lf 1204359) (lf 1204359)) (node (lf 2751782921) (lf 6715389554328785485864) (lf 2751782921) (lf 2751782921)) (node (lf 1974479) (lf 122605479460884) (lf 1974479) (lf 1974479)) (node (lf 112434676557187077582389332) (lf 990907372917112844) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 909820593553129611) (lf 94568939520044) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 15973302414) (lf 9150404810258172526636) (lf 15973302414) (lf 15973302414)) (node (lf 12617996332616565440534) (lf 1099000916973879352) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16846250203) (lf 1098959680724336660) (lf 16846250203) (lf 16846250203))) (node (node (lf 1237015) (lf 102264245534736) (lf 1237015) (lf 1237015)) (node (lf 105565532897448) (lf 136354072559706) (lf 105565532897448) (lf 105565532897448)) (node (lf 778327) (lf 134148204068959) (lf 778327) (lf 778327)) (node (lf 17249018049) (lf 972885282792177702) (lf 17249018049) (lf 17249018049))) (node (node (lf 270359) (lf 864793387331960856) (lf 270359) (lf 270359)) (node (lf 1597507) (lf 122608834625599) (lf 1597507) (lf 1597507)) (node (lf 7584161833) (lf 891787500258377736) (lf 7584161833) (lf 7584161833)) (node (lf 3359031) (lf 945859282820808764) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2483200005) (lf 3449251) (lf 2483200005) (lf 2483200005)) (node (lf 101166412513416) (lf 11275075624) (lf 101166412513416) (lf 101166412513416)) (node (lf 133605092925651) (lf 115455096930340) (lf 133605092925651) (lf 133605092925651)) (node (lf 1135043461982748884) (lf 990873288056274964) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 1187983) (lf 14362894422) (lf 1187983) (lf 1187983)) (node (lf 1369155863667081232) (lf 9150548925446248644652) (lf 1369155863667081232) (lf 1369155863667081232)) (node (lf 14564376788) (lf 122608700686404) (lf 14564376788) (lf 14564376788)) (node (lf 139105067245757) (lf 846777889042399268) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10330320810210796666888) (lf 8855401004873196158992) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 103916399583387) (lf 9150449851752004452406) (lf 103916399583387) (lf 103916399583387)) (node (lf 106994141370981130044981282) (lf 6936642379230459625480) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3244301) (lf 828760194950823986) (lf 3244301) (lf 3244301))) (node (node (lf 1237135) (lf 136347495694360) (lf 1237135) (lf 1237135)) (node (lf 1630279) (lf 945830694914506760) (lf 1630279) (lf 1630279)) (node (lf 13429788193594314408036) (lf 81366276538380) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3195205) (lf 909834883848290372) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13355786375) (lf 9663963152) (lf 13355786375) (lf 13355786375)) (node (lf 15771984011) (lf 864783493874843688) (lf 15771984011) (lf 15771984011)) (node (lf 46734814781461) (lf 1004411579695415334) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577650871) (lf 828743702544842772) (lf 16577650871) (lf 16577650871))) (node (node (lf 5570256915) (lf 119857706958938) (lf 5570256915) (lf 5570256915)) (node (lf 65424767508503) (lf 136351656640566) (lf 65424767508503) (lf 65424767508503)) (node (lf 9224371956933029675210) (lf 1099000917913403462) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1007727) (lf 1098981670956531748) (lf 1007727) (lf 1007727))) (node (node (lf 12550627467) (lf 92365419511832) (lf 12550627467) (lf 12550627467)) (node (lf 68723839311917) (lf 9150666030031676768320) (lf 68723839311917) (lf 68723839311917)) (node (lf 1876069) (lf 74774038741000) (lf 1876069) (lf 1876069)) (node (lf 3440925) (lf 9002893914660080746552) (lf 3440925) (lf 3440925))) (node (node (lf 12953329821) (lf 102265050841116) (lf 12953329821) (lf 12953329821)) (node (lf 7047012421) (lf 103360468844556) (lf 7047012421) (lf 7047012421)) (node (lf 1958095) (lf 14495809548) (lf 1958095) (lf 1958095)) (node (lf 3457359) (lf 990910678565617734) (lf 3457359) (lf 3457359)))) (node (node (node (lf 92918464454789) (lf 11274838056) (lf 92918464454789) (lf 92918464454789)) (node (lf 7315234829) (lf 105564659515436) (lf 7315234829) (lf 7315234829)) (node (lf 134705007239381) (lf 1004403883919212594) (lf 134705007239381) (lf 134705007239381)) (node (lf 1153058410315284696) (lf 972886381095862292) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 46731190542357) (lf 702640713149677584) (lf 46731190542357) (lf 46731190542357)) (node (lf 1515577) (lf 138551351017536) (lf 1515577) (lf 1515577)) (node (lf 12839492374438441861204) (lf 122609640210514) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1153058960071049438) (lf 115455700910116) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 85837127663781805736280076) (lf 12885426200) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 9298023808194401632412) (lf 1135023662652194900) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 7047274567) (lf 7305757404690416893960) (lf 7047274567) (lf 7047274567)) (node (lf 3227943) (lf 990893080071340088) (lf 3227943) (lf 3227943))) (node (node (lf 10847144904496058220550) (lf 954848889352650780) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14698504331) (lf 134148203995148) (lf 14698504331) (lf 14698504331)) (node (lf 8255332403) (lf 101162317971468) (lf 8255332403) (lf 8255332403)) (node (lf 3293533) (lf 118761349546066) (lf 3293533) (lf 3293533)))))))
set_option maxRecDepth 524288 in
private def p30560 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16a405390cf049d09a613e82691be5435e14e90d58bba17642ae424f83ce023c12750d3a1a63f2c1f18fb48f0b09cc3c250d387ca0f847f050d1882a1002867d0550e75433686690cf15ae0c4456f50cf86060c2c57e50cd931a25ec182897ea1971bcc3758686a1931c1435b50c7807a431204ac1e7012a093a862c56b07691e162b585a90742079c047803d049e1e141da47c590061f123a6c8030e99430e33d8487022e18e41ba8326a1831b246dbc47f0c711d3e3d9874e9b5336a46db845d1b2542fe85f846708b636aa85fcda908c236da85ec54b0a9a1a8a81cc58d207142ee38d86d0a1730dd485bc71b073542d6384838e8a5f146c388852ea16707841cd50538ad2414a858d0a50e2e1bfa857c09504991e5e4238796a15b03cc22942e187120b82855c3ab00c6031c1ee50a98a4a40f40178153038905ee28d852f02f6429e403875d909e1d72852c6970d2a157281cc1eb2071428638f83190739427634e844309c5422e3db880d901e2032840c3730d9941f6349815106653df629186a10dfd208e30980f305a51f4605f81e101ad066e301855d0ca218ea0ccc1990362066a396c46901b6042a393c56703ed1a267bc87271aea3b24119908b20fa3d9c2af8f7b0b4e42040fa87730e5a208c34485eb0b811a263448f7b0fa23df4356909c8d131c9c79e8d748d0b1a243768684a11700dc764507da0fa42162018f56a10742543b9507d8e4e0f946ba4f6f8fd6215c3a84f3d87ca3d5a796c23303e91dee35685c68e4f1c9c7bd4735845a099c0fa47278e4e3b22398c5470a820f62393c7270fa215dc83e87271ece37e404e8f2d0b5242040f1855f210642143b947278fa23df43bd85490a8e3b2439a8f57008e00bc398822d0e4d1cc62fa85f71ede03cc79e47279d921c9c72c803f0fa23df40f1855f03ee1dd439888350e6a3d5c7bd909d0e531ab423386248e4f1dec2a485470fa23df476487351eae011c01780d91ef6078c2af80e71e7a17dc84f90a10ede1dc439387290f2e1e4416583292116011c2f582bd0192020a851c24b0519422e2a4854304ca09c484550a1a11e37e284fc22d1d91423e0f1803b211d42762038f76a127169c2e147359d92010c1d081e30fa23df42af9093008a396439a9076a1273b2402181e30ef61f447be855f0a92151c017909d0e6b1f1439a8777212542761d09077076a396422e80e91edd422e1318f2c8ef71dec764803b1bf11dee02e8f170ef6422a84dc3df1ead426619f81c4a12f1f0484ac8391045422e0f2855f1d92086c0fb477b9d92012c02f8f610ede1c9c3bd805d1e2e07942bf821b03fd421e0b381148f0b421c3c247d1a1163b242ba8f570086078c7bd855f0a8e15041ef83e51ec235d402f83d908263d9c2d387d1212708b40fb508b8aea422c7ab47d18fa239642ba8f571ef215242a3854119360f7c1f28f611aea017c1ec8045083200bc07180d501051f463bb87350f8a1dbc39387d10aea3d5c1d08f790a8e15048498f6707be0f947b08d7500be0f6420583f5012237e2849c5751eae424c23284051eed424e76485751eae010c1d0855f0769424639888350c49423e14281f8a11b197c09a82f8a11742348458f66a11b42340218ec8a11b0e842af8541011a00a400e8f7b1ef23b242d383df21023d841ec840b07ea1f44393876f104207d42cf85c2a117422c7b083df1ef1422e2a08029003a104c1ec50898fa2421e42387bca10b1cb4411907ea1073b2401d81f8a1030a146fc507d9ef6169c1d28ec90aea3df42af8545011a00a4012907d1cb237e41429081080e3ddc356905910421c9c3e883f70992132c2288f6ea1033dec2d383a50aea3df42af848b08f23ddc7b786ad0996416482783f6a0fb41f46fc507f8bd6170a83ec03f1ef615d47be808d03c60a148388773080e1cb47bb873f02e602ba83dc01d002a020a83cc7d1108e1dba83bc56f008211a41da50758c221a8416a507388c2037408550718ae207e2837c65f026a12d2836c10b20d71dd43a5c82b0e9541a63e888470e75419e0b980b0a0cb049c3239063828a4186336905f8eb2203c421505d836a06cc15086f905f5349e2ea82a08b930e24092864905c619b43cf88571075047634c84e2822f047400b81168117022c13c82771a71022e693827f1abd02260458013011117162e485350b89416e0718112a0b3169c2e340e381ca038c0e246d58a4e177c20e46d38da61bac36a502783de409a3e5c8030f9541368268784a0af211c3e847c98e4e1f2282ac8470f09414e35785c68fcf1cc43f3481d8e5220723cdc7310f351e663e988390fc91df63be88490f3141462e3904f8fa241364238820a09721243be47d78e6a1f5a3c3c77d10921e1a824c4852089411e423877aa08b0ea41de504381d211c408d504190161d1e4188746a07f07740ca503d825e04cc017503b826204b4017503980d2084281bc367206b077c1cd503381ce0b4a818c07d00fe00ba817c6ef0c7f094c14f46398c7e151431c502d84f209dc1338df2a0573c2413f8dde9bcb3c5413f8de4a05337ec0678d76a04f039c30482d2a04b06cc0dc8196a04706d40dd81969b370f7c1f28d9aa0430b9c19041f583c607d280fc6eb02ae0d2a80ed01d203e00cc01b8dbea03f407469d803b1a49407601a8039007e349a80dc1db071d) (ReplayFast.packedGroup 6 0x192e32582c8a29702fc894c251053d44960a88693066937be6f782851e71448e2e985f0a1d743ac5219123225224b2875d0eb15fa449452182b12293108c496514782a2133a85ad0b5223543ae5928b2d0e0e290c8a3892d03b20a9c546837113da13ec8755147884644928a2c1270289450e3a9813ea26b053c27a868f099d44965218b29224a44d28a0c3f909c944fe2b68285211e44f684185c6a26b2ca45219135165944ee1fc913982c61a84272513781fe05f289ac70505520acc5468afd06e227b459284fb2267073c875d0eb223544c605f829ea25f0fac204512d8c6a1b2a894d129148544ae853817ea23b02fc88e5129884644945945127829a05fa891c2b1054e448a892c2b30552448e57e837315191d4e3ae8752a2431d643db511f87820f9a88ec5d5053d443e2ef829ea1d720143d4835106ca2bb40a6869121460cd2868c7e70f8543160888194a16b1ae4857c835100d41c63c6876ca0cf120408b501b83be0e72526c05900b6071240dc1af1035258e383895789f6446a42ec5d50539216e3d8881090b303cc30982d490af004c00f811a90ab1adc2b486b8909f079c526484d875a4342424c1eb221d211e0f590ea82f7073c0bd40a784e6029a134c27b04d114b6386852c907f00e483347298ad21ca23bdc5690ef5172618585c888531474214483992ae258a418c3852169203e1d090c4900716ac85747e1807e41c2393c1e30e4d1cb6020872c8e6b159c39a41f183c607c2126c1e704990b8e1c482e28403079410041ff83ca07fa0fec1e503f90fd61d283f485cb0e241724331870e0cc20fbc1e303ed07ce0f181f283f3078c0fc42cb83d20b2a3ddc38520350e3e1c2838e876b0e841da4437874e10da1e7c3a3079d10ce1d3843288770e9c21d4435874e10d2267c51d099d103e290840e8ed31eec3b447b98f761ee23d8c7bb0f611e963dd87a4835f203c0d74761901e1d823d9c80f0fc11d66407875880231ecc00847798f661de23a2c7b30e891cce40187328fff200c3ff474390061d0a3f4c8030fd120be418882e8fbf20c43ef47cf90621f3a3f6c83f0fd91f3641f87cc906b213c42647f3909e1fca3d5c84f0f55205e42b88168e6f215c39b47f190ae1fc23f5c8570fd51f6e42b87da8f53215c3d4479f90ae1e7a415c82b10691ff641587fc8ff720e43fd47d390721f4a3c9c8390f251cfe41c873e8f2321243c84813908e204a392c8470e491f8e42387e28dd32174374481b90b61ba240cc8590dd1205e42a86e88a7f205c29f4815902a14fa409c8130a7d1db640d853e8ed7206429f41af8ed606ba3b4c76d035d1d963b481ae8e6f1d940d740118e6e0042399c73300211cbe39780108e571cac00847258e4a004219bc387066d0cbe1c3832e86670e1c1994335870e0cd2268c51d09a1133628e84cc8943147c250449f8a3e127a251c51f09451036290840c8823148420843f3874a0fca1fbc3a507ed0fc61d283f088730e9c21c511b8a3614b2294c51b0a5114ae28d852aa233076c78e43bd87520ef208ec5230239439e0f590e6a1e307b487850ef875e43ba88bc1d90a5d02562d58094a15b184c8565077874241da847c56d211d1cc602f8730a0eb07bc83a507d870e41f284ec52321391076293841c89bf148c26f4401875a1002819c1ef2065112e1d7844a842307ac108426383da098a167c1ef059d0b4e0f782d288a70ebc229444d875e11321edc3ab07b512e629284b8896f149425b44b58a4a12d2817c0c3205d0b460f782d085ab07bc16a43dd87560f721ecc3ab07b10f561d583d487af0eac1eb4451875e1142258c525096112ce29284b289cf148c27344e38a46138a270c52309c1139629184e4a2030eac88050e5875e439286cc1ed21b142e60ef90b8a0df1494837482383de208a88ac84f109a1ada889c141222320243aac83f0ea9443e1088587053d4436074811a81030a6c06280bf01011d9e3b381aea217153431b51098f461fbe40787ee8f4320fc3d051078baa17c21a3c251068d3c8e0ab81929c97392c79151058e9a20da881c6ff05320712880c0690b1a0f7287fc0c5018600ba78ec51b0e2a14b2726ce4d08c2117473b4e4d9d1211a47e0444f875e113a725ce4b1c9a11a478e4e4b88c2117472550fd829a05f27e1c4611f8543ee23484611f8943e638684f9132643de0e78763902205f43dd8762885305443498429099943d634d83488a63146c29843bd808e0ef2879cfcb1d26119480445d38ba617442ae50058a361c342968667148f202441ec83f1079264e28d81cf09f214b24abc993148e25641828956948f0c441858a4693270c4c184830f1325349680290f302ea05dc69250f39a8e05c469a50059a7e34b40b98d869fa73a6c7e9845f2009266e37686f30d95113e309844e92c7266c4b14f2782aa064a791ce4f1e4e117c791444f81e6113a878c3ad0b6a1572526c5a9011e14fc126881b0f1b1ecc3c6499b93360c341818a4c9337298c1838b3e92c7266c4b18301135143be0748450a1db006c0118080a1d7162c8734efb9df6115c77150e98a4a1302873c05d0421439629185250895162e2c585870dfd0b260f482c8a1c70ebc074844ea1c31a6c1a550df875e113a86ec045010d04c617d8131010d436e34d834ca1b316d404e82629be7077c1ca40a7811e)) (q (ReplayFast.packedGroup 6 0xddc14951a582ae43828d1c6090c750836062820d0541466e8cd815d059d46860268200a2ff177c8bf519f80ea05128cdc82323360b428cec5b304c5466e30884e2a15f13dc8575199808a020a17ac12d05e9465e20787df8fbe202a8cac153021e06528c9c009015d464627b81d52315463e09a84b6a15f43248579116a31b0ad41578a2ea317446c85786b6a313114c24c51878c6e1262371c7db0fd61b8c20850b58e0e42d28c2c2a1040a08341915183a1fe0a828c0c3af075a13828bfc0c7054145f632682e0a2f701140419171803e044a465d17102891f7646587dca2e31d543b2516f824a05028b5c203053a0a6c37c81bf05f5459e2c6806907b5457e10182f693db0d944f6510f84a23c9e063910e965b1d143e34b298e661e2a592c5df08492c5e3e9872a960f01ac0fd824695fb0114526802e95db073c07f916b13252b7e2479044951b150c2a9863a94871fb440447f38fe6201a4f6cb0704a20e6c0d881b522cd05be3f588050a61052e0b78423029526360a9815520612346091812105921e6c39748cd829a457a345c15302aa00ba0a5cb25029607544c6414b82de2ca45928711029623444668adf13da07745768afd05660ab45218a8d017e035c035807d00fe2634345853110121d540a28147024e03dc58b8f2721512bb60b78adf13da07740a58df307361bbc8b78a8d0552290c05f87d1047a0a8256fc16f164a1c440a588d1119a2b7c57e82b3055a290c546868b0a6220443dc87bb06aa2bb256fc16f164a1c440a59177165a13ec4b188090f42201c41a9171029607841cd86ef22ee2cb41ca82a906c616f452186b9017e1b7456f82a0a2bf0d6c8af5179824a05128bbc1e1216d45d60ac81968dc71b8c25151738a6245ae8888146a2b31bb437986d0925b1d14414416f925a05bc0a5915922d62bf41559171951a45be0a58292a2b32c94496816f02962ca415b8711056a2bf452191591be545b632b86fe8c1b183437f516b83be1c841cd4adf85fe07ec1018adf131a049417151698dde0a828b1c15722d1457602f8082a2a31c943b781f8a2430d6c8a8416f93da05bc890892ca2531c1c88d51219486052c153829315192c1e12886eb0dde0d340dd912882df2c94496816f15fa448458387a71659448649682b716512c1e38a81cb02960d8427d82b722360aac546915115db2bb43abc251051505be28d81cb029626348908b2d0e360e5c17f831715be0e24092915d1652107c5838075016a05143a887570eaa1cdc3a3880901a205bc295515d95be049438888cea24345744c681b50362072c0a584fb0e0e446c404875522c62ca4390839700ea0bfc18b91210289458e40287a90296458c1b1835b151a2bb48b4c25122cf44a48b2c6f50699458e0a582af151a0a3c125825115da45860a6915f8d220cd28aec14b07360e5438091588a5315d4822414b8a52108c0a550eb8f9e202a0a5c92d164a052c0ec852915fa1c5487583510a6220443dc87bb05fe456e8669141a28245263769106a283080c17d81bf1a4d052e294814b21d60dd439081df073a2cb417f8317131a1c1c8a44b1f9032232e3f684a28a532ca40a5852906ea2bf41bb82ad1519214e0ac91408a532cb45928b29119614a457e81db0e221a3457e90eb06a223444668831055a1a2c54645298e22052c1b88a8d0b7a14a41b38aed0d2207741a880bf0fa201ac4c681d50a6220244038755106a1ae42768b1f0a4605640e28195023e03dc09f452982960d9c576869106a213a435c8853101a14a2465cb29125a232c15b8afc9197052c1b888caa2b3263417f831722932b7c09288cf83b201d418ac531222205120a5cb2502962ca421188ce829743ac18a8a8d055a2bf40a588cf03c20e7418b8adf05fe2634388914913d9454e14d82a10bb2098a8a4c125039e14c44048755028a44ce03587d082970c54546814b0e360ab457e5121824a2b7a467c92d0296233c3d38b28919f0c54465c2af15190c560a583150f4f1c648834315862a2c92345c0bf05fe4334345820300fe08fa35dc38f22420512345c2ff219a080c14d82a104a61be481d82fa862b0c544f6814b06e60db45768b2915fa1c4c0a681cd21d60d4405f8531100a20443d487b90d161eea346c7b7101a14c2345c2ff219a080c14d82a104961be419782c305ed0c56594814b06e62bf415b892c82972cb44f68b2522662a341c1838102962ca44c68315229114fe35084e6862b13ec38380a5039e0d4488d880710161d743a3817f034e01d4068414b86a213ec157892d03c216f41948707039e446c404880710161d543d0875d106a20bc35c86bb0dba1b7c346868f0d1617bc58f852302c602fc0e2811f0ac60e2c0e788cf11961644409853f0f4e20cc3cd862302960a84377839d05fe263407f8140829743ac109835103f6080c56f82e505c60b2c18a80f9029605f2899d133165227b45968b2509f6073c8a9837d15fa1c1c8758351223620443dc88310baa09448a6829ca2af0f048aac64d0256128a8a9c26509f61c1c0e7835106ca2bb488d91518d22053427d8707039e201440387a90eba20d419a817f0d72215404785a90b8620848a7d055049944ce4f68b2d164a13ec0e7913306fa0d4457e82b7125a1c1c875911b10221ee44188251017e0a6c8a6c203219944ce27d87072265) (ReplayFast.packedGroup 6 0x444c88d4b639a4215bc1da87bd0fc617d421c80dd01be00344e08433024e1f0c41587c70e8a2e9437885190df6148c293931116ea2d8c68481d521d21984340861f05fe13ec0a0930d0ea14c46690842709d20ec4248856f076a17d43e1882b261f149496ad2d50c454c3639b8bf9016a02a2985d089101d4bae234845d25d6307a984c6ad16f14c1e22690e5260b005c2a29044a60711dc96e53018cf643a297fc5250a4e4b4297ec47925b54bee13b8c4ca4eb09cc93a4a058a4628145bc84ef16fd4be60bb89daa5ef148c29392f5813a16d420052f38d92145a978c60905a94bbe1378c4c93832704684873f0902307c23f8d2108d633fc06e847d197e010422a9077253f4a7c3e352ed8a4a12fa975d2db19fd02e62038cbe816f02dc05c8724a5c7149433092e2a5d3149429192d8a5cf1494291852707aa0f5c2a5801d080149f6021927ca5cb01242428118a42b121c68449c1a5ca1bdc37886cb1a2626f629192149297252c4e089b909f626f24e0c4ef09ea2702972cd130a4a148c4c4898709da13ac4c789830c624b8e2628d08a5c31a04262473f8a4a12fc684472b8e7e1caa967d2cf17f14b7e02e8086a5b7149429192daa5bb181c87252db81d2113296cc3af21594b5e29292d58cc21312969cbe722022f6a968c05f07ad4b3e292852707be2f9c1f283d700be2ea24feca0509da27f2966c5a7250315ac94045ff8bfe1a44165495183d60902296c51b09ee18742968a470cd1252e4a5895112994b2e23b83bca5931c7434352c781aa1092962c05703fd4b0e14287e0a58309bc6b552b38a7a10e2140c28125654afe085874b0e814af6836908e8e531dec412882b0bea1ca23cec7e90f394aee3bc908ea5730a040fc52b78672098a95ac69909bd4ace0b8906d03f14ac620592a6a55f024405552ad898e4aac38e86fea557131c32984bea553160402681fea54f02441fac5a707e94a961f18fe2a5470b9c10852a18d361b328d0c58123414a7e3a78108a53b1984261529b8cbe470a828c0910b4e41441fa5299807600dc697529783fe0af43bfc7930efd4a5610a81f4a527412c3b852918eee1f14021857307692116387838f108a19a2947c5710bee07dc16487970edd4a3633d90c0a50f0384943528b8ae6010c0fc52898ae6490e0219242a50f180421c5243a48607e2942c5a90b8d21163dc8844812720ac412405182161d2c3e183b480230794049805100214a0e82381fea20b188c882810aa4f7010c93d5281876a425c2e1527f88ba0ed293ed24303e949ee92181f6a4f319943115243a4861dda93bc28503e949d62d4877aa4e7024426583f6a4e3420c2e1526f815e13d482c526d88de1a1a935c22b03e949a604787770e86499e06780aaa4cb01748cc52638c0e437a930c38d14fd497e26285f50cc2188a838c5ab20e2025292ec30b06222a4a92dd05f028148169028a32a4b319940a55257890e1a1a92ac5530c6d494e04780aaa4a300dc39348f38ae207da478c8f1060a23ca835c03f027641aa927c56d03f2420c82c524d8cc2131a925c091247d4926252924780be0f6a922c091015d490e3e283b4a4831e8c3ac8140a47f1ddc3a180ae8c431dd441586208b8342542e0523da45202aa91dcab124730c0c54f52378212441431152358ac241fa919c60905a148c61aa8aeea45f24b4057522d811e02ba915c025023148a639f877295bf012456f520fa41e07da913c045242d48960b8922393c2277c1ab89eea4431dc440e8773212a159c13c85eb244141ae084906b0e4d48862e185390b45487e01f810920d607da90ec4a521c5486e30080e1086d4866022847b242f03a408c52159312261c276898ea42715d424183bc95bf15d456f521183f2483e311920d90561dd2905c049208948262ba83bca40f17dc31151098c9a04ac8f19109094543be30390eea40b4814180830712fd48164aa8303146d480e1c38691102d48060da81bb032511262a683d9089147fe0f681eb0539112622484b8a3fb1c742f8460d8c22183235cc6910d7118fe01790ff0c7d47ee01f81f0a3f318b431a90d4a3ef0a7c1508255040e15728cbc1d9016a465c29851f583ba065a8f9c1630d42138a8c5c707231502f60ea807522e502ee05d80bd005d47c60a691ef8d220cca8f6c36d21b547ae38384ed223547a60e5880510161cdc3a3816901a1479e1b8839aa3cb076429851e38c9a04ac17151e183c2477e18e91d4a06f0a848a986ef206d47761b1835b1549476e0938647094147663bc876ca3af36e41158f10a3ab1c7c1ce51d3a3a608e41158ecca3a735e41168d508f4b14c48e587a51021474623784b8a39f13d42798b7ea257073c0a784ef2256446a078c30b01e1473621083d8a3970c2c092864905c5472613f82791bc1471e13f82791bad47166ff82771d9d372678882771c612b1e0ba81771b9127564ea8ac709de276a4eac4ed09f62752815d02b04f209dc71351c3826a12e24a8c4ed12a1470634790b4a37f07540a251bd8c8e19a28ddc3c11fc146e60928127153103c609291ae81db03c407681c4a36f049c8d751b5808e021a8d9c43d096146c600a801d010d46be386831583aa0c528d6c157038945e603a9178a32b14448629195005d46ae38885bd0d1e13b435c517d825645f28d4c18b01c5451e3499146a34f))) (q (q (ReplayFast.packedGroup 6 0x4bb2005c78d049e0044367931500960e842b2803d0016037c6718cf508ae17d41da87bd0252204c0f18c3c8253149429385810afe318c8808cca81bf00442b2812907ca037a094c03d08ae49cc84483b481bf004498a80de80171e3412786cf0096004498a800b07ca037e5e092ff07be333a005c78d049e1b3c025801100162064127800b0f1a1b3c025801125fe0f7c665400b8f1a093c367804b007a00442b28457076a1ef43f190470a7a14e43788525036e06f437d85ab09961cd421c800b01b2037c63e8c9118aa0f945e88045098a1a04501811318e2065c10d820106720b5c16740df8a7a093c3c686cf0096115c01e80110aca0ed43de87e3099610e406c85a70f8e1d1406f812907ca2f32094c091008a044c0b38277015d037e29e824f0f1a1b3c0258457007a00442b283b50f7a1f8c265843901be10cc09480d920ae02441f987c30ffa20ac3e387450a321f5c02292d70c3e1aac08981670152140405a81d90a6220145cd87368faf093c3c686cf00961dae00883e5175d012e0258cae801f132c1d292730faa1f5c3f3876b001e10e2396c5250a4e16042bf872798ba440465546a988b2132c2fa8563074a49cc3ea87d710561f9c3b5861f086610e42bd857d0afe1aa43558129163d012e6639315196611642fa80110ac6024437886fb174a1a040258cab07c615fc5db8a0318ba079402b872d190628a4393472d940631740f28045012206dc0de80e70226059c0cb872d059e1fd4514c03b18691cb61d2872c8feb0b5c18d8089019230d4054821b0e76411c100472d86520ce463a8c3504de41c2025d3151966132c0488525036e06f4291852722020f541eb8c5d0a9a004c025801f00be07945db8033044e1c9c64182d52066044c18d819706d60ce45148c3504de31d2393c3a50e6a038439646cf996e1bec12786f10cfe1e340088565007a1fd41da87c70ef2343c367866519362ddc622821b0e4d2dde0088a0718ce280c5b1c3e31785281e292852718ce44046684a03808a27e611e92de8feb118c68747bf8a4a149c638910119bd1b3e687803d0aca1bdc378852308c60ed43e1882b0f7e12445bb8b7d09da13bc30f8b83140617cc2fb85f50d9e0dbc3fa8c868f7f118c2b285250a4603a422985f30c451e363c68cfd262a341a3c6c24f13f2004468c8b63140e32ec2b18455076a1efc40e87c70e8a2f24330878d07ca2f1a3c6cceb19760244293878d0bc2109406480ab04ee31223c6c78d0b460f7c1098cd500be43725e4c24f13f2281c2138491174b14942624b63807a32ec503c4851a0d1e3629285270b0215fc2ffcc6922023352127c24f0bfe1e3420449f9a5da341a4e0c45710e74bb465b481987ca2ef23c6c575241517fe9768c18849f093c60e8c130bfe308a39fc567007607e239ac4cb250d17fe0488455002215842d385ff182e11dc606803d076a1ef43e387c120ae1d1484a83f70e6a1cfa2ffc5a7002249cc82b88210bfe1cd61428c048bff169c91a424f890e341c0088455091e11ec24385ff18ee339c2d587351966132c93987d90faa1e343f3928719061fdc194824f04de30d239ac5ab0aca00f41da87bd0f8e415c3bc92730e6a31023fbc6090feb039c16a473f812249ba2ffc47b091e115400881b7037a148c2ff8c351892310461e8565007a0ed426587bd0fc64a1c615860901ce0b5419c8197186205dc4f345ff890e123c22a80110ace00ec13b8cb7076a1f1c3bc80b9845a07d2008cbf925f61cfc0088873103217fc65f8c4d0ae62fe401e873f08aa1fd405c83b48feb1cfc3fb8010817327046898c1f0bfe32fc5fc803d0f8e1d143fa80af18f6024405c49c18e7e48540084873a42a307a40ccbf90e7e00440b98d130fef11fc68447f597f217fc65f803d02e64bbc916472f907a20622ffc73f0022120c68440b9a5ee33ba008c011197e348405c8d0925fe335c5fc8525036e06f42918527097e11f423684851a2633fc60f819502e617fc6778729899627e41e08a068bff149425f8485183e11b467f847d1a264bdc63d8d1d04e616a439440b9802232fc05c840319dd02e65fc8bc90066004465f85ff1a4227040db81bd0a460e9404880b91a263424976846d090a33fc60f81950bea132c06e817310e610e4037872d8fce1cba05cc011017117fe22a873e80233484008845525d50046008804318990046690856f076a1f0c41580110bea4b8c311416d948e19b2008c16d1a4215bc1da87c310561ef43cb87c713822e9429285190a4633fc1d790ad191e004460f93151a1100462fb874f0ade0e8439680db0c4a188c0e4814f0bfe0b2c16484f5099a0d6c09287f50fee1e843d88769239600448b0416d9a4215bc1da87c310561f1c3a787bd0f2e0e844e08ba50a4a148c5b18cff075e42b464781e90bee4c4c6898d09262a307c39680db0c4607240b682c9262e13ec31253178a4a14642918527170a2dac09591db016e1d963f68764a62b11c496d53139a421f0c41587c70e9e15bc98986a5262a11ac68453158a4a148c1d790ad191e4b6c28b8c1f02ce1cb2989cd210a4a148c1d790ad191e4c462fb862496c734842b783b50f8620ac3de87e30bea10cc21c80dd183e2d8c68993152622187c3309312a62b1bc437d82ff0d024c4e684848121d14c464e0852316364c3609381d50e0e) (ReplayFast.packedGroup 6 0x1efc58f8be30f7e2c7c5b98c350ace21cc393803f0d5232cc13c81f50eee1d3406e8525021605cc25f847f19752df6905878493fb27f44ff4b738f7e2c7c1168c34963f120c976487390e61e124fcc70d225521ce24392ec825304a40028bda8253037c094887291c3132c9599272825304a4632872718ce012c470848308fa31c463485630bea2f6c2018c6318da003e2d3800e91c34bb4633412998ce037c094887387be317239ac25123d91c9e06f83df08aa21cc39a803f0ace1c9c2928cb72602325411881f7253a488466148738e6a00fc393845501be149429187bf18ba331c2308cb3075e42b422690e5190603642a683e3176e21cc56282d7045a4a3a439ccc70de21bec340925919291efe1ef80de8e6b1c9c39a8c3508d2315239ac7350e4e115406f92dd07be32ca39ac72708aa117c43947278e6a11542a290e50aea101c393473588aa0ef406f845507c64bb45e147278e4e34642308cfc8e4f119c22d8d028d9f1f2c3bb459388b633e206fc0df0b25198e01284008b27149429386ce81bf1cd406f8b9b0b261efc2fa8663176200dc11985670a4a115450381f70eea20ac96a45938cc62ec411985930f0a27e4503848711c2092451c459393f2198c5d882330b2641ac5be8a070af719ec5d240df81be15ec3df40df8a4a148c1d790ad01be2c7c5b9845508d2113487293050e4d2dce3318bb1046649443ba882b140e17dc2b3930e963f1e1498a8a068e4f1494293872693f3115439ad2ed140d1cb61eb801320891aa623792dc8b27037406d85931736184c06f4663a5fe30e433180c916e609dc00387770e86001401c883f255e33542028cca8cc7149c21285958dfa1bc42f845938a4a148c06c80dd08a62e6a2bec4610c4515ee96e846f140d15e600f82d281bf14942938bb8809715fc2c085790d52281c2c9872d1722317c29d8bb101be012c3c2453b808e27e206fc57f0b022e7c3df8a070b261cb45ce857d0af614cc29d85250a32148c01a87350b2a1dbc3bb87750fc61d34415866301be2e6a331c0dd08c210dc08484390c46189409386630d1e2c7a5cfc5930e5a15fc2c08a070d52120c9804595846607da2c9c57f0b0216542c9845508d2117c3df92dd1735164e354857f0b02281c2c987bf0cf615fc2c08ba5140d164e2ca80410b261cd25cec5250a4e2e7c8808b9c8b2b15fc2c08a070d521e1439a931511c2010c5cd87bf08ba164e299853b0b2616549074c058c620e0a5fcc03f02111aa62bf85810d52281a5dccc852202315a5cdc5250a4e31948808cce8d532e6c3548bb9007e1cd25dcc7350b0215fc5be82310a6607dc3bb87c517712f5622a84be977314cc37885250df6131425f868108aa120c1da872c976314942938bb922022ec25cdc5251736121c25f4b9b8de2149437d92e09723149429383d496fb14942938c97220231625bbc23324a12dce292852725a52b1611e90e68e6b1494293873491c319ec24390e88f1b4b3c5f14785800a2f52355c2e705a1171e1ef8cb6849f064408b400b849e2862002c00500163012216c47325b90016216800b000a311400892f718521e3462485c7009630d22e3c5a904e6023c2b083a1007a1aac62a8c45262a310422b90c70f0a1ef43e387c106521f8c3a290950fee02bc2e38c2b09ea4a1a3c6cbc918891aae1d0846324ea425c863442d8022001461192e719b60f7c686804b1985093e5c884ef1729002e00880070ee6425413b8567000a4bdc1278c090016308a127d2f7051a1bf437885f10022001c3b9909504ee159c202824f085a1e32127d2f7051a001c3b990950eee1f1413b803b0ace115497b83b5049e1214686842d8a4617ac83f85c515922b142d484ed18f1093e6618c75001716a483f40058022002c12780050ace00ec00386ab085a1e369768d0c885b00440f18567007609dc00386ab085a2382355c7770f8a1e34245848d09021aaa216c5a701221e345bb8455091612345be40b98ef2001e01d856704ee02e2002c00b049e2e6c00886fd0de217c401e878d18a200142038cb2800b101c2b0803d000e00040028525195e1cb42d385eb04fe41fc410905710260fdc2fa842f085a331c2468b72979312049764bab8cca2ac25d0c3b5165a02ba5cdcc5100221bf437885f1187a169c2b0852704fe41fc4138743255e2e0e064842496fb0e943b787770f8a0ed46598cc70e5a17d44094b778a461ddc3b98743212a02bc2e38a2982ce1a9428b48e1a5da339a40cc581009a089c0ff47f58ace3cb23ebc56703e91e3623a92da8e6b16042bf86cf984e440461c46ab996e343c93f8cf8849f002c1278407181a0f7c008424f849e002a30fc5e10849093e0088c0f25fe2eac20383e51819002e008824f00163074609861f181a1aac60792ff07ca2eaa355c3df18191aa629285270b0215fc6039101181d187e61280111832158c0948c170bea11643548c0f0afe187a354c5250a4e0f542bc861f801e169c61141298a4a148c06fc46d260d002e127878d0016037c094804b25fa004437886fb0cfe14642918ba11a1e33e426588e10d561aa2094c78d049e002c06f92fd002204a430f8d0f0ac633e42fa84550022164c00786ab8b4e343230fcd0f0dee1bc42918cf908b2132c36593091a1916ae6878665193504a6330848521d1037e673804b890a)) (q (ReplayFast.packedGroup 6 0x3c545d586652471490e76785eb1d9943ae87585308f9f0fa433687cf1081488619f809922a502060438081003a293490ec33f04c5485638688f88d1b074c346520f91da0ad44a951f792a60acc4b551f18dfa0b4c168833b01d607128f6ca7b01e22a228f5c1dd2385479e8898530a3bb0bfc53f896703a61a3454451cf92d60adc476518d80f2240248cd18d123147262d08a2ca383076c3465185829629fc1888966a117243415b8a7ea04b06fc06b4fb987c60f947dc5013a232422c3dd468d8e2a1a343dd4ed583c20e726dbcf5d07ca35ea4e1cd7b019e37fa14cc665202502b64ec8299015a3b5247cc16d0a6102b676d86ef015a0e5c9308ecc8237145408d40ad9db609f454580ad1db609f437791c111f2270c18e90351bc240946db8635022e39040b889ce9b6f36dc78350259db61bd437786d125f23c2a4e1c0ad23823b6c13e918513853b7e3a192ae9387378476d86f50dfa1bbc3688f0b156605dc15b89db123607748119025235a2a8a47cc0ad23823b6c13e86ef1dbe18bc31a832722ee40d408b8de11c8205c44e182b511f1470e05f80d6a3833b6c3598f0b230b3c1c33d917988fe131a8b9c67b098d02b637a86ef0d9a3b6c78986af015902c6324866c815b09f45474001816200040564edf94623b7c15990b31565458e53f82b31439413652385309dbf28c415a891a8e5f1cbc3364ed9817e0a6a76ac2991e213b4e405882f0bdd0a6614c89d922e53ace188898a853327643778299072e3b747678237071a288c124832b1de62eac2ba8ead87be3ba25d5cecf0dde1be478a868117550d362cd814a8693151437a834905ce0b4c0ad829706993a9e0d881bb01ad3a9607582d295472a3c53e835706b629fc81a89ce922f07740c94731824e0c52358c05f07b10a664ec82988af338441f28d3885330a648b986b1080e15e2358c9171bc61bd437786d11e1a05dc55182430e6215d41dd83b71e2a1ac44ed8abb0332116490b8f008e633ba420484150e620f7c7794aa382ee08f46af80cf006602c439d905507ca3ba42018aa31df1347620b8c588af33ba42bc824307be0cac7794579847a15e2553c3e31de52a8e14b88031d75245e37a86ef1dba17ac6ec891704862a8c7698575080e1b3476f8ed9154b1ab45684aa3954a105c5514aa58e622a8e1ef8ed4922f150411e8d53019e245c210820507c60f6476a4a21807a4b3214cc29913b3276413e827b1bc527666ec827f1db90cae20b873085331bd43778299065628741108dd31d6217ac4ec86cd0c5e168456749d98bd62b4435786b31d663ab42ba84051d4e3aa401e85a701224b3491a84551042209c82b874307ee02bc26481670a2d0cae752829985fe1bd4377904d05321b343688d1d0c5e15d428a8a2104720cac2f58ab9159e2764564870d22f10cae2a08d5f00ba4a8c14b83491d7a3aec1958aa50b3a2a9a510ca2d0bd62884488cee90af30f946af42998a8a15043778299047224442f5857922c524462a086ef1abe0174951829706923af475d916312220cac1598aa2853328b42f58de31442357c067890105321f4406b81dd230928862a0805d25460a5c1a48ebd1d760cac51051bd8216468600680aea323077406b504d9dba376414b8eb50b5232448269234a31f13ec51551859462270c1b08a229d4b3b7475285eb044228b22bcc34905ce15e4951517995da25d28b9c5eb1515458e5688aa522c60d5c81a8aae86931bd414b834892230e6c81a9163056a078447c891106b6246a8b1c9d923ba2b428b0c03b257918fe8ff863ea25b43548fb50ef83aa45ca874c0c52309213e139884e909b16b442650e58ac649e2140c03b050114b6381852ca1bb08b491050c789da47026e4d1c91b9143163839190a15b07448bc4c25839e30925edc4ef17b541fe01d9276a0e300fc0fb506d83c64b0a835c03d076940ce27791ce9e5b0dac8b14d218a22431268ec50f225932461398c909a271c841ce4c278cbe309a3fac0370fe9342611391a09a0715d49654cff80864a6267ac35b23e133be238921c92c7073c4b148538a1a214a671c3a1218d200e0f388028fc3078c3f047bb8e2a1eea635c47b21dd04a60948c6a99af0dec1c18157069d332e2b98465248532fe8e98229046e3572648c08f0b520932647c0450231321e32f918e990b077c8f34c7b8a1231ea63ec64905c131ee21e8c7098ef3fc480484cb1ff931c60ac84e298db011c0414c6780f20c1c8df4c6580ce0f5a631c1b903660652224c01f025e112262fc5ad08013176288850d08a131662c283d898af1be42928133096e313603181c4881b02d42064c3d88c611a474c4c318b0207fa060c52701820712614c1d30281309e8e1813508de12da612c4ef2235308e3fd87e4983f278457980ff12fd304e1b991768baf175c2ae4c0f816a173c208461fa54e169c205861f0b85302637786f50d95301e38b867e8733077c1cc4bdb829e2e925dcc1cf02f92ec60ec91ea974b073c0bf4b9f860a0c0c4df47298e1a46f2289c513032905be38681d502de476a354c0df036e06f43548b9f26062fc467c800501ee101c0ca80051a0e05cc29285230a4e100c3948ce6973f1aa42e380de973b037406d8c8697371494291860708a51efe02e80828d532c7c3df86a919852dce304863690e700fc83681f68d53) (ReplayFast.packedGroup 6 0x470c1958e1900ae160c06981ff208e1dbc14b86ef03c20e6c2af8a5d2185317662e8a8aa1831e7c1714c5d98ba08b40f091c301a61bbc1cd8ed524f2011c4b38a8900d61bbc1cd82ff0dea1bf438881d5062a047c29881c51012488441e8847063215dc30b866f029531760f091c30abe317262bc0ef18ad317637781e107363b541c580c924f20ae401889d38f221dc40fa4579810215e410a9261010215e48f88a8b045608b411482b30bbe2aa405f8aad0e2215148fb86fd0b961be40ea83150a6206ac08f81271012201455587cd0fb643041f383e9081e274c1df83b107d6077425c840901da3172860caed25120fa22bcc0810af209e49674579a3e202049678a41231a40b414b922104ee09d405f82ad0af2177c52b8de9017e157c19580d51c3243041e2858303fe411c3b7808714bb00c40fb45798dea172c06b81c703ba271c52f87110a6244ac4058a5d105e17bc2bc8403080e1392977c03b2452494a975c03b000248a691481f4a5c73a0c1f18e9c833b3cdc1f18f3a830741e41fb4181830206740c152d5807e07d2967d1631459498613c902d04ee0a5c6f44147a4c23ab20a1c147033e050a963c3df1c314ace0d2817ca31b09d413c82771c11440e37a86fd0dde1be48c69102a4df13ec4b190a7030547c675691f124c32a2c153892aa3e30aa415a890c9d5b290450e82af120536de0348d1c815b3ab41578910810302040568db703ca412e14b82409e03131c262846b09712cb659682ad055e248275dc15b206136de6db80ad01021bbc93781e51d760a5c967821d10293af611b821d1d5d36de0568db701013ab60a588ef061624726dbcdb70dde3ab2485c90b055e29d26dbc2491b6d3aee8e38ece9b6f022c6e48239102b205452049a79a5637f41f28df49223052c56e830b1315205615682a9146d1fa63f482a50626269a3f4c961062229823e5c06504211dfe4888f1084db36dc7c2426b855a0aa42de8a6483cb09b413540ad815a498404085452566084c11e92c7019201fc6e492cf25c60e2c1c88317063a0cac06992d523e2015c0f283ed98621dfc15f41e581024b3c02b8dc90b0207940568ebb0bd630c475e878320961f2c3f486fd2442071481583a30a8e157c262849d207a12a41e7809d1e023be4070860108760fb440a52e3810202b493092b3258e0cac5d5902b25a7034c06a807f047a1bf49108ed925a6071235dc1d30d754b4e2ba8547080e0edc60484bf207a096c1bd52cb876e15da963d261256602b4040832b047a2eac02380830dfa177c91092c714994ace056926101024acc81592d306561be426384c5259615dc8da846d25b7016c25c4baba5aa37241ef8bab25af09fc6ed52d3a056034c06a867b25a54b566ee827f1de54b4e2bb80470a76430a967ceb104fe374a965cc27064549e605f839124f14ace0449260a4ef142c3655261810249842a09277048549fe0b1834ea4c349845928081015a4b2c959927f054a269c03c92c39a9e08846ae527f85fe0d4453091c114e149865928081015a49fc9659260a31b01948c65261a5664b0c2a0857724c20f740ee83270c5e0e0a93fc081164a02b493f92cb8722470a93fd27f0aee4b0e15682a923d6297c4e383b7080e372452c85eb09f23c3295ecf070bd63c22830c64920c242b2959c54124ef0a5c9438dd49d7737242f5826b9d7609ac6f14dd5a4ee09b613f826d1ba9366e6d78d9b1b2148860dd9221053536866d08dbb07be366294ec16302b20e02855c067095a0f6a62bc33b05a92cb657d82ab125517b657d8b230d1a262a1eec5ed165a177c37e83dd2156007462b45ed8bbe17b2596c5df0dfa12b462c801d018a2cb294cce7b187a3a7a937ced50111494678382211d55490e33d8576a41f017402d82fca3bb1c348a9c1d50a61029e11c8f0681032a2c0568081014d3ae676092511aa1029e37780a71d5b3b545924bab9e223ab477940a7a2a6490c5d5908b230a17ac6f080c904821bbc37c86810c5e15d41bd83831dce0ca40b3803d014e0a5c75c4bab84920cac37786f91e223bcc2cd83df1dd215d43408bab12ed454e92186ef22c63b5421284170112483c93b926f0bd6357284cc1250629425e84b880e98af019c596d15321320a6a2f6cc5907aa00740628c5722a60cfc14d4081815a47741c5808104262cb411e832b0bda17ac7788eaf00ae160c59280c9206d1e1e3c381fe8bdb02b48ee8081165a01ac18e831705fe3c442f6859b12ee2a7c0928315159540de0ff877f05712cb61c891c31649020605691dd072240dc04085eb011203240698de125322cb40239279a5be430e04390c18dfa49e2596c5771dce3c1c86090c31e163904232883f165a338a94cc0d307221bd437e86ef0632211c94c91b524f3007452692791db14a662bb867b1e0d02060408088a06f02b48ee8391238640da8c6c2ed042140de81b85eb1aba483c03a918ca06f15047888d5f047249dc2cd83e5082e4a1c1ea83d9145e3ba478484a5097600740628575206e3c0451281171e2a118472151dda3ba02b2040c5430dfa3c4419580d51de60f7c77480470a7602028eec35123b94a1e20b806907b149fe33d8326a4f30cfc8a952779e222a9c6af526f846a01d448052619ab23b8c1f08eeca4a30f847614baba48609041018baaa4730c144b44bab9e22)))) (q (q (q (ReplayFast.packedGroup 6 0x32fc11a91d2a697187435b53498a1613923b1c1cf09f21d8a9a3c3c115793cbe25b8f2f0961139e27381b90971319e0928c66a68b07540929320a6871d745dc47dd82561f729a0c1270d754cfe30e8a3886631a44198533d86be0c44418533b86be4ce6188868c8fbb0f0432687dca05b131481684c6a66f04949985335845a08546b25333824e4cc63838314a65f0374439532d88da12e2995c36113ad40b621e929a843f08e410f822b1d5d079681681e481031754040532983aa14b430e86dd2189060607f81808ea7101c2bb472b8e5602ba09ec7530279496e92d8668a64f0bfc12453258e1a14c22e4c5c902951d8e3b1852aa647429c2955321a22614aa98fc0cf15d94c7609a82fca63708ac72053198256128298bc9eb01fe2c3a989c9cf01fe2a0a87bd0f722354c3e18c868092172464154890aa613277407f8ad8957f2b2c55f93078e221cc24a1ca75054e250a1eecdb707b94c1659180f115b94bee18b92d384060902967c70709ee446a3eec7dd08212cc6092834893330c44346834901e20d4c08f8999166207748d6528787be3a7a934c24104062cf2060c1dd018145360938b49224f3dbc0a250d389f60d8480950c1884e03dc24c4f2f825e114273fce771cfe0f7c7494ee1a29a09025a4c127169105ee0d2817a98fb049463e4ed3839e0d648934e1989ca137c0ae90de8f9f166c0ed87ce9bd31c343d24d9b93322cf25a4c3c113e7191c251499993322d244f9835d0d191e960ea87a498bb1c442984b59a1821d424d7c24304060c8412442bf955a25ac0ea82be8af3470454d42bf92d62ab45498ab10e221e920ffd0d31b3507f62cd92ce833b0f941f18ee0810315245928de90dde31742bc8ed5047a0e2c2a085df0d62067404081fd04ee09e4064821316b226bc15f878f208e07fa5acd1e116b137a62a4808103fa09dc13c85790a82317459285df0d6240b414b824104ea382493092d31c4d31762a480810af207f4121827904ce3cba0cec549010207f413b826704f22c940648579042615040ce8ed30bbe4a1c1c582bf0f1e411c934823d0d6237a462e8e18a5df010c1da52878a9202040fe8275033a3b4c17f85eca4d3090c797c2970a8235ac79d83e3250e3cda0ceced3033a3cbc2a4857903fa0ab418e8af8a3db038c09b4f2f83fa1524040827704f22d661a68e3094bb0d0c0e2419d9da60bfc0fe82ad0a9202042bc871114ba0c7418d819d048601ac54cc315024a2b5a52eced305fe152404081fd164a15e437e86ef14ba07841cd80bf033a090c910806b038a047c551419d8bbe099c13c81fb047a081414b8a9918b2067259fc59b0f9d29760ea871105fe0ab413c85410df247b429888090bbe1d5452e82431db201ac35891bf024a049c5ac8f2f0b362cfa5acc59b16b147b60ea85cb0f9d3b4e0fe854901023b4c2bc51d18c920c2c3364ed384820a5c81647cf8e223b4c29843498e2a0c520fec1fd15150cae07781c483fb0d242a4857906562c9404081fd0f9d44ae0a59065150907f617f806b03fa0c6c4b38a8920c72a8c79ac12514f507f62a086f90bbe1ac411e8ed90e260bfc0fe897712e6166c0ed88f90c92191c4b48f2f12e107f6389823d05fe01ac0e981fd1596166c8328abd1e5e2a6c798c649024a418a797c23d0a92151c94d813505fa03cc42c825b206107f60e9871305fe084c2af90ef154614c401f811f024a048c40481f50f9a1dbc82381fd069a0fa479483b1098e13148e885768f9f0d242a4857906560bfc03587cf063a0c6c4b58a93024a2a8c55647cf8a922c941a4832b14fe15e418b82ff00d6032410980810abe0ae43c88f2f0ee225cc4bb896903ea1c442cd864900861f3a797d1ed153e2b2c6b4c12515471c4418a45c981e229ea195c5490af2172437c86ef0d0215d404082410692084c6b4832b154617ac7b283df1eb935a62a485790dde09045928ed514fe080c4b38803860629ea2e4c5490af202043778b251daa0d24401832b048207ec03582130df217243898aa30b3625dc5658203062a049454f4aa38abe3e146fe907f0ede415464882971e5d17264b58ab1155a1c2c2cd85c9235e1a24549811f098e131425c8c2708da15da401c6ef164a3b548c2434986922a2a353c6a7102d0d262a48b25019215e4040855f0692084c121912b052e17ac6b492ef1a6d0d2697d85490af2084c0408b250abe150437a86ef006e07d43b7905523861f440ee9301048644ac94382970bd64c1479a8575080e100c3658803070649a41a48aa31e613cd670792691e694c161d8924321a54c063e892fd94ba090a694c4c7087a1312401ce1b100634a297dc549049215e297cc16302b611426f8c297048537b609a82fa9a5334a46f683e31be1093e240824ea59f1c2c2e452c7808607da3dfc0470f7d07fe6f481ff1c314a0e941876ea58b323c93cc01f010507fe1e283c303fd3f8e7e683df1fc5498671892c71c2147de01b803b1a7144ae2ef8213048607ec14b820518b2359c895819d153144ae01d81f50ede415497780cf1b72367c1ef88031b2e100c6d24d679c6234e41f18e18953335ac14b8d66952b2a5454c83c1181d3fa66dc8fd507c23fa22e0c5c10ee5430e0ec8531208341040684c5d8b064b1252ec203064115e604091f10af2317413b8279205a0a5c6f4821503c2) (ReplayFast.packedGroup 6 0x2c9489580bf0192175405380810dfa172c335877d21aa17cc0378b3d1b361d8c4cc406f83aa4c94404883d0e1a146c32480f10f4a02c4334806f186216641f68781267603ec848477d91ae4ce44cc835d00d6464443b466b84ea177c04085d90bba1df40534275952a09ac2ea80a70fd20c9c13a85ec84d702040538b2522562a5413581d5264a20243f682ad0bba177c2e586f90cd60bfc18592d311aa2cd486a859b167e2d242de827f16722aa45a0466b83aa029c54a9325101220f4156870d0b9622142cd8b3f0cd602c42de827f0c2e2a7c5a048858102029c592912b152a09ac2ec85dd0bbe1df637c877d098a40aa135c1d5264a20243f682ad055217742ef85cb0df2221452b859b167e43545a4826b04fe296c554caa9153f2a7c6044aa98c0e18b42638132953f143c2638e24952b2c943778ed505fe07841cd80a7017e1bf43e8806b235e047c0e29221052e0792548c29720b921e68e391c484f721e40d28a9084eb029c13a827b1bad2a4607f90f882db4c94323816c948f0abc431488585520ab44424943855222020a3cead0552051a485c90b1285068637c813503424a6c1d590d503d607bc17e41a18bb2177437c83af034243540f582fc9007200c556452b89f203fc0e880750a560cb440381a5268528b601083d893a30494324925a91370ebc1d5929b1135264e4e7835514f925c65478a7f21a6273a4b6c3571521245686989d086671ebc19948a18e1a2282489c1b1073523e61ec929a912b075429648938a220662436c1eb03de0bda3eeca470cd51f3e0e4911b1012201c3aa875d256605022edc59b0cd5175e2ed85d68f1f131c837476380d646422bcc6f90ec5029e0539328865b13e407f852b057f444409f419f9d2a17ac74940a79512259c15f832d225602fc388819f014e17642ee85df01021be40ea8c5d10121d543f68579024a1e3c3e78303062a30a403591910fba4c4c542862b13251f762ef80bf2322177437c93130ec712ec3b147cf833e29fa3c7c125112a15748ab83af0756224c44d84b1060612ec18a8c29113201ac07f919110d915e6895888d21aa29ec37786f904060c6c17b86090d010afe38880a70bb217742ef80810df20afc0ed8c5d10121f3441e85790f1e1f3c4bb478f92d20b843be896d12ee01ac4b8859b223d15e60cf82bf03b63174404883d0e221e3c2bc814b0f9f166c516478f8102177c2ee85d9057e029c37c82e10efa01ac0a581db18ba202441e87110dea1bbc2e5859b0f9e0c4499c90650cd60d4430b86af0d9a2b022bcc1db18ba202441e86f50dde172c1e18a9f0af2166c3e783510cd6185c357878e8f3f0ebc1d5889b2536223a15fc19f12d60204196819f1562177c55485dd0192029c10985d90df2075499288090fda20f45a48aab0efa0f0c15f477d84060b8409a86b105fa068494d432d833e422a170c203048503ee32481250622074c1c28809100a20443aa87a1107a205c3dc8141028a0b8c1708a2d071e03ec026832d18621df4165478f8d9a2a823b1c43f026712d4258813307b10f161d783ab09610f0e92e923a857f1c4415c8a93057e1e3c07880b1208e4aa20d0c1ef075e184c2ae419f9512029c97d85d90bba177c04085cb033e47848ef831d03662ad40d0896d12d2219447680b507861f744b843c38dde1be425c86070d0106868ef81c723c21c442988809100a1fb43ed81a10786244c487915712290f0e54a8a8522ae2a020d0d1df038e1c4429888090eaa1bbc18e839706a2077c0d991e10df212dc25d9313034204fc03a890c8343069409289d10ec62a5a0cfc6ef014e17542ee85df033e0f5426281a112da25dc4b8859b2375068697d91b903423b5421241a18e220bfc4678aa3226624320cfc5dd01021c4405392fb0dde0e2c10985d90bbe172c37c909f05fe418c4b6897712d2166c32480b111f2210c41d81a1033e07643d9879f08220b8c1e283c3206d427e1ce895103662ad425c84b7075e131c21f855ca0c70754388853110121e8497d82ff14f60494551806b048607ec8e5814a960f080c82e4ab58d620f64102823e91431e9458380f090cb2194433855c912b225444b855c913f227c450855c945b0c1405840a7a652029c8b149938c9a04ac37a86f90fda1e84881487983aa03fc88989928cdf427c7bc43dd8d26054426641499de20f8477340a7a6522c943778ed5014e0c644b3814900f22a243778ed505fe418a0a4c9531456287c38881250cdd029e9948081164a44ac2ee86ef03c20e6c1ee8ed50646052451682ff10f2259c2cf84c50bbe029c7f09347156928b694d83af087e43520a4d3290bba1bbc59281e107360f7476a8323098e020417f814910f317545168953145621e4517859b0e22075447c8647144e321c94d843f098d47262cd91c8964b1754592517d84563c1a895c1ed03d63b6255fd17d24a1029e05386ef1daa0bfc38881d5157e1674895534fa626259a994c5d5151545f611693288cdf1bbc76a82ff0cdd440e250917d084e0b0c30a466fa2660c520a4ca830292052a053c22b014d052637781e107360d4476a82ff0bba167478382151e52440c0a4866ea653085479446d98c0e18ea337ca8912ce4ca454790b9262643e44e7466b8cde1b64335534d8d9218e243cc87910f643528e9c50f1811246648c8ace997f)) (q (ReplayFast.packedGroup 6 0x4da6022915ca6cf0fcc0b987d50ffa14029b2c4a5199149265f5936517ca2e9c2a6924881730fcc05c87d8a49349245f747f987e21fe461150538506414a1f9c5210a3a0fca9b2cbeb17a62f946778bee9847147428d93648867147428f85f5086513fe28e851f0bea116427f8c23086513fe28e851b0d5a116427f5087a10e02ba868c51d0a3e11742fa90d1101d4d9635684fea6c7010c5eb50d1a1a210ca1f8c5210a3a169c1f853618426021a9afc23120e14d760038bfe87e702441f9535b82e610d46118500a6b305cc28044358a3a147c06e8434a6af0fcc3fcd0570ff10b2630082c8a34b14548d253558e360e5a94ac5732529290e330861d0c724042251cc5d1486128a9a9c6290c5e175a9a8c6550dfd4d0e32086f905c607ec150406980d24d0a6aac6530d0106767068e1307be38920a4cd55033a05229a3c90300ea25529a1c58d07b135566ae8d5507be355a99dc07900ee23ba8cec34123394cd630682d0a42315c490849d38c3a052a305c60f0c161bfa15dc9d30575181630286030dfd4cb611e8088869f1a6c1a75329821e044487f4c9b99360712992c6510c9e1572990c6470cd94c4e32984bb0cfd4b6e9579069254d27ce09389f2a5871c7c76a519f83a2467a960c71123c94ace38b86caa55317144968000a4df194c25b4f2f8a8215140998f2f08a2007c1ec526987aa2ad4930c5890dfd49768b382a10bbe2ad292dc45708c6401a928d1ff005e43fc02e82a0a477166c5204f19842a08a478c523983d60a8a8e3c541208947167fc90170996401a8ddcfd108b63f12845d08b151546e62a6863aa35f2bcc541835315c93ce679c8fd6945b154451651a586ee1b4a8b1c371216544de37a86eb0be1043628786d2820f1aa40084003821a000c0835133845641fa5cfc5a704f248d2528c3ab173d265e1868301132d271e4e38a6506b629425b0c7110e0e2d82895cb8b172a13d4509510389f213ac5064c7d8ae6440a47ec1d111f9195e1858c7c8893195c224507f8ada41fa6f6c65f1bd9447e1b791a491a304944684deb80be4b6a6ecc4b909892e7e2c2855c857f075415f427d802e007c0434273973e09f41398dd904e237aa139c28504e5444e04c834301de0592010c0190042021a7f5d20d0c4d106e2c2841b0d613d7e37a86f9097206e427147c18ff61f0279cd00708be3a7a6f7c7130d7509be6f7826e9d6f2cec18389a49397272c5304eb5943e28ac4a980f1145d1df60e780ff0ef909ce13982871d6937be6f78eb704e6377a137cf391c4e09bc7844efd80f20512730ca23238228aa698cd3107be34da71fc3e507c23faa6d5c46308ae36aa6a7cefd1c7e1184787421f843e4cd496142239ca2398422e8e568433159c80c42178432085c6ae8d4f044a354210bc2230462085c6b242239ebe35e210cc2190476088c1178eae84330864888cea3044e3b3210cc23304323c62881c56b0aca3c427bac5670ada15cc7ea4f5f8436358a7aacf5508d2117c7ba4f559ebe11847aa4a5394a635046a2845d1a99294e529846908be36aa529cd9908c2363a4e5ca5306aa272a87cd29b09893cce69c92c11abd37be1388dee9dbb15b42b08f068dfb07bc37e49f7850a44f2079c61301e525364a689f6966b0f0c4b54977878648e44bb49d1898e4cb4262494f861627424a3c947129d27de59a89f69d17381c1428eda973f3824799826f1db91136076844c928f0c444a34b33973e2ccc18889969cf33a2c22e8e78a1d7053c2778bb89c2f0f8470b50c384a60a324a6cb3503a607344a650bb898e11042624b4b84a20db414549f58d1e053c27a84cc929f27d4181894e90b7258c42d88cc96672e7c5a549a193420c0c599504d8e1a413439445078a0e1b2a197c2c3065d427e30e84f72315426e1b98292a123216494d508180ae0802832c4fd226d255e381895691fb074c0e488fca0c7076c298505d86e642ea820c8350d691bf637e802e92730dcc28790ba926b410488d416d8e1a05b2079c0f308a124c60a58921062223ba47bc063097123c647b88f106220c2c49848f7927223dc1818934a06f1c3403a88cf0356430a812c6f50dde42027f2c50508a6125a4cfc50f0c75252670983e31c49139e37a86f909cd251e4a48305128d26464cf830513213cee7b0909b1ef13cde1ef8e509d770bfc76a90cc8dfb1bf4075832a9d5b095c04f4dd582be3aea6e7c713071d366e1a882929b0b0be411e82fc87cf43ac1f34d6b808600fc73b4c318e1e0e3a5d5c2e704852d2643b8afa967b3dec2f58f789673110425a4b3583b6073c0ea8948964b43343444ac19f4a3e341f28d848f9f1c443e74ab58b0a0f52554c1b320492a7e7ef900907c636b254acfa51f220f8c6c24a579166052c188886a93ef26940e489f6933307b414648d78dea1bbc28386d091ab073c93748858c6a3022222c6f50df2156430a8445005d21de4f5835515d51fa67f283e11fa11e96077833b059d018e03183d884cf375413382791e763cdc1f18d6a8923124407481128efb13e4990476390b20be2335c1e5014d166628291f287db016c09b40fb975609dc930406f829603ec03785d5164509d613c82771b9d09ae07f8a3880df052c03785d5131603ee053859b1b9101be0a58a9504d6175413a806f05fe0c2c188926880df09d41098a9504d6) (ReplayFast.packedGroup 6 0x1cdc408875b20ca22ec28288c7176223022a7c86303964ebc2ac85470aaa153c44188971146148405a879f25f6223c44f89631022219435a886690cb0eb41d7814f029a22740b188908f3f218c44188a309d2238c431887b275e225c05a8521039615642a385550a9e033c44f870712c62024408875521da21943cf822915da2264282889d029e1ad4447873111351e7e1d58d570782319c3cf48e390f64ebc44b80b51146072c2ac85470aaa153c44f8707126a01cc4334883a76a218c15788c8854f22cc870886311ce4edc44682a7055e238a153c863277222349de90ed276e4ef405281cb09d2008c2a793bb0632239488d88070eba3b4c15388752546087c44042a7854e220a9ddc559005a00a42aa93baa77b156401680290aaa4bec9ddc2d310ea098c0f253b98e3600a42aa839706d2098c0f2888ca76f1c6c88348e7a13622ca472d3b711ca1c4447353b78e161c3447153b58e42441a8eac1df23a94ad61d683af25693c663488f18a1c30ea41d68408922744844b148db855e223243ac71b06d2244c870487190e213f427d88da90e321c427b8874878b194c1e253b39f3e3eac22b8f8ea7630d6c35c53af8bbe0eac1d680c708394eb6011801b01054eae801845f1d314ea61d483af1ff63f2422f8e90a30305648c053a787c63eda9d2c0c70da94e8e18c8396a7430c6432a82f9036642829cfc5410a9a448a9c2d385053d4e761b09222a7374e6c77f82371d8d4e6e11682291ee148c69189222a733107c034509f86ae427a9cbc6990f0e11429cac50f093131668bf8c5905414e4e37f84d9248d4e460f090a0a71b4a247ad4901a71a2404034538d80be45fc62c82a1017e0222923c60b08a13c8e1b58f22a46f144481f4ead82be3ab21f3c7110b360f9a85ac3570d713c6627d81cf21693af638b86810d0e18c425f4ea38b12194c9234de79e323af47514dd39ba6085491b4dd39bce08b46e9538b824a0c2c8df51eda3da0e6a95cca7f121a0ac450e491992322bec95c892a970328e415a89229233246449082b5146d246615982b71205242e485891894bb0bc452e4b57a62e262a500ca0116ae2dec8698b80a7131bac30a53778e2e1a1a9aad0dd000d49562a19254a67f46741c986fea63b142c08e4f7595ba262c1818afa9673194c59c4ee98df21bbc3434c7d9eea31f477485611dcd4c56314862f0ab937ce1b88df285330a6480752b9856229027b7c127028a3dbc24f52a18e364a82795cf2b044208b47584f2b9e220854795528fa12a171291cc50f09353c9632984b49d533aa411682151e493aa677b82211d5142462a99090a46f08846f051ed836a0a82751cf191d4608847664fe59fca126a78cc22d1e3145b66f081731c81453e11b82291e0d449e093912713e5440605f82a0899b053c266490188420222476c0a70be101de03b890100f223b203bc07700ea254a86bc65f2639424612a90d6a0ab104c03450098e9a000a7ffc203054105fe0a6835b02fd1fce848908c899b073c277852f0fe613327aac5430aa618f276fd0090bd6402a68cc46320d5341e083860499fb14948b64599887a1662675c1350cbe423417e8cd584060c9a65dc5f501ba48da652c0e3023132362b892b898f3115c634c57320d51ad61c481250ed1186e30d85bb0d69133e88d87f3099d31263908396983b0dcc9aa4bf580d2321a5e3c5410a9a18f25d1c71f26ed2d3e269844a84473d541114b35a67e29124bbc0f325350b2607082c892af47b40e2428185022cd23d5c5730ace3d6a3b3c1ed24710cae096832b0e67195417c47278d16064a2ffc56d24e241fa299cedf0eed146654e830312e90f2e012801502250a061c5897683cf038c64741699d2a3f3422f8ffe812b074c0eb88f480ab079c047872480a731249c585ff1976014c2018cea80a714cc5e385ff1976014c2b88d192426341a029cbf5012214cc5e392ff19aa0e8c01d938d03c607d43bb8005229e1ccc02b8055183a014c68c40558e4e0042029d389271a00ec0fa877510561ddc3a6876f0fc6415404883a303c62e8c28c8527229e1ccc140921f02161894908805700aa014c65281c902d21cdc3b381af100a1eac3d1895723964a3c6468cf525d2025467e8c79086e0ce41e58b4e983b1ddc97f8cd5074600148a7873300ae041a2ffcbf500764e342b981f50eee1f141da84550bfe346496e8cfd08be00122ffc46908ba341c60e931519f914ce5fa853319aa0f8c0084533845617fc01d938d0a4a149c8808c69272233ac97b853318f14e4604883a5019e17fc01d938d03c602ac39d8725229e00122ffc5250a4e013402785fea71f0f94008538d84ee2fd28a7c0dd01b6453a9c5c22d00214e262fb85f5229f32349748cfc8f0f18c46034533811e453c29a85330f0e09328a7c1f525061dbc29c914ea5074a0c0fa53878e4217c29c2c0c700d1462e27d81cf23154e0e03a813ea703194c258537f8c6618ac2ae537d8bba1bfa9bdc50b16d505760b0815ca6f307841ca537786320e629bacd0108be33025e5ccc124262f2a0aec15d005d41861859060a6e7147c28d8b128a7f148428d8b0282c7058c29f469d8d3a1a7c2ae53718a3a147c28d8b84a6df148428f851b07f22da29b6c77920fd4dae28d936b0a3a2c6a9b5c5210a360fe4581515d808e4572682c4631a09))) (q (q (ReplayFast.packedGroup 6 0xec64648e38ade346246ec56726bd02560ed809491b71c545b048d980361d9c87f48d3839e43da468c1d9126911162ad8444865b072419648cb83d22342464c38b128d231e0e4906484f71c3413d45798a9a15e20a3c265028d23062a688f891670c2c85648ab863a223a454c1df22e91d9e0f581ed1db21d9c21281eb03da21721a7c34f06f11d9e06385df0ecd04f60e4813d08711b8e1e086e2912b0c74044488d894a459a441c4bb24dd220633886770dfd21be37c86ef0cfd21ae328858e810b011c0424863844e392a279c4f309fa13e45c743c786b62bfa1d7c1350cbe3c0464343ab875635f41f18f8e87570f841ef8d888053006c31586332259006e4638895111a00a443188a900360acc014401b80360eac45991e111010eae437886b11521c4444183ab075e0c5484c8127078d21be05f8883238201ac8c8886f21a60d544698b4b1155225644a88c890c722a415b8862912b22a400d82ad112a2302464c9431151230652388a8917f0c7460e48a99152232245dc31d048122a644b801a91473d447ad83e31add227e6b883df1af122761f083e51ec5220e441886a912f1c748834895a3c222ca441c029060622a4014830d05fe4b4c440402d8caa0bea00dc02d098e40ac00d476d8c921db23cfc649060a19a23b6c30b11291ca634881db213d1866385859b20c115666c98d9d07be36ca2a3c50f081100b601690e0887707548f344318e363b52016c50f005a234a1a3cf371ca500b643580290296151c22a8559005a0eac1d7831103a6231c869876d10de2024408843b0eaa1fb441e87b9118220c4276835106ae22ac0ab8431117e4a6c169834688631c0c0938729261a476c99091bf0c3210c22a3c5471166295c446814b10d6074c99e87b7101a231c3b6d11909da434c460843b10dd15ce189814a8a8f0e2c0144535817e3ffa21dc509230110e61ad90fc886300d406e90730e921f8c21b83e313e510ae820880687df06f437f43c791524a6c45f43ad8452087475543a98ae64b1a17bc65505ed046e342814a80473e441ef8fa48037220c00d8023010e084c04180c902360ea41d583ad078a15cc02181f50eee1d0c1f783df078e3fc21f7c11b07560f1402180c907520eb47ec83c7a55e06721e2ceed07be3c1a1cfc51f0a3a10ea08dc02d0752006c1d68fbd1dc6046c22a839f1c1a00ec04883c503f21ddc3a19086878b0ea444e439f87520eac7da83ad1f7a0ebc7e08ee3023635ac3cf84550ab2151c1cf83a9075e18ec1e28169117e0f1c215889682370ea41f78fcf02363b8c29a8431091a22ea218c3a903c6220c011801b1ad639dc218876f26c247ea218c3af07523f040708601075a3ef41d58fb5073e1f8c21b83c90e4a024470643ef875e0ea47e0811b01c23b8c1d68fbd07563ed41cf857107de39dc2188f57087207cc1188fca88730ebc1d48fc10c021dd441590e51f9510c61d483ad1f7a0eac7da8883073e280c78f80571c1a10be0f1842e82370ea41cf83ab1f6a0eb47de83af1f823b8c7a0811b1f9e15c40f18559005a0b4c16a929b02c622fc46083c908623834217c03b012245421f7c5f50ae2078c01f87e101ba1dbc3bc87e3086e10e41e383c90eda0fbc392411b875214d408d8ee31ad6156401683ab075a0ebc16982d52536058c217489d8ace3f2a44bc1e30ada169c8ec81f8885f0ea477181e3075e3f041d68fbd07563ed41cf8fcd0ada169c46088bf03f210bc1e391d88237156401685470036123408d863c8a6b220c011801b0a6a020a438c57324f914d644e83a9075a0ebc06485351dc63bd477d8ddf007a024405587450f8e225c835453581922274441802d00460ea400d83ad075e021c109889f1f7a3f0426588a310e2124c08981671c1a4bac0008535116f1cec82b927290e3236495a918110e22372451c3af07523f04016801b08aa116c08c8e76913f220c00d8023010e084c064802d075e15cc02181f50eee1f141da845508ae1194744811502ce4bac70e489d805a0ea400d83ad1e0a3f247f78573008622740648e23012202ac3a287c7076a115408c93a8913b4eb4441489b8e3e42ca44cd39d2461225e2b58f08912300dc2b6927103e9223e38f839691070eac1d481fe90f7125c364849290cf123420448658ae607d22c1c58321011e7e1d483af0eb739347e78e9708be40022aac6f30d9900a601488b300360784011855523be021c3e84555829621ac011801b0fa201ac04388c725f603c445442a7897e4aac25c40299166438443182a700524ed443788c90aaa0ad4440455590c623240ef84e92172477c469814b0c92236c38293af116e173c29089ed1156231c9018805222d153e6f98c850e3e0c8a014c2a7116621ac01490b910dd0d9e0ef91de8053153c43193af005215541d583af10de234c44688b71152077c94d92fb117e43b444080730eb6052c18c8ba31a260d9c46482630b7a3cca3adc07303a20c4c8a6454f90c6156401683ab075e27b416a88a925364bec9d088d3117e22040a5812700e60c4c99888c6854f22cc8708863054e153c4f6886b0eb622a42ac802d05aa4ebc1d583af25364bec9d0879f00e622023cfc1cb116e22ac45f88810296148405a8387029a049c18988ca8eb721ac2a789ed10c64ebc46988ab024a0e240e5814d06b622dc29080b50d6a) (ReplayFast.packedGroup 6 0x164c06c8785091e121c29d40d9801e1bec0e08003020e07ec17d80110386086c2b3859308aa41c490f877701b21d345cd8b9d0c121aa2001c0110386165411880030df6003c37886810ace164c22a927b24b2331a2cac0030022070c2b3800f0b26115464a8c9f00864bbc3e38779045a23ca001c1c3001e2e0c3c28003193e2f744de874b0eea41b464e400397061e142c980110386159c22a823111ba1ddc3a6800302e616546004b838b261bec00786f10d0200442428b638b56052a50cc48325c126f6007859308aa14942918173007204144de80dd193231fa0e1cb6303860044007859308aa2ebc6178c351706315450c8bd9000a05cc8729009106d2e0e9098c4496c700440e18baf25fe281e1ef8c38937b164c22a80db021126ee97f8c9692bb164c274849325d2322a0e1c1c30f0a132c29284c5038600443c2895d213e132c007859308aa148c2d589bb137e311468784ed1fd62dda4aec0110b26041c24382270af5132e00785930de21bec92b86808387003c2c986f10df603dc265895d038649b434041c381ee132c4ae92e9036e070400780350022164c22a81c30a4a06f42628c8b1936036c08483e50e9a32dc41b93031a1e17dc872495d8b2627049c78cb3090633e2265c06b001e03dc00885250df6109c4e08107044e25742658a0716c63af44de4b638022149426292e707c63342503c593271e32bc24190a892bb003c08381fb0a46091c4ae49c1801e164c27486f10a4a1bec34084c50929238682b87e311c11e3681e84fb09da279a354cbf901b20b4c5ce427184e24a122bdcc450b26123c29dc59308aa0ea465b4129801e06f40e181c1036e326a025c1c3038206dc0de89c0801f04a40fd800f0096281a06fc0450225012e00781290096280c5b1801080970044094800f03f6164c27486a9092a4ba40258011213e1e14007859308aa322c5f88b8301b605cc2d0887280973114007c1290b2606dc0de8011001e08f429d805d265a280c04387851a42108c3c6817313d6167c4e2400f825207ec00880df0af6164c5f3846d07c6012c2c9845517a22f042b185f51752100c5e6800f17792f9e09481fb0022037c1f183df176d15ee0fd8106825304a42bd8c448253004409485930d52086c5f38483260633e42018d0d17e2339c2d3907f20f249ca2bdc57b02512f9e09486a9043614945f3867b09892f9e2b3859308aa49ec65b4b89950e2a242768a8e9707164c274849525d230645f8817321612df62b8931096df32bc97b8c74943317d42fb8a19188116562c980f7007e07dc3ba882b0b2a11b45f845958b2611542748525092a497c5f64129825216545be4a19a5d230aa37bc21b24f516562ca8011213e13a40db81bd04422dbc002817301ee065437b827717051bde27486f70de21b2c62885eb0d5a28625b7c4e90dee070c3788525036e149c21286cb17fa035c2f586ad25fe2e245b783c117cd2e0e008859308aa001401d8173000e1ddc439874323412df6008909f0a4e31541168595180200140b9827717064baa58fc56500820ed2502d07700824a7a4e0cc9b178604ec60c43a9a5220ea22c9d0e1140a27042ba859308b62df24e0c9c10b27281496e90ad0b2632cc2328117182d164e50292dd0aea164c9058c168b27281496e8b1f0b25281637886f709d21b2c85690ed216a2812876c52309e643b427584f1142d43b629184f3142213dc50550e1a15a148c5868b0b09de278a86ac4f11635326696c8c98a16b2c3429190b389da2c2a858cd0f188a322c2338571007e036c2fb9104a15b42b49768bf104ee3112856d0b5215a42c41bb8a88a16342cc85884f1216a2c9a858d0b1216b42cc856852309ee13ac5908377150d42ce2918b0b21662c448568377150542ce2768b0ca163148c58d50ad89d206dc0de8196a153339c2658cf8a14b09fc2f7443b824e10ea84fc5630ace3152641c5f50bee32cc9748c82a1231be48fe50878a1e18c44cd50818e0e233a832c64d26313cc60e9870f1e61418e1208088a083037422f8436a07b27a427a8b1aa0771a6493b46838ca61a0a626c50d02b240fa033c067189940c60ee8511099f1a2c0ca4305860a30c20a7c14f039e133a299c277019e00dc29991329fff141c0b24fc18fe601a46f64fb58d1e13b440b880522513e4637c86ef0d013d8e02480e908f204622c2c58524c1006e00d93149e83006c9cf4f378036460a799c01b21213c7e00d937e8d3b006c34e4efb8036448a0aec01b02b91c9e00d87269da7006c9284eab80364ca2345c01b0d15393600d93249c97006c9a946fd80361bf26eac01b1ba9263600d898c8baf006c2eb4e33803647e231fc01b0c7d02ee00d80ba9c3b006c8964e11803646526f2c01b21a92bf600d8afc8ba7006c2e94d9d803642c26c9c01b2151066e00d819a9ae3006c8524d6b803640ea6abc01b2079346600d9030805f006c017455d803615725a7cb4f1bc93236093834897631ab42e24ba3852e19ae146866a8ef720fc35687410e8a20ac41486250a7a1dea5b0c27704f238425a7c27704f238ca5a5c5f724212ce608e837c94af397410d8e34948f1c2485a489987162262283c6990a0d27ce0219294918310fc4604865808621924a3c4bb1671250e38a9062926b1c7c9d1460f8c1e2d3a47cc5d51ffd239e34c934891cb)) (q (ReplayFast.packedGroup 6 0x92405f89d904ca26bc8c8838306f240ac34d8be696c33c9c03482668eff372404583e516c24b5c3bf427584ea36fc13f8e42988b19cc33c806c988309745ce4c39847a2e4261acec11d9a0f7c7614c2f9e0e3b8c1ef8eec98571b542124c199ab23c1c1f28ee2888b01f403f876704b60ce468c8445089212fa60bc025026d3036157898a980312bc2624bfd93162c540b78b2297f32fe449182af161d2fe64e98b2b055e24ba5f8c33f00a52fb65b182af16ad2f9e33a867d00d92f8e18589a48ccb3d347d286651f512f767d184651cd52f667f48fb91b2e0f7c6cf4ba9a17637621d5c3ab17523e2a5e8c395072e06d48b44bcd8b1e35c25e4cf9123f90aae15591fd21992f0e38c85f1010201bc2e986291f212f062318fb0827704ec74a4bbd8e2e1b325dbc01f1da52ece37986eb0d0127668c689d8927f017c0348c58926707ec484893f0492080c17f910912652ec61098088975f04dc0294ba99f2a0f946bf4b9d9c9a04a25cdc71b23d92e468bf8424970710b42ae4b6f895a0f5a5b1c92311de03fc47d4afd95fa378c2b08de095fb159c2b68e3094bb07740ab8194949b35c436542ab9eea0aac15689209433355c25c4a0782ba138a155c2ab055e2bea502c0390e9a1d0c8de49f182ca014a0f8d23f03e11cfe497873f15fd2706146833f052526f62b89070937741fc4aed0831761255e01d922911e700ec95748dd850a040a45ac6530265220614285a70bfd060e2d3818290e73b2410a8f16908f03740b88039257e000226dc5b108010fbe26d83ee8f0b0d1413146278d3a1392049c5690d5a2ec404986268e9303740b9803911c21d2408541038122040a1ffc15d07fe027a3b5d0d315951d966eb8ecb02e638d20afc3ff09c1056e0af815b005d1d2e6d183e31fb104b6019926681eb04b407a473f85620adc5228b2b0e7e052c3878b2723ca20243aa874b06a20e344c780bd116640dc07b8ae102e223e490089ee8e974ce44c7473f856e225c595472d83ba0b6237fc25b02be459414f46fb845608b46dd46f786722162095c521071204ac3b29156800b13f400246f191b20a8a032c06500c2014a354c34300a518366db938481c70114071460b8c16183474784631ce9183622b84591cf9182e73c8e9a8c0b428438f91b1037a46741cd45c78e1a474482f938a8b570bbc17685270b2b026402945938caa4c3a033c69106b6462a001c00300cd161600185848b17000c440457b80064cd22a9c003272514ee00192468a4f000c99f452580062972291c00312ad132e0018ca488d7000c9be41e78006079a195c00306551136001844c885f000c305442d800618121e4c00324d10f060019350874f000c95643a3800618321d0c00323510b6600191ac81db000c076427180062bf2112c00314990716001858a837b000c423412980063672071c00320b5036600180e280db000c37f405380060712008c2ff197d0016381934a800704a429284bf01b200442938525000a4b441ef856500da1e14020812900d6000c029845508fe11ac58f8cdf199e1ef43e387c30bea03743f1874f10564394502904120e60894311406d80da04a606c83b10a4e149400292d119a2171c00840d9825203620dbd0832125041e91e873e8207423c01d923c81b3001465b92ff195606f406c8cc71906000c02985250a4e131425f866108aa12042358c0d1966037400885630c4620cc3f18be3086e041c01c83c1079222d439240d98206149406c84bf196d041e048808f16dd040e0018053020e001600282d9020630d400881b718720f8c5d741038ed600161d0938f000901b60018bc900a5001616c800300a601b4002878517c6122c976406d85b20e84001805300da101c5f1406d80da330c0db801107c6336a036c037211e0a143bb874d0e8601b40b38001015e003403a810280db000c0298407211e1ddc3a1874d0ada0a1401b800300a6148c13886a50a2e11542358cb3074e03741d18caf085e4abc03681088747000c202805284e3423c3b990950ada09c489f8c750b4e4bdc65743a18006014c1d08407176d0e861d18ba9074231a43e3877904ee4a2a1d1c00517510e86001805308d2117c5e8842d17810b665e1800300a600441f28407196d08960e4912683870dc419341c195ea0f0457841bd87420e8c65541b78006014c2928527172211f42a0872c8253000c2038052820f122490440d98006014c23f8489196d012e131855305a9003e00991708007000c2c9804b091e041c008800f08aa03646178c950ace1bda06cc04b020e000c2c98487002208942bd404b8006132c29284c50006132c0078b630021000e001804b13821bec00786f10d020364008859308aa427c2b9814b0cca16ac62a846d24f6331a025c0030f0a036409d80110b26115408382250096120c237812925fe06dc61a8cb30ace0374439817317c506de008859308aa159493d8a06825300442c98455176e2ebc2b2927a809703640088107044a1e14001800f0b2611542928527009604a465b895d163e0b643de90470b064b446684129801e1bec0e0810703f60bec981800f0de21bec34387850006036427481b7037a148c201819517e242a40b98a0f061627c206cc00f01b2325400883e517660f7c4dd40d9801e164c37885250df6286409440038006041c00881c30436) (ReplayFast.packedGroup 6 0x8ee118823b1aa531d67a78ebf046635b21a7c34f070531a6262865f13a131567648f79046635d2083c03b020d287e51189530606287a52eca5d06f531460ae84e08e93116c3a44c418372027c6b54baf93c20d7c4f7435986b227821a9c35306ba277a5a0cd6b005e014c07782fc94cb29941838b409497257c52f83031495292652c830314910dfe1128bae84cf099c1bf4c17808236fa187c30f0295196e32d858e861f0c4c187897e942313ac5084c0d890618e204dc09b02ba10025b7cd2b1aa20a146bd400380062dbc0294bf5976635541e44bb7826a197c029834500d92e565fa90d69723052c51b8a3f26722552354cf0704763562139c1350d524232134c26904e52d8638c86cc91ff074447f4ac5824a49048e54aa781324872548c09d08111976216865c941b077c689466d8e1619b2381c70d0e062e524ecc75b13052446216842f092d242e14b823e8f3b002c27d84ed14191a863ce921a8c0b3d746bd83e11ec9164e7f1900e8a471a8493f42af8e3217c2152c01d182d09e621790de84cf313435141478e3e164a045c6c10a45020670c844a80c702040458063028e447404441478102018c0458265054a0224037d1311db2078432c806f0bba4284562406381163c9c0a3829d053617740318266828f022c5b040ad815a01b2030c29d053e018461540fb80c20842045c0810116240413c89d904ca03ec157806f028e02fc15083252056131484683390fe5051e13281468b57152c873427f803a2eda07dc26513b2020413c808b120202240f084230b5618149108225236a03ec6e9827f1e5503ee6e48a410bd603ea2d5c08b010202242118dc90646244213bd0870f0d022e13c89d904ca09dc157806f270e09944ec827904ee0abc3e8808101150abe38f93a10b2642842d5833903be1afc1c0427784f21f440408277055d24266068d3107ca385a13bc2790fa2020438f910704ee40e45c842af84ca01bc9c3808b9216372404585a10b360abc03a8908828f01bc9c381468b571c7c850831915220f02192c3910b5509e6040832504f20222192c2a50baa0c9410689d904ca107c13b806907b20f5c150854b21ae030c95b432581020a94883871d064909de6e4827701150c96192883910f109e621182a484ef09dc1f18d6704f2377213bc27704fe3724553808a91d71c5c1e0481580924122152c08105490aa62528ab4854b205415282a915f50abe47582af12c130e614a82fc949f0c0c5274c2b838a08425aecb5d1bb530367058e0f07c634ba5fcc2ef00d92fc65f88ee508ce3baa5f8c46508d23c3a5f6c4650c150aae30584691fa502060f280810f4e02042ea938705552ede0098bb6969f33f432d855c965b26241858ada8dfb2b84185898e85572764132837b06721bf404082ab1a4e09040df8b2d220d0aae5a786fd010217541038203158a0aaa5f1c92111de0c0c48e42ab855621e25aecddd07be37825a7c42301012cee2638d55097d2cb6376871d1b0a0c824a4c3e507c63ecc7dd84591f6d24ce4a48d328eff2cec5f18b5c8dfb02042ea93870486080c04085d5049247f419046d58296263c8e58ae08d8f1854076843f026d197621784988cb344c43778ed4827704ec6d845b181da437a291c6c700d912be23484671f910ab62c283d884eb09d473d8d4907c23a0213ac27507ca0f7c6a142759a820f8c73940ad8cba19642ae40818ece27641328081055a12bc1208249040e081429181e517461094056871f06ce41ec041919d008e01b43278ea30daa16d487882751e3e15da056c87925f602b2257c081187240ac156831d04ca01bc87489d9072202043b384af21721bf43bf848508fa06541dc868a895f090c0f282950116372410382ad063a020410982750efe120c23e84af07c6052c2d8859b00ea24ca257c1e504ca0c7403789d9072212bc04e809900a642ac61544af87220e4c8ce85270d9612bc5f883808dfb18e45fc8b4e8bb30574272427597da045c13a45b1981a23ba2bcc7670bba176478f886e8a47031c21244458b6201b2156cb2d010309946288c410dfa314403e807f017e1d9c0f28081048221e41038203052e315406a8f75055a15e44c68053088a036408c85230976123c342457983ca1d9c4ec826507060de407187170d36097413a806d0036307c4cd847d0d090afe15f9152888b101c631408180fa01fc05f876713b2099411e917f24424404040806f1bca411418d84450af2077429190308dfb314413286fd18834bec8f0806f2202081c5628dc9122321e41a689108dfb31444ec826518d231d437e8c4104b60274204851506f5310637e81dd18a21d9c4c6807d00fe02fc6c9902b1c2212fa37ecc5118d231d437e8241052e081c4ec82652056310463fc25b06f131063b3919d0b1615dc1c18c4106f11bf66288c6918ea01f405f876713b2099411e831b2442440437c86f5010217742ec8de5088a077402986fd004a096c09b837b059e006c60384a90c291bf63b38265047a44040408de50dea1be405f807d00fe346437e80ed0c2a19ec81544458ece099411e9101010237942ec85dd0df245fc63a89d907060de400d8445180d31d63b389d904ca3b64898820704062b1437a80811bca3e44304862919ad31a6628826500de44041038203158a3156866887898a31f441218b61052e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9f401080d50736034c449837f07da293c33986330c5618c466b833f9092439c2c3833f09b9293e4378ea2912746c4210871f1202194c6ec931282cb051418f890101121d9c0b286550f0e15e48988ebf22020d1c176849b192a0f1628889c082cb0c7c3b381450112018c05391312202083c1a3849b0a1e05921a3c5af1e3d059617f851112e105161e2816508aa022448084c5028a4de41a38a2b1202018c035814b0b420c4c184938d18690c4e761814a86130c4c18445c9951217244b34347a11a04d494d86131da509ce5318d2e828b0f142628165011224040a2827308420d1c2878293051a151c97a8d291ebe1a6424c91010d8a06f21a3ca2b0e4624040448165078a13140a282731ce609441a38de7149e0d4444989c6868f439c64685410a9a34a4282918685130d1c72e427381aa034c8468135253609cc3098c9518ae0a22284c509207d051618783c5098a0594515808901aa034c480806300d6029c89881450a1e30d41398eb5045a339a139c2730fe5051606a80d30e46259c0a591c9028a2edc3f944cd92020c3c79d4165878a13141e2832706460224480865f026a4a6c1d78dbf084e0c9c64a827d236228ac0a585a1099a3b944f681649dcb0dc40cc44cd85fe018c0538a8912ce2a2c54381d5242a44c436e8527099a3b8e0cc89ce9da7315c64a43c5920228ac03184550b420f147e54ec3947e25540788a329d7f083c4354ea392223f926a0c28d1a820a4a747c0a700d93a062f58fcc9cf3481451d4e758d7a1a6426d84088c1b1afc31e4343826a37b48468c9525e22ccc1a1860d253539ce4248ed89ad3260c5868ad91ad22c3a2e3c3ef0b8d390e18689829c2f035406986551682385c64a4e1d80c6386653f8967061a287270bcc5705aa0d0c1474e0ba27221626eec0ef01d6014a2d0c14b0b4248ea6ecd381236611cc2048445080127c61c8836513e137164e98a8e9b7f4e44816495fa382257a65bc7170d0130f694c8c3d196d16b678f801b0a2d11162d6844491530dc44544db782e6464a6d7c0a72261367e34d863c98bf136c62f83c08ef7119c3bd4b8197022c3a6cec0a704fd365e0ee8f22991b439c42481bd04a242f251dca3b147e25546468a369aff2c3c57982b314710c3e1878955146e0c440a54d4380ba0a5c1e08c2a9a8309441be436386c60d7457f4d3181d2037a67cc71f190916be2d985af18890c26184897a96bf010c67c47858b661e12531c5a114c62d7a697ca6314c130f694c8c3d08ca405a687c30d06022672686ce2302e23a424b2c965135529de114823714ee4e6a673cf5b1cba332c7bf44dd80da325485e84d789ba135a667c255199d16ae64a8aa70b56488226bc4d70811287e79390d9274925a64b48a1e94e303240318f791bf23dec2f5840714c23ddc53891c10d6605dc9544269813a09a24b4c96915260c1c4b544e7880a145c67384e6827b03fc09e4cfd9f963a4c2349010982f00f460b4cf9807600fc6e243c5a5120f124e4ca130b3e2722673c4a909aa325266fc05f1a39336e37986eb0cfd2cde8788408932b100c26f495b92b6265459b8307130529e62b392ea94ef390422f8ee694d70244083466fa29e19ba52ac9cd14e629e442d8a5492c329ac53b8a712666258266bcde5054133467a58f4f07be3d22531c59f0b36298a65bcfd708ce3f42387c70f196d212602e80bf109104c696f8130999f083c2ae4a2f8df20bf2515c4230111289e0318abf145e254c51591b7144d053e277814e996f0c449a040298ece00a24c9c695196d1c9e3b3872686a70d4c4c9479f8e1e1e7a663d1ff1e6d23b603188ec9987150c799470380c648d237fc7671c390ae603182b88583018c16042bd80c60af20b0c70b0e05057e0b0815e8187030c37f49f380c627ca4a3c12f128d32ee2a28450948711545214cb78de64e5a659c46119750aee03182ba995f018c94b4cab83aa3dba30dc70b0c3517fe14285fe994b3f247e784671ced2d069078b4090db0be44368d6a993f45f46d749c1852627041be4bed88b62fb47e34c9d851a0ce41494c9b9b0e08e47d54b338c264be442c48c1898a2304263487b86da216443d4a659eae35d41f08f608eff2ccc3bf4a4995f226241818ada92b729244ad492da55e24b48494995861a0c044ca4a4f907228fc8e08a36935729944d54965949e259264cc31d06f9325e167844905a10f1e1e38ae28dc71b8c6c34c8b9aae12d25b0c07f1a32355c07684b895371c647a085f10ba2006c43742ab9fa60aac7e1860a938f22644e346e39f560f8c7c945c781da14ea16cc22b1e150a0638c86d122f22d820a2c28100d603540698c8b0dc6074c0a282d91596171c54d42d9a3820b6418a45c79e62171c5564c8b991625aa64ac0d501a6014a5a7cb4f00d92a8638e8f4086c32a3c1b08a7e922b0d6c78c470980c628720a2c145024a2a6c5498915154105160a287550f6a1c24645ca93156203c455647098dc60d24384838e92e325c45444215842a44446a847098e122ab210ac215045608a46b14c8383aa05b2439c239045a35621d6c3ad10e51cb61c1872d06f525b60318a88814f018c0534969861a0c044b4436186c2273a16cc11f024a0b644b68aa098eb1bd43684709a6562b32371c70f0e122b4a11dc127028a1b8c3a8422f98ea08ec76d822f1b11) (ReplayFast.packedGroup 6 0x4be42648c4d20764a74146824b000207046b4400180c63aa47958dd30122169c1fb8d6902061f6482b874510420004055870302023902098c04b011204f402392df00d64b0c76a8de70dda04c418940218096022406a91b5027a089402c805b04fa46c402392df120201ac0a2871f11064e441cd87a50042484c236847d0f0a05941b8910113e21bd44ca416585fe0592010c04b011205148da80590042011c96f81bd0aea18ac66b416580c605920dec86f2201051617f813d009646d402d8089008e4b7c4808a2b00d60c8c16b8c69190e2afc5138c1305260dc41b2828d12c2092c95e8a550b363ca47128fe1201e160c949907e827b012c8da8d9d04fa022409e9213028a0ef425f92ab098e101c20185451bd606f42288b3b17663134272871713810516025813d236a3674149835100b6011c96f806b028a379c5c884bb005a39e20a2c04b027a11f423684552426022451591b51b3a0a4c1a880d5019201648d88021008e4b7c03582ff064e0c7c33e8675037a198425d8b410be61844166806d25660df42ef840302ce05144b082890446297c9838a5a84471c4c8e081d30d7629a453381ab047505160318ea91e56374c04885a700021cec3a0874520ae20ac41483f70e0647142b48622827b012c02392df145604f41de85450aea06f46f38685028906f68da8d9d00b609f48d880210112011c96f83271c2e0c7a09ec04b145646d402d804725be01ac09e8de7028a00b4111414581120c3c538413d809602248da8d9d0526035402c805b04fa46c4010804725be0c9c18f82250caa385c3c38b410c56184c19d849480df0aac305846717d9012e025806f098e022409e867b258612fc13e83430cee46c40358145037a379c111428992be2562111ca37146628fc4aa9205166106f60de8292828b39cc33b80a7085a44042c590e70b6615046cf8262827b088c04480d5009601bc263871f07364b0c17f939123624aac515806b1ce6092c1448c1322c627b46b4857705fe131c01092ab097e240403581c1028a145c2738be7027a1a720e0ca33147e255409281c0827b01ac27484dd023e07044f48b27131204f45744289814e149a111c04b00de131c13e92ab097e02245158289063e39cc3408f910e021c5c88090e70a9615341698d7f05f2452c18f890100d6088c5198a3f12aa481484c4223828a0a4c1be8189192a12a453b8222828b30f4116814485f3012c03784c70e2e0c7c8d884bf0112018c4b482f90952088a144c04b00de131c95584bf011203540698901026a4a6c64a8b33211a435c33e8ba30b8d05165f88e3b07be38e2037c289028a01bc025808901aa240451583250e3e0e6c0de8c7d1cfe2afc1c580c900c6440415c80a70f22458c3b88b5725aa4af20dec1fb21ce161c68390e7037a1504306432585120514037804b120201ac18f866f1cf20c7c337865327024ddc303863d240a1a22144c90100de0514044804b1cfe28ac9c88901190e195430b80d300c601ac6bf82891dd24ddc337829f143a28ec51b8a3f148a2554128838d218a1a4451a42899afe2404643806b05fe28ec13e8c2f045a3f2c22f92631ff90706424877d266227ba0a2c14500de012c04480d501a628ac035868505fe0c7c38f867f0c9e194c2d8875b1ad10516037868505fe21bc51580892722012c4808c8701aa034c0358a3b220235fc61782ed0eb608b464a844d09aa43ca037c06f00d60c8c337831280df012c04481450c7201bc21884cc80df01bc1934145809628ac0448145038210c4337814b0b4228e45218a44838328ac0258901190e0bfc0a585a11d263f2c808846913062c346418b0882cb2a245428a8f2666259a037c2ff1202321c069806b182645dc0538a27064a01ba0a2c3270999012e195804b04fa0514318862b0c6602240b292c30ece0354069890100d639cc66b8de521ce152c19f84bb0b160dfc1a286a303820a2219fc90102ca051404492c300963cec33792048657012c0a2816504fa1a1425d83ed1f222ecc8d88089258603540698e7322020dfc6a190e70e2e152c2a682d305f2452c195829285130a2419f920486570df40c4815923110be603185ab12d2098c80f897080970514025808902ca034c31586330ece018c66b8de5041e0a7c78f8ccf0b66162c3378a1c809702240a281651f2244040b281451f22195404480d301aa0cac8d8868509763af409892c300c60a7c025914b05f20bc442c8c95078a126217cc13101aa0be40dc8d2106fa0a4a025c4430a4a012a221c2f90372348470e8970867f0df411b82291c823b6c9128b5c85130df461a8a3b19a20a2411692251bf907060ac850882cb051404480d501a6059433d86750cfa12ec01091b104fa07049c8839b06fe0fb43d28785067e4e4433e867b1ce6440491082550bba458c4f892430a0a157422184988f0b42e443a8ffe83830704044814502ca19ec33e831f1db24404053825123a610848d8829306fa31342888c5f0811070618f8089028a059433d867d236210840e085470a0e317a0e0c08901a605140b291b1063e0bb464a8785145619ec25d82ff00d607041494785814e2f9c3c2829e838310841a8872d078a12642138a3b03822be41598b228383470457a897f038232aa19dc33b03120df2424c98f128a216c4be4165811205140b293910e3e)) (q (ReplayFast.packedGroup 6 0x290e34293770c7927364e68f068cf315d433c85af17050f6e2c283da939b23747f845ab8ece15dc2d548e991d2273251dc56d0d3d28c634d8bbc93b70f5c1ea8013238d25de4bb908c93af275c27c84f713b5275e56684fd13ad28ae6de83e31fd9289e6da8a219fce0f8c80a4a1b8a8246e250acac90b362b2a508ce811f950d8e318810c86c30d8c1b04a0f94fe28741598a8a860f21c460c42a3a2ce0a8c1838ab493ab47cc59c42d991460b62439c873193d1a7e2b18f110ad23c4a2b1c5670ac6158478a44df93aa38aa131d1f321b2098c34f84de93ab3c2c80a88dd1fe51dee2b4877a850f0a1c6f0495f87060de4287869b256513b64ea84ec8d4f178c3534095812a257a49bc095141e074449b471da31e28c2266c1c9099905d60ba871c941f02544af89a4888300942208c8a93fb080c8bf436386c62eba0e3c1c7032a25324e3c14b12ce2a246f48a7a90c7294c43185dc9387146c28f852116d10b6616c8db288d7006c726846a85cb049417240d183a203424e0c95f15f10cde0a68336932f08b411c8d3a8e2734fc73782331c6d1aa638986a88ceb265c75b465d8cea197486a8b2693571d9c66b49a786d24a824cac76719851b1e0df86c689e314747da422393fa088c27846758cea2c32474ca6f09de29ca276cacd158613d44eb444d889a285450d84ed141d05d6692823911d205d470349739b9638bc2308e1e849b023c91690cf049907c601d81f092e32a3c4e784fb15111146088810f005d113622684fb09de2e4a0b7c9e513d205bc4a2435983aa1142077c2d305a203bc86d435386a62b8c1ac8a7e92d3018c845496592ce2a249a28a7a92c3080c6f6495f83b22482351c6a31b51257670a8e2b07c634d2385c70b0bdd05567598afa813f055404f408580ba02124acce91201a11847fd4907840a18fa011c0231f19062e23890f8830b062c0c28224920b005c93c48c984a623220f9c5f70c4207ca072c0e50331031692e80c5018e0f5a47ad2fd064d23b62888ee48df71bec78982391ac123a60b981771cdd23664ee89451bd227a2464c8d9053511362268b968e3b326c69282390e39228e11c822d1ab5227e56a897d1bd22ba2334c70d0cd1039608c80e5032d22760f68207052e2e72449c8931ab5226657c82b716450e36088838c91273bbc1f18f0a91070bbc190487595e64704586480387f242f2073c803023235ac07382fc878f22641e392228927409c411849282c3058438387111731219e67f857103f248345be4839831a061c0294803802a48aa3d2c92315e60adc58747859ad60bf2390c4a5085d1c7674c81711c551c4e92d8fc508b23f5a35dcbc11f1d1aa680b8fd108ba400a351cdab1b1e11646cc469da0ea31c233ad0b31621197627584f716411846376861089e3285c2788a0a8c272c9c4f4835b15d1184637986f9169d183681c93a48c17052c5448a7b1142259a2f9ca35138a0d5451b45dd9e7243ec746845d1cf517466d08e3f1f760f8c7eb45c793fe029449e45c1966a052a2d9c0cf25b516ae6b886cc8b33425c2e24595812e1652293c30b165d0c96451889d113d0a060319184843b129c2a94215843a091c140871d0ece2a848a485f1064a1a042e88f1f042a0c046f684be846f0f9472e421d85021c7411b8c8518920d941b9824700c6085410e852684db12fc15684b8842b108c1238281042a2554481866104da01d46b78d791ac6354486e89f2846f0a0411ac71d11d9087611a821d046e3592293c5e10a4d161e35f858a8b070494840457987a212fa2b9c80312e510ae383842b225115761f28e6e8a4f291451a8a3f1226271217dc4bb0cba4622140c281048e0bec41c8ded098a0c9217dcd130366012c8a482fa89cf08fc184439d9b22033c7064281848e0c9410a839d0846131c22a828106a209b44d384e7019e35bc67187c726da3542273c9052382241a140c247042a0c942628ded08460e7403184e7098e115420f91370bc20a041478903134e149c06792f51ada166463d89c68a4f270c0678d6f1a5628846b9439d8e420e740da8d268a4b23244f04509807a4a02273c0771d6913760df8c4089ab06d47558194899b072c47a445183b2073c474444d89ea2e32192c325273207fa192d14925920c940258ded05f607fc20f8c64889718b431a855c888715b493881f8885f10bc22543ed84960f1651f8a45138a216c51a4399883e0caa1c6c10f0c7d0d162b6895d03e90c061809204868717040fa433f9356343c4b2432b80d20caa19dc48f10cd0cae6f683d518ca162417d43078bbe0c1a192cd751e7a3de2114c22918a90c4e80792a51b610c1e06382a286030c1c4bf830112f50c1e186830715ad0c260318cbf143908a611486a885f3259c03c8a1c85eb259c2b98a1c859b377416a42ab8e3e0e6213ec3e31ff9088e27984f71421070673b8e8908ae3a420decbdd1f1905d60ba8dcc831f05cc5024189824a2d120b2d2b3028b30245e6413d96be07e2098c18f0312014a081c69912710406053910081bf377417a40878a82442a025c14b0612052c519830b12a900060008045010e016c044827d01be367464a8185052500862bc9100800328ac035804b008e46d496f808904fa032406a813d044a04c417f8021077a100c2a28575028a1c7c9c8839b037a19d425f8deb08a2) (ReplayFast.packedGroup 6 0x2ff669b822b1bc125ce4b98bfd057a116c7104bfd88b2119c6e34bf988b235125f8cd4f17e2391422d8f0297e311642338e3c97db002c18f4bdd80c629ca308c6111c9a13125e6c3c700452ede123830e976302fc4d54b9b80d22b1a5ccc0bf0dfd13f65e092a689eb418c12342bd9d2e0af427a43f7850a21c215ecdd11c8a0fdc73e8ea10ad60af474d84fd1762060c74382bd1d4239141428e9f07ee39f443883df00de3a14252841325a113f67508e45050a0fdc73e80431d3e15ac0648001042607d443892eb0bd613f215ec2bd080a3a1a15ecea11c8a0a141fb8e7d00863a7c2b582bd17824a9c2058425019217ac49644f589ea3a7a4fbc4130d6113d66a68b9b07ef37445cc8e451d4213d483f876f20ae0a1474f856707ed13d65db8baf1a99060e048907f0306169c142862109ea27da5e0c5670fb2415c3bc88210fae167c8494bb79ba23a7c75085eb0ac2033c0198063125a2e6240ec56b019e018c115913325d621c427ec77309fa4a3a15ec2bd103a353411c8e9e857b3744722881d1a9a3a7c2f080cf000e1dcc3c982bc903b20747428bb71d4200041098e450bc22f042ff8dd097833a842d38b9988063a1a40ecbc11d3e39142b38063103a374473e80070ede415c5cc8ea0903b374474b8bc11c8a3a7c031800710e21dc440e939908aa2f0474f8e450ace17847278581249a168a5e0ce9f045a39125dbd2871cf92ebe1098000974310149d24b9b87ca39f25ccc4031d0e0fde2d380910c4227dc1fb840709ea3a6a13ecfdd04fa369a1e8c3d127012e5e8b68f0a972706ec0da81949723121c8b945b18c0e16c23cec79d225516de22086f30df216dc3084b83890a045a5b4c407154247d228cc4230a3107de35681f696bb00f45d04051808201425a7d093012248ba5a2c00b064d2d0600582488923124491c416d82962a240b68a8482b7056c86d426b84d62712152c2a50b2915f62fa857c9453423c3bb87430ede415c01d85a701220fdc89f80af099228a259dc61109612ce624191728a7b11c487141f7807608c40fb853d227d06de2b68063036e27ca59bc045208507ce00387730f2607ca59ac23d00012cce0b986208b07018c53d8a8f151224342c18966833701b42c58a8d03352cc6571914715ed2b364c1814b06222bca565c6a915be4692260c3270981293636682ae8fbb1f748ee45558dda1552354c3770d51130618784c10d110d0e2b6834285470a8c9d245438a96150c5468a4c8f831f041da4ac784820002467cbb30d951cc6195929a8c4300ec92589488947084c0008cbe83ef15c431081f685eb19ec8d1416d92ce07543868647024e233c54582f509461cc41f1816c85eb198417a918512ce0c2c97d8a7a919f1c344b38661024e108c486896700ea233c2e482f5157f4bec8c24ab580d62ad2527c383149d2ad603185c8954326340004a9580c62a0a53bc249061129ce0cc88c1139d0e3e41191f323350e063db838e867b0cf41c04a718f6a1d54537c127233d29a6000830894c7049c77e4a5f847a040252dc471242d295600087d0823301143e8402b803200ac08c45578aae009c2004a2b96be305a28ccaaf0846146250cc469075126de3298a1884af0a34149825706f926c676588711eb126763778c7492cb0dcc5cd461d8c3a1f74967457b80da0bac2bd4949807607d2354c5150331196e252865a825726744db812b13611a8e35189490d5108265158ac882df45fc2ef8bf880170824149800b03ba4c0418d816f01ee0bfc7538063032e13a44b2400b884205bc0059067080e090c371c06903fd002e104816f2602045c08691e105260d8421084231d4e090c03486e307563d8c201848509c2002a515d1c1155d08268f5930123c205bc08b820912bd289e37693888ea71c343a949c7862e090c0fd89c693af12042428408939b0dc414948dd8b361cb23a5c74b1fe123064608ac71a1923067358e0302e63e8a3a9c711159d1cb680789cd1c4916ae0a5842314f62a2c0fe896682df1f440b744978ca6301a0b7c16f00c6090c1498ea7122e4bf41028207092e336c5de8361239a2a5224bc67d239a125c1b083ab080e100c37189d7150611b427084ec892f16ac20386d283e717ac15e416f848605bc0f980bf23220de419c8ba322610e8e24a8407092d07ce1219021051a47ac64e837d0d561c5c6f883a282df2aa4753824302de4bf405f91910e5a0de41a7834104ba4acc3a9889c82df07cc0b791eb04130a34121825504a20df4965889c82df082419081f323d6090c55484230842101c0348c69190e125454f814b084e05bc5fe819f0b3605cc712420ba0163c1471188dd1fdd0826121832105de082c104828d155215dc210806903fe3c044608b3683e747ac146826506a23a9c121821305fe295497e866104aa09441be86a5113a157c21084070806239c03481f310e925764f4889381fe26220f9c0c9203a108c449895d144e17ac515924f1e8a07cc7fc4a2b9bc23c4c3bd8e40944f440c591495d92ba3c447a381f32031257651584671d060f8c6a5489392ba224c513935509bd29562bb828d048607ac97e820704aa094414b8b9d06f916c625485b080173e9c7d48fa50bd61ab400541458d96266c0a24a5389b6151a527c3611581136e81d84db0d951b3637786f50d9927de2b689f720fd))) (q (q (ReplayFast.packedGroup 6 0x2a5c34581f30172050465c803d21a233ec65c8409157205f666983df1a2105060f980b90d5e1a2c22a85210a3a06a40d181ad0a364dcc2638bc5135a2dac28689fb01fe05f43af8755027e050403a807905fe24ec53391e116aa0c0c4b08b42978b07cc05c851d0a3610845e2850d16352f1635781a9034606b428d8989125227a4463807501fe450a54bc68b0172101c29086cf988e423c3b79057254e2a5a345c45503e602e42b485210d5a118c22c84670d9e14f46588403187e1a2c67046cf88c61ab42b48521196a100c621868b19c914f605c81f30d5a13a42b485210a7a1b3c5ea8c0308062f125eac5210806482c2a28cef186e1a2c66446cf99522ae4204453d8d5a15a429e8c0b18661ab401d8285244e2ed489986cf0a42147c027822b079e14e4663453d8806148429e8bcf98062f16608868b850a414229ec5210092482c2a285490a7a12a43458c3b141f018c828468b8a4200ec142905119da015c630868b07c62eea345cb3700ba49943458c9488bb0244290851d26ae283a05cc45d1982100c6788d1b0172313a22ecd0b03e615bc55b8cd908ba34042528ab919e22f544d94ab9894a104c4e1445d83e615bc22e89b3086633c43f384050f86238c68a4ab787be346a54bc40319d129d62028cb894c30a143fa4a25991e2f12507c51d0a364d62500c51d0a362eec9b38bc493670fcc844906a92df1de4400490788c611a460d41f383e6348a2d9c0630b65086e10d83f08ee34a9c10dd04f13e107ce62981f3043633141f28d1e89fb018c935421b97fe07cc201853319e507ce5e7821b1a3e000410980c903e62ffa10dcbcf1a3e2ffc27e8cc5080e100c68b8cf30306084c10d808518dd13f65ff803b050a14843b88d17080a13f4679477197fe4d743bb87c519c62a941ef936919b9015e2bf85210a3e086c02b81f50d9e0f3a39ad2c300951a360318a0e86bf0bfc6f940c394020d7c05f80c300024644483877108463a9c39a8e430d1a0acc4d9468d92de0acc43b868c940302fc06180012322241c3b8842305660e2c4d9830d140125be1598b7a920f030c51c435f88461dc4061806315720acc512435d84062982061c9070ee21d9c061806302022adc10191c1152e0c0c4b7423f801608fa061c38b235e0d741a880c314ea2a0c1af8b1094eb077405f911f2322377468c435d93c60d7454149079b3602fc3b8876714ea30ac101820519ce07748f58c5f00fe2cd40298d070d0a3e4425f89071b25341e59a92092186355c06284bf1e76260c1818ad899cf30ac53a87710716339c59a8d41121632dc67fd2ab0d09339e53a877107162d044858d4098571dc41c58a6105fe21d253ac77107162b3443a4a61817e4404825829a8ee32bcc0f080bf11921dc40f080bf23c2000406b406580ca30aa464c4cb008a035a3b8caf30fa22bcc00092fb00d6260c53a8a610ee237cc586930901e2052a3b8caf3017e07843b38a750002084c03e826514c2108c0648b35139a44044648c5916ae1be45b084c305724af43c8877123f529d6263902b150529862118b0f098e067a4e5c9cb14ea21145304cc78ada44f40fa4c83814e0a7a3dfc7bf04812fe62b68bf89893352c6418d3897f315a47684b79a17e0af45fc8d4692b331244ac82bd08b23a22279c1831c69088e111903309e62de427d8b74991b13ec0e78963214e05fa552c46519cd23de24185288fdf06fc47b40ef81de43d23d1c3f927491d668f187a30fde1d648aa83e3228926366f29130839307248b74907802a009448348c9802a23223abc36b0ead25de3b380bf232201fc4c68321192a430c6b5455d900a1ea42ae490b8c5e18a45cc40df817e1d9c8b5820301be094c8808d191215232601288c8920f241c66347dd897625da389c59b0fb9157685188cc88374c6c6a4421f8426000410f42218ba647f20dbce6f1ce217ac11087131c6e39c420d81b70806398a20dce671102370a110ce37036e398c5528e710806101c6e18e671cda060c109821b010a39220dbce371cde06dc2ae8d3f1ce2018c2f5822d07be219473287730b1a27dc84a89f11ccd06de724855d1a7e39c40318e6f044217ac1ef8e651c6e06dc733841b1cd6104c4fb840525a2196c6464ce788c60af2552c2931cde38dc0318aa51cc639c4116887110ca115486e924d1cd52a96211806319ce101c5648e6d03322a944e78e6b09f2120c55c4ce79ce217ac7374aa5857a39c473686d31549335e25d9380999f19243344115808a120408a4cc388ca21c208ac905022932ae3038cee993f03240554c9b894a498a52bca571c8d32367368e6908ae21c2645cea7207d1b6623b86d8990705cc6da4c0d8cf63032397c3890c921cba496c5eb019e24b263dc409083e4bd20c4c127031131264ac846708b64002257c03912590ffe65284af08ca4032013c02707fd056e3b3815a830715b40c14a2b83da37924f8c56b21250a8e06382a28883005c220493789ee3122266c3b11455025604a89368937073c266426da55609b217dc2fb0935039e1b889f0805700ac073421d843a09e21ffc01d07fd13c638384f0958b0c2c5624c7583da333a454c50d115131c600d92b298d318c49594c658656321a62fc98d1d4d3156851885a989307548944c4185260d8260cd1370ece1c64365862d1df5305e02484792219) (ReplayFast.packedGroup 6 0xcec28e851b0a3e2e1405c8c6b025e03a40d6906f19ca33dc81381a2835b147428d852116d602e45c88421083e25045c58063056e2b0c5ad8df3022d068e64483f30f3206b2097c53f030e02e428e851b082604bc1fc8c6b25362d1a097c0b9025e0fe4635412f882610140c380f703460fe42098187044e02e428e851b11be108420f83fd172225045c582b514da4aac25c81b9036604bc1388248834702e430b851d03461b6c28d84b1270212cc37981b909c6086a113c40501ee02e430b851d03461b6c28d847b090e061c837853f0826335c25884b30de606e42718b4704372e344a789b8830f4dbc9b84141883e14fa03dc3df00af03a402b80b915be101c201807b028248246818455044e061c10d8c20844f147428d8ce918224d6c670418787e6169c82b88210e05050605c8adf028203066088c210182300a0a0c4070282280410d8187188e117461d421b9a2a117467841878a3a146c0608a6119d21ddc0b987ff0a01050605c857508aa411400b814119d2311c0608d148283115405c845b0282086c30390df044a12940c383e3179603045dd422599ca0304685421b99c20304680418799b20304664414181722eb46218c3f07c6181c86f84a5186d01ee6768d1b0182312a02bccbd1982015c22a8141197203a405c851d0a3601ec3fe850102e6302c2438cb480f703a43ba8c3314c2061c5da4057843632b46608141197203a402b877500f62ed46198187975e41fa03dc78107c632a482a8c5b009a16041138d090066207c3a087390ac202e430b81a30db6018c2f580cf0b4620fc4a7807a80af086c6568cc101d217ac02b8bb507c6033c11c8ca920aa316c0268581195d015e3fe8cc1028232e40748187195230cc2bf80630ac2148428f803b000e015c3b7877718b61f243a18b35079e324c0048c9f0afe1584290851f00760a1411887d700ae1dbc3bb8c5b0f921d0c93283cf1b6e302a10dc141225d061e0a08cb901d202e46608187194208944fb821b0d7e1b142c242258282102210dc0b9178e27da0a0ccc1028203a20f9c3f320d249120c3c51d0a3605dc359850281d302e40748bd3030e2b7c5f041ad8c0203841cf418797ee0f7c5f78187174e018c5fd80b901d22f4c2438bf70bd6086c5f4840517e614845f2924900be104c22b919908462d9a0c3c3e517ed03a65fd818717c2010407484550172203c3de87e3086a2fac2378bee830f03a422a80b908ee2fac21a87e50fa6100c5f483f117f503a65fb80e917ca061c1ef8be0830f02e490483e3174d03a60748ba7006a0f945f0840317d22f5c5fd83f100c62f02074cbef01d22fcc05c851f0a3648245f08465163e1ef43f1843517d612945b840e981d2101c5f040e981d2117c5f58bef17ee02e41f283df174e2f9466f84a50c1e162c25e40e9880e2f84020840517d204545fd40b9817203a40c3840717e5061e05c818717a62fec07481f308ce1fe42018be8830f02e40c38beb17f603a40f9840709fe2fca0c3c0e901722fec0f9851d0a362f5c0c38ba7080e100c5f98be90d5a0fc45f787d5166e1ff40b38502830f02e40748bf717f6100c5f483f10fb21de45bb40e981722f840f980e901722fcc231936303e615bc05c8bfb17e61f046114115a6160fc2074c0b903e610145fd8be117d2169c1f890570f7a208483b8bd301722fbc5eb80b917f607cc829824f17bd03062908114817307cc05c8569018203a401e90d1076a26cc3e187fd1846061c670840519f5061e06080e903e602e42b489b30a3a147c28d8187035a1014608847519ca2dd45b8850d094a2cdc2d941ad807a15a41da87c30ffa308c3e38779211e311a0c3c1f301720304074803d0ad20ed43e3877920da1f0c3fe8c23030e10146234187807a15a41da87c70ef241b44d98c3a81d3030405c81f301d2061c2018407035a03dc11241ad81d2061c203840319d206b460884790a7a3392112cc3b19d23044611896f20d906b60c380e9018202e40f981ad19c210cc3f287fb1846101c67441ad8806061a0c6c5210a36270c21e8b64830f03a465680c1017207cc6198187196213fc53a4187880a32e43568c2310021ff43ff8779104a20dc472927516fa328463986f7190103a606081f3017215a429085a7254e1f6482b87450ef220840748c33050a23cc83f82b50b8503a62038521254e1f543fe8c230fce10cc67d8c470a424a9c3ec87790e8a00ec142906d248a306c0b38c16818302e40f985210d1603040748d050d9e32e2074c0c1017203a420381418282101465641418a4230cc08ad2a725761f62074c521007a03a42028ce5254e4b6c3b887d9056a1de44328c4281d30a1462140c183e602e42b48a97028203a40608521080a283c65640c1828203a40d6845503e602e42b48521007a43442348187031a045420280c1179d04560d68ccd182a045428a85210a3a146c20284210a1633844a08a0b014a414208ac1ad0a3a146c5c783e10a1a108408a8bbe831b129420c84ad182a20e408b41878a3a147c28d8b870a162e12060c14101d206b422a84bf094a12a43578b37008a06340c380c1044a020a357c0b9080a07cc2b4852100c641442d9cbbb07c233220d6c5210a3a146c9bd8b6c81d32a5c345845503e602e465c8907007a434467d80e9144a00f429083e119a62ae42d98ce88283)) (q (ReplayFast.packedGroup 6 0x7940a982f305d619040f9819b0c12315c36486c50d7e185c11280ad0db204740ab837706da0dcc16a801f07b6089e2118ac7129a09141148a9f061e23a47bc859b139508960f286090c76054c17982eb044e055a0f2c1f30c12089405681e50c76089c05341e5815a182462b86c90c6a113c08e81e50c120b54012884d0811089e0cd836d0fee21ea112c1f3044a18240f780bf043638cc26081e106d20b32112c60918ae089496982e9192908965d5824883e7197c0a9819b20de21640f2c36d014d06862628c69097d066e0f982250d8a1afc1a8860903de06842ba921309062aa417a863b033600b476a8297197e09240f2828d1c3239820d0c2250d921b1435f86090812089c3178655078219ec0d08ebc844f1b14112860903de1314263865f184e18d40a9844514a1089611286350c1248cc19c81f303de2632112c60905a6007c4118ea50d8a1afc0f9842104d907ce0f986350c5e131a0f9c0ad0d92102436286bf0c1207bc113822503e608c41e041f383de182435f86c50d9202b42048227044a07cc118c5d3084907ce0f98227815a1b2420486090d8a1afc0f786a5204e48cc169838f06d2009442681530b16089c1fd8610844f1024012801f055a10042d2854b064224148668425042a407403185e104223ae43028213068502b6304822705a208c40a982f30aea1b1435f81ef015a15ec08a824d132a0de2126c37302ad08c61268609046109c67648f771ef637e40c18f66849b18242ba86c503de3bea113c2270c1215d40f785d3055d089e11380170aea411411383390aea07bc2418017080610942db82a2846315d40f785d70849089e1b680a70d92182416983390aea1b1435f81ef0782054c056854305e60ee437842258bae0fec056421b8ece37920f9c4c50cbe054a02bc0570e5d06be02b86a6835b015c40d41a980ae1ad20d1c05723d1065e02b9202832b015c0d7418d80ae1cda0c3c0570ed105f602b86e882f7015c40b41538d8a1afc036411582a60abc08a41638492090c622888282af2b1c2734153a34e029a09ec717119d04568d38115217225a2097d1370781045628a81dd23861d9c069800100fa01fc0978acb027a077455084cf022a3d8c1d0899b25ca301c2108a5f158e01a42588141a05605b209ec1dd0ece145409e412f8a2a07740978767027b408c0cb8aa1232104be1bb836f081243646d7412da10e18c465b411595be144c90440e9994a0ffc5528e908183018c48680b901fe03040b382ff00c6108c08a939101d20d4454480ff09f209ec3e78ace822b030421180a70a6a1a32074c45500c64e448bb81170c72371415e40c185fe018c05c896d1e6a1df205cc06312cd0296388817b0ef901ee031812c80af04bc02b80e90172148428e851b02a601ec5b58a0b01820ecc22a8421128202949b5811525e6145c352813d02e230448288c20827b14846539051194504569b5821a8183147428d807b02a6282c2908b6b025e015c0748421083e25045c580a5056a21c4060811502e6300a060c05700f6147428d8153141603a42908b6b08422504052841f17160ad4438812f0182300a08ac51d0a36148403d8b6b0826015c202817c8183147428d815300f6282c074817102e62dd402b83b10172185c37086db0182151c08a8b8f222a20b208ac51d0a36054c03d8a0b0a422dac0748057007a1b9c36d8421083e25045c580a5056a17bc43881151875030602b80e9017215944d98ce508fe33a203dc0e90172185c370852103521b6c28d814109d21014282850b00f6058c0ab80c116ca2dfc09e8b5102e21adc42587a9035a0cd2060c141080a04bc07480c102ae146c449415780f605042858505080a054c0748057007a148428f851b141227ec4ff8a170346107c50985bd030e07cc22f8ce080f705042858505080a054c290851f0a36109c03d8a0913f627fc50b81a3083e284c0ca815680f702e40a0850b0a0a1014274815301d2015c01e86170dce1b8436d851b00f606345bf8421083e24f42e38b7b056a21c409e81710d6e21444178c3b022a26cc2b285ee827b04bc0748057007a304408a8c2080f70504202812f01d20304290851b01fe26b402b83b302821014031822709a604bc02b83b101d202e409e82250ede415c1f98ced00f6332420b84a50b161312113c0e900ae148461d8c4f0ee217ac62541418282089c290851b08422c0a113c21b07f2109210dc057076210220d6c24b1e4d054e29f841f02ce015c1d8851d0a3e146c0a984050a1a14542888b8517162e3c5ba818708be055c0ca8d1b26ea0f7c2528cd8832b03a402b803d0b7a07cc6768ce100f64d920abc0e900ae00f4685815719c9061e09780e900ae00f46088c2102af16f40f941538a7e108420f812f00ae0ec428e86db0a36318c204841307f2061c5c5894102a649bc6438b8d168e166c83089b882a7147429f851b07f2107c5c5818708261054097819906a2318c0b380e900ae00f405c86170dce1b9437081a90db606540a9815716a606b45c6859b0cce20ec42087a9105e0cd438590a50b5209320d6c6530cee12ec2a984b8832b147429f84210a36250420f8b8b025e06540ef82b716b5068e0978057076202e46109375088e342c64d8ab719b104be0d1812f00ae0ec40d681170a1a10220d6c12f067602e20d1c12f0172) (ReplayFast.packedGroup 6 0x10846268af115ee173c8d581c514fd02ee45783010176317c91b40bb9492108c7ba811515fe1c144bf8ad7024a22bc07b810f022202ec8c8806b057d07161c48c4d122e365c57b835115c613c416e907c82eb3c7c34240fb81f635d40ba8001042607120bac2f71d923d5c7bc8f7b00c619bc59e83df10ca3d843b99055212a27c47b3408581f635d4042866f05a6075a042cec9010a3d5c7bd82650cde21943b9909505ee3de40eb8b9f02e90bde12080fb000235d2042c0fb1aea071410980850759075e0e28f3a81f703ec7bc4175a0aa3d9a07dcf7b0ac2018c0ba8f6701f637e20bac3e5210905563d1842480f32d8c60f82b716ad00b697d8afb070a258458a82031316074c093807913d60d744958063151645fc016916b160a092c12880b515d621dc0a68175032a1b5c1c040eba62e045c0db407986ba01e401680ea82a3045459540eba5f62bec4c581d312c22c548d380df22d62cac495825115d60d5c5388830805b24ac4fe8b05016a4bec57d81d722d609445758961162a092c101833d022a2cac1ab8155065e052c0a882f7005a2c7442c80eb0a1a1a7219ec92b13fa2c1405a92fb15f6075c8b5825115d6258458a824b040627ac43b814d065f2bec1c2898b02aa049c0a5819505ee1ebc19740df960e037a19ac06300ca2a2c4b392fb0c3229ea188c07512fd0b9e38b8506859329740cc427185260192122d33b268d08de3bc92d481eb0b9c07a42298452401c2338e8c803f007c86f421183ba133a01ac039006a34b20fcc3110685078635082c8838b101c201827082eb05340ca87af0669051e1c48385070e2cba080c1bb09a9030603b81750182101c681920908aa100c43c8101007e07146ff8f6b1ee63e0406e8146838b05d4060804711ee37e40ba80c1080e340c90484550806040443c8077007215b40fc87770ee6281484a81731ed22e7c7bf410182023b1a0bac61710f2100c060807702ea37fc7b58039080e3e040b992450e861ddc3f08ece82eb101c060807702ea37ec7b480390b4e3b2c22185eb1efd05d60ba8df7038a1d0c3bb87e11d8907160b9803908ce02bc00691611d8905d6356856920b2209c41487430ef21f846eb8173007249120a3c1730489040603b80dd10f23b2c6eb87651d8a00e412240c19f1201dc2038f8317f23b44060822d1f0d03062018f6d1c02018c5994077818201dc2038e5080ef3704080823700ee34f2080ce5d07ca34f448083df1ca503ee019892c8183018c72e80fb1ca20f941ef8d3d1cb2394c060840881f738d472e822d1b82396c72f818308063952060ce350182415452b8870818341540604077842601dc728803d1cbe397471a82850fae0f7c3b98e53212a090482a8b9f1ca9030666f805f080a104c4fb8e5b07ae196c22b8e5680ef397c20184071caa396c000821309e5019603b85e123e200043e8806480ef01dc03280a7270d01de06091f080cb019403b80c1884601e60318a8a80ef01dc159870880ef018c5568063144603ec0ea871118ba20243aa8e1d00ee019406180fb020236bc14a800100c601e48c88aed139d01de0318a23018203ec03b84bb14c62aaa07dc0650846018c4b58953056625d2060c32714d1029607f84f9014901de0008309064e01dc03280c900020c2403181011b5e0a548c889cf0182030c210840704ee01a4439871d153d01de032800102021084371406580c64ae200ec67302a618a43178de4801f1c7c109806300020dbc10f801d01f6183481c8cbf00ca0e6c81a81e1139e287c03b8211001e10140ba4077843e084c053860d0002018c32881c51efa1a6c2768405114601dc6d94065a0720e4450f860d1e4e16d4553834100c903ee00e80a70e3e19540a38319274224d41e0815320360cf200ec2130002007418c8cbe803b0dbc109821f0c1a007414983730e3e07141b28802803b084c10f836f0c1a000410880fb0f96007400f8cbf07f20e3a1b7c71f220e0dba1c7c0e705250dbe1b7842486ef265c20d436f84262952179c89705e60bfc506915a862326441888526868726845a642f5a4ca0902179c89705fe283418742eb8cea292a174c2af110a306216acba108490b4e2108b9a85a3045c0ee88c8859b12a425f426b84d62552151c6f30ca60f6a13dc58907a61104017405980b2107213cc42309e909be78488711f9909b61be8c9d070509361498bdc848b238439d92448463087413c853b0c4e129c1f7422988b2116c15e4185808a46640c28112844f052c44f8b2d11b2216c37e42259a66368c6ac8db1030636b20f9d06f0dee42320f7c62f0c52379447541e584a225a20cdc0ad022a45dc0cd862f0c6a0c8408b82eb22e6018c1498a730d861af4747419b8336182434d86ab1761066e056917703361c5c81082930201066e05686d1015a1824149899f014e31120abc317000102b6056862f0d8a1afc0ab83c10cd618245154157815a18bc08a86c90d7e31a40cd86090d8a409c752923305a6208c792836d0672005c00f83db208a09bc08ed34f1cfd02b60cd8609023a48cc1b480ad0c760c8459240ad8c120474919833903361b240f7863509262634056411d83ca054c17582f302ae182462b86c903e6089431a844f023a07940a982f305d619040cd86c50d7e185c1bb836d06e60b5400f83db044e24145db8688844b)))) (q (q (q (ReplayFast.packedGroup 6 0x8c638b86bf0c5e11aa0ebc31f009201140eb821520720c0402280490649075e48c8191063e0c040228049046240e40eb4231817e0114024801318b2075e53280bb051a045c0228ea705260124240847113aa102421092f4832302ec02289cd03ae47ac0c841d78176273411881d713fa1092118c04523d5075e02291eb1231064648c80bb008a090c149819101760dac00c8015002611441098017059e02ec0318045009200c400c8249051a0c8414b840918fa1984103905503fe05245ec8b910cfa490c11881f50ba21a8c5a5887121ba3d0a088c2551139036625d8682817702e402281d7017626bc03240bb80ca0114124831b048607ec17f8063053a04444e781d70092006407b80bb054a293c54d878701b219040e4812516b10a96022806504860a7408881d70092120425d9167054a0ba44b442a586c20e0c1d540bb814e47f405d429d83ae011414e80b9022e045447a806506360bfc2c1429d80ca0a1e022824883af019402281d70491097e1a88c4083bb045c0ee84ca8413034c06a8ac71bba444c64a82f106fd0816303808083fb0d841c1804683272d7c6ed80391c71021626280848057052c0318a8900c600ac421880d23ba259a015c06305fe075c10281930056273a0c9d0d314fd00ae0eb80a700ca0c84101829d03fa018c17f81d511f206d40dd802b03260dec19c8ceb02d900ae03288f904061d9c0318eab050e19a4320802b008a090a102c70d00ca075c19081fd03aa23e417f8063156625e499c835106c2018c05c891b12f206d40dd8767032603dc75590ef0c720a1c06784c71c5107f63d381d483af4ed40eac0b900ca057c18e814b00c60cd448641758eda259a0afc0b912d1036603181d5121d02ee03191cf12e902e605c8065014e440410391310ece02ec06c800b00ae26bc2d7801a81b329dc05dc0b9022a029c8808b35086201ac03189cf070207ec05f80650a6a02ec09680c305a2259c092839a8177018c2d540b9814e019429a80bb0172015c031860b00c902e606c80bb00c602e405380650a6a0f0c1c0910103f602fc21180632322273c0eb81fd15a61dac55840d9814e440459a80650176018c05c853507860e0406c806b00c60f0c2118a150ea6426206cc06302be3e1205dc0b9017601940539101040e44c43b380d902ea0d1c005417594ee03660539101166a019405d838123c2081c0fd9131017e14d4211876700c603540ba80d7041201dc03291e10846018c10280d8841308142b94175854a097c25d817481b3018c03291e10ae6115407b80c101b212ec1698f3a81b32ab40e98573024a036406a806b01920a9455e8d190eb20e840768dfd108e3dc2102c06b024a236c104831481b301ac2118ac9155e14641a440bb817e0b4405d40d781b2346406b40bb818601948f08381014e44041039131017e1d9c03180bb2322273c07f8205060619e4005430380c601dc104c30314fd0816880842100d209d205dc0c30702049403291e1014e440410285350846018c035807f166a0e6c4e781dd0e4e0d4405d820907432a8c6f78aac81770c0c05d439b80c603fc03b832d0ae50e0603280a70a6a018c53d41d595260adc54e4161a6f2015e1c08293074207541cd870502c20e0417f83650296166c574869108422c0c2e7805715b60c5c52a43a1a3c205840078a3e87370e040b08c13164d07560b08423164505861c08c1308460bfc1d0816103aa052c4c5898f0b361084149898106ca29542e7897d062e1a4402b897a83ab07541c08c1308460e840b082ff05260d941b8814b0736454c2cd92150c92295418b89dd15aa157457043a18702226c1b28cf90632478460984230742263c4a28c5512f90e860ea839b18ba20243aa83a1075a15745228c6715c10eb64ee8c6713890e8651a8c6715a90e6e4f58aeb18aa2caa1c0c063070247840078a1c87030e04000831715690e0603189c700c90a1e6e28a8280b703dc27481731dc5011e143804700b3122424792130499011e023828709161214000821300c63b5c7d28fa71f52380c7d185eb1375011e02384070499011e0238059070231b48ae805b084a44dc8a489d107362f9a1c0c04700020a4c52f4047808e07de3df8088808f0a1c0fb846d08fa011c3b38001080601f4628828703ee11f42428199084603240db92130da611b41c0879d074217ac7cf8e070e923e621d0cfa11c121d247cd438180c63eb47d58e0507423e5a0fbc2870702123c24581f71f490e06000828708aa0e0423b8489042606dc7d38ed71f3a230476e932e874315842f584ae83ef3e8c7d38e031dae3ea433281f701f501661cd80470806108402c8082873f1e742cd844c87370a4c053438f8296262c57d870f16290e06332811a86df018c9a74287850e06dc203819900c60a4c9a74287822e1d9c5b4804725890a0e141828680b3017c02c435d8c1202b431e40438086203a1a1c5750db1019e47d892f123e274c033433d822e307c03b432fa69e045c03b415f82be0bde26380fa82bf00044a8807d00fe108c07d82f7084240c4288845108e2034c4eb815f25ea320a17bc9cf06c20e0c7a785eb03af2b2455790d315a104e60d281391771071631c89d30579043e16e817a81772924457830118be245c1a880bb15e6045457f84231eea2b5c4bf81d5126e201440387a9106a) (ReplayFast.packedGroup 6 0x1b24031934f036e0d4c73f815b0b1645cc82540458842000403f805f0c6214a438b80c7022a102436880ad008a06e40f685b5046106e61a785230aae37520a0c14b11ba0e3a02fc05f0c6a18b406980010dfe02e208ed0cd0181017e08a805f0526108408a805f13322a34000807f0a5201f406980d50d92102404d828d21864bd401780ed2639017e50d800100fe14a406980d501c601f421084c707b240ac263811c80071084000807d01a603541ec805f0005046621180c90e5a0e7c105405984f6000403f8575208a101c56f814100ae016408c828d059207f202cc00100fe15d4822814100b22cd402b8403080e2b7c03e80d516e618dc190855b0c061e146c284dd099e094c63f414184f606e400085750842340c909895102822cec45a92548283000403f807d080e035456f8951099e03042ba904501a6050406f8029219a3aec32c89ed0dde092c0eb91008283101c000807f00fa254406a8adf099e484c0fe91df028109ee000857501a6153437f8407000201fc03e855101aa2b7c267827a8373000403f8421080e2b7c03e80d5145a0f6426781b904f7021c8f081fc8373000403f8575208a10849688a2d242601f41ec827b080e035456f84cf0806034c756808723c205761be833480bf108496885890372017c9098d030969017e2c4842125a206e42a8800118be017c03f815d0632152c04d84088633145c239847f09690af608b82bc85e318a410d812882f31d6c061414f861e021202ac38113c6260c49180750702260c178892300aa2c34587817916124b0440487ed17024bec9849155077e0e2418e81270ece068c05a8b011e4e0ce49d284bf05aa05541f585b5219631c40a74179961e05e40c4c2b5147105e64c188ab25f606249608809100e1d543ae813f06a2018c06788d502f2053457289ed06d22aea02acb0d00aa22ac1a48a3880ab248c4c1838105e201541b28a9480ab278c587898306a20154588837315290156388866109f6258c402880710221ea43ae883506322b940a686910872216c6468cf510aa432445c8ad901fa03e490381a9106602cc02a431992c620143d48319211a0b0c67a8ae487030e040ef91df14710e06109834886ff1924185866886f7018c4894379822e2d5c03b4349801e35fa1a3c15306f90ce6103917e866b0f1c023401f88da129400f432d8c32052a15ec5c104d60af207ad039111a03d2183c05f07b5087610e84d90cc50c0e1a9869b06c1071635281c485e3126c1ac88fe839b429c0e684ef1e390bbe327861485db173c3889196835b053434881ac830b24140c242e98e3e355208dc1f3023508662b6821885cf0c0407d401f87aa0f5c2a6801e85a70b9c07d41a185a61bcc25581a085a70454173899b22b2120c16986350c5a0c946008001192a25446ea8b9906f10b9e16990cd0df214d418742d38dda014a168c4c501f5072618581c8857703cc3c74181865a033c9918180854b2cb40a5414f9616278c5868b110d1e1c1c0a742a38ece38cc0a9429d847208b46af42999312251427d898e850f2bec1ab8aea8507274c27b852d0dba10aa0f9c29901f5061e0c3881083870a0c74541bf8fba321a013c7671319005600a8026832713340c941b38c620b9a01bc03709f904be237812e835f015c44a41918a1e12420b2c99b02c9062e0d986c682df30144af41378bd206ba097c1bf0b6104660f6834681cf039c74c8e7b08ae3a32073d1bb08ca4eaa063c057086102ee38391e480a7015c76a404586f604541bc4017837e30e2009c13700a6011444b8013002e3352022c0bb0526014c09b80450486031c44b81c2818f031c05d80171a81031e02980130e32031c2ea812e818f01141218017064e04da029c01701760a4c0c8805322fe04dc009804511ea195405d8d41026e012400c8015003a1c5c603811720ce294a029c0bb0322005c02481371a820a34149801300320bbc5d181530aee083c1018255173a0c9a00bc137017601249da829307220e4c0098119002e0054212816f018e45fc176805309ae039a09bc18b01760a1c022813683170a1c05d80150316225c0c8811703e610146a086310e2e136c210891883e7275c19d86848317004c0f9839901760a4c0098045009207fc0c5811709860dac3f9418b8316004a0f9c287061e0114024832503220a1c18780bb051a0a4c00980490656104c204808520ce07ca088d3b50641004e0228013048607ec088829d0546084c05d8049006203dc149828d04960c841c589cd06e60d9408b8455054a093c20482d118fa018c82a814912122f6443882bb019e17ac6ca42a5809202ec088829d0642273408b8455051a0114009824305260d941b9824b03f60a8c109806301ee0a94168c92906b221240a58ac512390a96183839c822302ec1468013008a090c14e80bb0092094414a82a5022e00a4149857702223262152c045002637c48fe81908547004c05d80450526002c08c828d064219cc6f88c4502a60d048f58c98853b0a1c00941d783f6089a009c0bb008a075c0098137997e0a4c1468365049630746f983c48027075c08c80bb002e00540098293139a0e4c1918117053a12ec09b9107018a10940aa80c701cd0a7605d829303ae2734191811707260a3408c80450092006400981ff0546347433f85f1068e11ec21283d10189)) (q (ReplayFast.packedGroup 6 0x26c2b183e300ca00dc149876f0ee60d443c9801f0572074c054401f811a007c02b808f00ca0a4c1a882888153108c52080c90572373c3da87b70eaa20343d984231482179c21080031286299c443841123d606ac05b89c901f230a204dc08f000e100c06490191c62026c7fb409d811e001c2018003019236f469c8d5f1b4a026e2b8806312ad023e001805e803f007c7c2407f8066023a00fc0031af637fc01984071f02100c7b580071f1202342108423019201fc0a5811b07c6023c7b28485003e2fd47b9871f08b235fa03fc00300fd001e04c8f851d9e37fc0018d7b0066032456f8077080e3e040b984031ed6024405487430eee001a04ccb3915be101c0018e951e12389c8058db1201e05cc1198098811b101c0018213011a2b7c1248b391c4e402c04c81731d29026659c900f1c4e0324784902b14f102362108003001635ec7c283e3011a08fa047c0911f023e2403b817301521d0c3bb89bd1d9d02360348f64810f47ac6a0407f9f0a08e46bd407d85920e0a02fc29d23ad016663a910080a7275c2634045811e2ca4648402f8ac200cc031892c80431c4454c4003815a02e4017802101aa00040f680d301da34642ca8045080e000c029805900be336c959825680bf07b4017802100b2000406a80d301da346402984031d5a16540228099080e000c03f815d0da6239c1a88d3100be01f422981350642047203ec06b0846032421f814080bf32ec8224059880e000403e807f01aa3d8c2674053805e100c00081ed01aa034c01080ed1a321654022840700fa01fc02b843123be014c6f986eb0bb20462010c02f0806101c0f68003000201f403f80d301aa108c62880590042017c21880871be6038c4ac83a3161e088c76f40878042017c000843100b200bc203840300fe07b403e8c5100c6108c5458b891dbd017e02c800300421a1401780d301aa017c08a840701c625641d18acd0181017e02c800300421a14017800103da034c06a80b901be094c06b80c108461c8c75d402181a60354000807f00fa07b4017840700be133c0f38b3500b2008402f80b900ae25dc000405f80ae000c02c802f080e034c06a80b905260d4417f80e312b20e8c43a4059805e101c201800100fe07b403e84210006034c49f8059076e275c108805f00ae2cd405c8d4102ca43e4190405f805e100c02c89d70182101c0f6800100fa01fc10880d501a6108449f806300d62b1c0fd805f098a4a6c12590cd0b9210c41ca8365044d017e017840300b2275c20381ed000201f403f8211076e314400191e1097604f45d9820903fa0bbc5cc405981a6000403f8421127e00bc201840703da131c25f89b7011a0004001807f01a6035426580630192030c5f88973020e08a426f404588da0b32017c0b90002000c2bb842103da01f403f80d301aa09541298b99005e035c6ee80ed0892289c02286150df218444888178808b014c001800101a61bcc37a82a10a6a2cd434090cd0109000e000807d00fe034c06a804500b2000c31c925500be021c0f580ad025e108420480c7013a4bd404d84d91c223504131412f815a021c59a81eb00be011402c800100fa01fc06980d51daa1bac063c4210812027497a802f01da281a056c28d0171021e069829b0006017c022863900b2000403e807f01aa07b404384cf15221142043c0b9158e015c0228d4080bf021c02280030c72144402f800100fe2b1c02b832107060df412b89990159021e02280030c72144402f809f166a01140018087084218e423f84731daa1bb4099902b02da0114001863908fe11cc0438421166a3b54376813320560004109805908aa09bc1c5848d032607ec282851100be01fc064828d06ca092c10480c710da023409782c10f2a1d0c3e280ab101e3832097d2bd07522842063c22701f502b66ea8d6b1929017e000807f008a000c31c848d01aa01f4393816108fe097c0228003010e108435880590045000e0018015852602e2001c05f018e02b425f80451eaa000403f80d301aa132c5e3867b12a219c433b91e100fa000c5b08025002a090414b858b085a18fc12d8266818f011402c8409018e000403f80d301aa02b4265805f0cf6254403e8211008a2f1c33891e113ee056c1be8dd5192a04bc8f9842125ea0a320adc00101a60354147809d16c212fa063c00100fe034c06a80ad0996017c33d895100fa084433891e1008a01641c18361000610240db84bf269e09a45b040ad8002017c33d89510ce219dc022805908fe10242228f1f040e090202fc04500be2f1c00091e100b2084c06484210d6206740318c7d185e4bac0b3825f0046027e6a0838280bf18ac319809f03da00048f0804500b201f403f805f21e23c7c210833b0d6240c40568d1904c2031a056c00100fe027c0f680ad00be18cc31590f11e3e01f419d903108421ac486591e1008a016406980d51bba031c6ea825902de0d2a063c37d1799017e0568ee900be108400092d1040e21aa02fc09f03da011402c8001128e346404e80c70b1a017c66b40c7958e02b659a8020813f034c04f8b350535027e0698ee9053d00562028015013e16b202fc47308110116000805f0c6218a431780c701a6035408a80e30dfe011418186bf06de06da022c0d501a6000403f807d022a038c02f86310c5e18a429486ff08421c5c06382ad008a) (ReplayFast.packedGroup 6 0xd82024c67b068500de8f287df081900163488004804f173442740258ab21fa41f293a6803f15c410c4019a236201c3ae88090eaa01d409c8019027e032c0d1401991a2069c5d240158006187a005c2851451001e1be83c7036d000e00191eb000e02e402f8d40800f002c00a86290c5e001c05c805f1216009c10d8059063d005600580070336017c0018321064e14d41018aa9145d001e05c91a7006e017c00a830f0032001c28781a105a5001e05c8767017e00dc02f8015061e469c0058007000600643168635054638cc4d5828b00b240e4192401980be108c08b8379067a01dc159826a802b002c31786290436002c01b805f002a195433882e6802b02e48d3800b0c6218a43178717006e017c211815300da0a2c34d805906020064017837923820acc2f9400b800602e4005805f004a0c3c17f801f1552005408a80070a1e043403e899b09320db43b14025802a0454012401f802a002c08a805f004a433200ac0150016017c00f80b9219a0bfc06f830e803f007c00582ff1f2233fc045401f80160bfc09e400b8842002c35280b900be001c001842300ae4694024835106da014c22a8025168a02147e08c97003e4704139405380920d4405c91a500ae002c02f81172382307c03f805314b101fe02f800b01724694001804906a201fc5a291c1183e2fb432a811700ae001c040808b10de09d403482a910c628da040c71718121024959806f01d2111410e407fa3820cf2024c0b9234a015c005805f08461b4c08686cd09d201241bc833d0566404c8a585f2809302e40018ea715521b4c28584e90d9a155408691a500ae002c02f8423168a1c5c024807f202617cc1598b4880ff000c02f8bed022e001c2118c1f036e17cc5a48af30b3e1774079842f0a762e5417e80f504e9015e0018b4080171a9405c8007022a002c0178421004a143c0868547010a30241b68fc1192e015c03e9395087a4bd4898407d80062aa4287899b000e151c0128013022606445d49055048d015e01784550172001c00184230b42007e1328f871e7e219c766400b80be04540018b450016009400f8117147e014e0018376804b06cc38b80070842143c5298c09004a0f2c17d404986da28c2017c11700ee007e4ae8b0c803332dc31881150679001e00c80070092296c0018aa90032100c00389d7097e4aac40a854108420a9c3f783d92322215a003c063000e007c0324007851a00bc00c8007080e000c06484a305b22ce404786fb0cc20ddc233877b012617ac5fe402f8006101c645824b080600bc029801f078a44e451e405380063a9c20188e7003e28f2017c003080e322c00f8007080e100c21180c91482271451f85eb09de137a00fc0190006092459c8b408033014c00c801f00ae101c0018081009200bc03f8087063e093402b808d003a01f2046c6731916090c1468297188a0d041a34087811a007a03fc01f00ae000c03f808704ca00bc040803100a6007c00384030842000c06486a503362e544ed8edd0e96416441388290e861de49578d331bbe1fd4712407f805e020402483bb0062014c00f8057000e101c2018421000603248158a7300fa0d7435f86c5172a08141e4807f126500be00f802f011f000c0058057064d0206029801f00ae000c2948b45011e014c822801f000614a420384030842336c2a2805717da195404d808112b202fc0ee409ba0de2e547058f2e811f014c00f80030a52002c02b84231afd006600c85492089014e029802f8cc200ba03fca9f0e9609f42d388b7255d00be003840300060324396802f1a66377c86e8b76805f100c064872d000e000c03f8ef5005e356203fd355000d014e00f8057064e000c00f807f0016185c56f80531b36000c201801f00ae101c75381c709c2023483782ff0846023c04d89b5134a26fc3238844813747044d1904d135102664c491c112fd023e2f6814b0b361c4c63b8b1a80a7007c001800b15be101c046821300fe41bc02b8007080610840648bdd044a01f436286bf0792014c1f1872c811b015c190407f80ae000c23b8b44803f03ec01b801f0e6a0c02029ce131fb23f7c0c18eec803f000c12480030612007c3428adf0caa10846328ebd2586101c5548c8b052609b4399401f80061f4401b830e800f1084001800705fe007c029805f219a0cac189405f80061f42029c01f000e0bfc2108003098a131c23687310fa2433200fc003003e001c17f868515be04ec77490cb2586101c2018ea709ca40fc805894b26ee23ac0b18300803f001c17f840708061084001805f003e15d41db8bb3097e0ba4753824909ca014c064895b05d60cfc27b8e2d202a3fd40318a6b1e19017e00382ff080e100c2108003027a120c25f82ff1d4e4b0c12488e70602014e19581be803f205400382ff00064b0c993840700063a9c81f808f000e0bfc21089c5003e0cac180401f9ace3124510817325c5001e001805f000e198420180030192007c1c580571af63dac6ff8063012200cc055873d0f220b041a68f84806f000c124401f803e000c01b8099049100de0038661080e100c00180c9001607cc6bd8f6b1bfe014c03f401f800e108c520859b000e19841938f84800f100c21080c9013a001c7888de31df200cc04883e300c602ac779873b00d2411c40c8eb0800f0274046808f000e000c06481e323ee))) (q (q (ReplayFast.packedGroup 6 0x8342f084fb22422b8c128885d1e4e080c1078001001e0c3c19383d920520ebc0a74061883e2bc2022c4fb222e201c41a875d100a1ea43838387276233d40a6817f0d22216c05086b70bee232c022818c80430454030811700b2008400e8717207601b400e8717092e21bc21789d880db007402c8c07080e266a030c05904ed011605980448043225c0aa81150182006c1a8801d00420e1438a82b723820bfc5e4813d09d200644f54021801e01d400e805901ba008417f8684804303ec18d802115f50166031800f00c2007404587170d961a644cd806d112e22fc08a80590aee02b40378207022501be03784bb018901be07481170e4201ba02cc01d011604f400d8351112e22fc17f8099022a1c5c5c180ab00b2031425280b9262621d205ccb7900ea05548e0808c8157225c0a9408b80da225c00d86c101162f9c329824122ce047a036c8970bbe026a030c1151512018411a815e80c3273c00d8351003a4edc1b4831d151629f409e8711029a13a4469812d269d008e07f90fc80370074526801d0da6101c00e8bbd001e15546038363097e1a5c366801b0672026a00ec01d00c201b401180ab2196417453b40ab803a01e618e800e80c3007407785870cf6223a00ec01d0c5218bc030821b0b150186036801d0cf6092465f81650c62045435f869b0be609ac0db401d803a1afc138862f003a02ac036820704850076011806d0e2e1b443178119003a09240308a7680db01b490980ef0b1601e420f80b91ce901e604d806d01de18bc33880ad0c6215e4097406d81de18bc31883bd00da311434c86bf022a18c408b802302c206bc0de830300f231ec1484079822a18c4036811702c2008c62280ed1326070407381690bd62d5a036c1630c5e18a43188a43018e008c04d83fb0269008e314862f026201e435e86c90e2e101c04d80c300da162c329802281df18a4317821a80f318bc314821b0d921af462280790e2e0e5a03cc6bd0e2e01b436480790c5e031c1e0862904ba03ba03cc1650d7a1c5c036858b0c6204548488b4900f2067a0b2c1150c62045a0b0c63102c203a40b1c6290c5e04c20b0d3b700a900161ad800482bb11540e2402380460c1c560401b8ca602b400d857682b705cc4ee413989f204e40c0415591320212097c629025e086c2c78207001d051e1b889c4801f051c0328cf9001e27b4146909b07d90186774868700c20954063415388064e9404d4151946a29144e28c8d147d051e44b80c8828b0a1c0a88b4882834c144c5413b964e263c0788ae0826b482420441338e52024a098c7670441000e00181f6825f1d9c178405580060152095c003030904a6001824480cf000c0334079800601e2080c7670201047e00182d4823b000c0aa401d8ece007208dc00303c904663b381ee82271d9c0a24107800631b207ac76708a103ce00189c081db000c48240e980061e92071c00306b1037e3b3844a81bb1d9c54d40d780062f8a06ac00322f5034e001873e8197000c5b1401b8ece006a064c0031231031e3b38e4c81871d9c72540c1800623f205fc003126102e6001907a816f1d9c70840ad8ece04a2055c7671ae102a60018860813b000c42f409b8006109204ac0031245024e001891e811f000c497408d80062482044c0031239021e0018924810b000c4944083800623ba040c003120501fe001890c80fb000c495405f800623ea02dc003124d0166001915c806b000c8cc40159b16002c2f580630ac200546be8d2d080e100c6c38d810b4e424c410882720ae1d0c9398d831ec606dc6928035248900566a9806300b60ec4696800b00b21ddc3bc87c510e20eac560805f1b0e10146c580151b01017e69688e318f211946c681b71956360a02dc00b045a354a02cc5670fea25246964057935e0c84018404780620922021c5f90bfa05ea005ce071f5e070c76d800b1f56011c7c7829300ca10141098f9920fe1de400a400b80ae06dc27480471f1e3ebc76d81c300163624115805880173b6c02b81b709d2011c7c78e0700163d3c7d78a03043e010c1fb92192765015e7d78e0703860a4c02d404788063e6470380471b123ebc2998eda802b15ac3ec88290029002e7038faf00be3e3c02b81b71db6070c66592891f561154202800b1f31017e7d784071f56011c17f8e0708063e6476d822f0305017604880dd162e49ca02bc27100ae4c9a02cc3b11db63eac43886bb27662b0465583aa80af0bfc029c00100060bd2021c3b10d76280c7d78edb1e36010c3e3877913e500c644b93b5084602241209399084607dc018805700a601f2018c4230112084c0fb824100ba020c01891991dc231f403b8f3b186a21e426381f508aa1ddc4d88871031e37d2029c05f084613140fb8053075e441c866871900b20e0c668405f8846017c044407d85023cea02bc8970846022402b805fa73209e202bc0530846025427480892292241412081f7051a0174149910722821e9c12882950e02051c02b8f01026203ec25b88f10efe14940fc805f083e006462a814d035604aa02bd1070e020a34128914109d2452489b811f00ae3cec02fc1470846025417988f10efe14940fc819d22360534065818680af0a34120829504a2131c8bc85770dfe0b3c0c5405386a20a4c44b805300ae016628882f680af1e9c1b0405386a21d9c17982931786) (ReplayFast.packedGroup 6 0xb7c16e8195066500de348838702fa02643d882db19e9000e001802f807628fc15a80848007000c01d808500ae4bec18e8adb065a2622001c003006e021403a8988800702b400180d502560aac02b4003815a00bc035800300ee03ec0208042815b00ec042814b056e008401d80851312000430c80aba5f62b6a017c0ab08aa00ba055c45505ed00be01791d500ad010e02c8b2700d6000c01d88c3118a021458684bb162626240008a6f024e084c3a887eb076231f438283a9076a30d47668ecf185a1ef41df85910bc616e44098043093d027e19486a513d2184c04dc14d118d02660e581ac81230dcc00d406d88aa045c330815d01961a940368091056a0af2048c455022e19840ae895d09ee038c4e990050c924bec048406d88aa045c352806c812f25f407f89de81234c244bd406d8296166c036815d0069023600f8034801300240a2408b8012050203ec00902a50156004805480f70024520406f80122a2a036c00916ad01a600480ea805b002401640618012047a02ec0090235015e004815480a700247ba404f80120322026c00913d501260048adc808f0024575403f801201f201ec009131500ee0048b22806b0024595403380122c72018c00903a900ae004809a803f0adc047401793a6034a005c15f0013002c0048897276a0c9a005c00b0012000400f88970baa4ed41578017061e027c01b82f710f2107c288810105f23cb47e0400b8012000444b83230096002a012c08f010a017c42d8092803f00241384017861e0b42006c3570125002e09480368013002412488970019002600588970baa4ed48a4827f003e00c411e885d1a4e45fc0dd81b5012e02dc01a84c700ae2e4c00b84050a1a0aec004401f912e00c401593b50f4e3502005c00b00620924005c8970016003617081108017175413f81068013002410985e125a2164c0ce8c2f11023f641ef8fbc8013011c6e4800d0bc2084c01280330076220480a80910012002c00f8adf1d3a05cc0f8400b801a17841098025006600ec440901512ae18840bb817300163a74095805280770094019803b001a002410985e11b92100c7f98ff7068a41fc7fc8773212a17143528c0d1fe100ce00480330806386a019c025006634dc71882130bc2169c6e488908067009457e8e310012084c2f08dc9080601bc70d8293212604ac41482371b9900966f08f11001a009401980090bc2169c7858d5d1b9201bc149812b172e390401c9245169e1cec2af8a3b20ae0ef423b92731dfd00ce00484031ded009600680090bc23c44785841f08063bdc04885a70066009434f8f130d5a16fc413874300f500ce027804d1de201a4757402580122b7c720800d172e3c442018ef70b4e0e942f08f0b006601bc1328b4f0a6e017478380491dfd0036203800984261784004800d1faa383c7df85a70bfe3b9a006c06f04ca00242048293004a04ac0068455007a33f444b934c801b084c438800d1bc100f689b84550baa0e9a012c06f0526178400484090426090c9cc8bd9121207fc0a485ff049e4a342d3803f07c23f6a006c2130bc200344388f10801b00f41fb92cd1ded002620f82130bc21014036806f04ca022c97a84c9004a08f463e82930256064c0068e0f1fa23b9c7908e7b20fe17fc0b987770a721d0c0578009250500361098061001a3c2c04683f6801b084c0308193047a01ac17f808d07ee16642848ce31d5e2e5c72085390f7a1f1c3e18b5d208e1d3c3fe8009001a080428093370209023622a90f322e630f2030ce2b1bc2330c6e6402580da1014012806112110096046803d04ca17841098243273207fc0a48025103a0fdc1a284651b762e4413a408d84ca17841098d951c1e3f4401980cf18fa090c7739399068a4bac0ff85d102e62e4473d408b851a01ba036c06d00df029c8fe802a80db018c20290151faa084c03682931e2204ac43884651d3901b65ec8061a0aa090a029c0cf1b7100fe6ca8d5d1b7628646a44003800600dc7ad8f5d0bd63b0411680630f56014c03b803f25aa1dbc3bb87730f921d0c84a8703173e437429c8f530cc210146fa8f5902e602bc00480311482090482a8f510136102c1e7849d05a1000e00180379af6354465f8d2b006e35bc0368d7303060182036c037080635ba030c4071aed00de6bd83b1006e0ec46958d51042a085c83f876f064a415c04d840b08264a9c6b940379a5635445b78d6f007a35e465f87d70ede415c192905500d24ac46b94021804201844bf808d00ea00da010c08d0622057c0648af900de03cc29880371012201457887550f521fc44fe910f1e4e2b5c125802113c225fc9c5909902960bfc793824b02be45fc887806d10a6056428683f9023a138444690ca80db2b8c57b8d9b224900865718afb01e62be4046885b15fe00840a583e7077e4e9408e83eb15ee13bc59840378816026c3d3806d13c200dc4bf406d82ce2be444b806c806f023405a80370816026a01bc08d15f201bc8f288051016018c3a382f321de03443ed803680df023438687070296008457f4037807203dc57c841f15e2059c04681d1115a22c453f86a905e62bfc998933704761c1c05d81a50246048456b8af5100a1fc43958091006e103c1df86df190e4a6c21384d115ee225c816406d92fe2bfc04680bb00ea052c0788ad713c202340318a7f0baa)) (q (ReplayFast.packedGroup 6 0x22244458001005a2a1c0178a7d19ea10e406d817f00720112017c00100c62a0c282807f0012000c89d913915020fac176402d8b7216ec88b8807106a1d7440287f10fb643ac5ed868f13ea44d401c80f9014243242be85f51066415c3f188130e4a0fd421b83cd181d00760318013139e000c03f8009002e445c403875d100a1fc4005802100022a0c0d9801d0036016454389a706a243ac53e80f707ba143c2138494803f018c001807f0012005c88b87110026273c00580210e3e259c403883510121e840ec93b114fa019445591df25f60d440da8a7b218e029c1c48125150e3df400c9342802f005c009c00b0042018c032803106ce004a00bc00b0042018c00189cf12e213bc38d8a87005e01940188013a5f6182a005c06300fe0adc0044005856a0022000c00500ca018c0028001139e000c005802106ce42e497d814b151e05d453d400b8012018c00282b700fd0016009875700260454005814b000a008400180170266023a005c00f0026469c00b808f0016000c00480050042076c2978807106a20143d483850e220a4c1a8836b2026024c17f8a470d2217940bd801f0662092c011d16b01ad007e32082ff05860b748af8088802f00240028015856e0082009c009000a0084000801e800b004c0a5800f139a00044f689df00c6004c0a5800513de1a4400189450016002402f911710121fb43aa81d911564bec18e835113ba42bc09286172706118483282e913c9004e0018001139a2514005800900be445c404883d056a271497d89dd11b21db41858ccf03f627bc30b902512c900460ef83710332004c072400b8002115400184e909ee13ac00a80170022002c4f74017800613dc00080090042005c00fc2b700bd005e0048021022a007a00ac00309ee000403189cf022a2a3a008d05d0d3204544f3400b91521972002c01b01220dd44e740018006073c00484f90a5e20443dc8001000a008486987bb056e002c003c01501190016000800700c601fc002814b02ce115400180090e220cbc4b3831d15da01cc50e4007800a052c03c816708aa00140a5811713da02440008003039e002427c852f100e1d74447807706a2025c62a801080030bfc00b80010042002422a82b702ce045c17f80cb01ae001c016804e80030bfc00b80050296000c0e7800909f214bc403875d02ce115401a89ed111e0d4400880010126032c21c401195de008c4c7400180024bec002814b05fe00d4447835113da000c0e7800909f214bc40287a90e220044295897b12fa26041c4814d0d2247bc2e7810e802300140a582ff006a223c1a889ed0006073c00484f90a5e201c3ae8f270496216c09c897c800300140a582ff006a223c1a889ed002e000401b8a448003000400840378006073c00484f90a5e201c3ae8955013628d201ac2ff006a0d44031807f000614ac4b34035800a223c0a54017800a052c00181cf001213e429788050fe2018c00d871700b200740178683002e02441b48a87150a10a453e40178006073c00484f90a5e20143f88021056e002c01b805b010e10a40494005807600d417f866102ce001405f866108aa002460e863900da023a002c03d007600d417f80170006073c00484f90a5e201c41a82b70042307497d89ed15c2001456a403d807600d417f80030cc2073c00484f90a5e201c41a8167009e30744f68067056a29140028a34807700d400b806314f601940318661157d00d600b800900c600d403f8a7b056e008497d8064806b00d40018661039e002401d803d011e18742f58282807b000c0048167007e198422a8639007a002201dc035002e00240018c1d00760ad401f895525f625ea01fc711263e029201dc01700060024388808901060c5c0948aec806b000c0e7800909f214bc40887b9004200d461882b7002900d600190d30119005e00181cf001213e42978809107a059c38880170076010401a80b105fe00fa020c0090006073c27c852f101220f40b384550c920b5c330811700960c8c33680770b3a09aa01fc66108aa00240018c1d114218e401ec06d131d00ee00181cf001213e42978809107a00d400180090e22018c8e88966806b166c0044017800619840e7800909f214bc40887b9101220f4010879f060a0adc0058017002b00dc1aa809280130024010806300de000c00a803500760d941b8804706f6013201dc063052601ba019c8ab001d00560048021000600fc0ec806300de3074048811505fe052c01e804d0e1a4774404880b10221d543a3801500660c540a181ab02e20342019c03f019a01cc03d8317009207240b581a8802b0454026806300de0024010803d0122052c1b9803f000601a400a80cf13f2040c019401580120084031806f0122052c1b98c1d002a055c045403786da00da016c05d22d50026001838b007e018c03782b100f600b400491c0805b0e2c17f802d00a500261a88009006f0174145402f803a40ea001c96d00ae00ec01b8b0300062624017804125f60a92020c00305fe3074593804113d200ec04291df11561c7c0da836515d24bec56d81251e4e092c46687ad0f5e1d543f68761013e2c3401480d900ea2c4c062864d0942018403e90c1027d01061af8002807702140e88988806f021405a803b0b9e000c17f89ed15d200bc6f989e9183a2c9c309870501561a440a68387006e) (ReplayFast.packedGroup 6 0x50006001c05f80050002023c0038021001e017c00980148003001c00182ff0002001404a812d017d001e00182ff0016307400b4003801a000400280950016000c0048711000e004402f801701220dcc081814b0516016c041824b09de309440488050eaa1ea43f8801901261a4c892833707ba05c40e4843b03c100660008005012a002c34d8938802f004400589ed002b001404780090006017c4b188050f5213ec00680a9013a1c440318093004a05341ad89150b52234c2dd85e5032e00e467a85fb24a6036c39d87970c96204a008c9cd0015001e0028003000e0082006c011002a0e2c0018005000f003402f81cf001600244a188110f72434c0038dce802300541c58011000a02fa00ac021000a0054047909b001500560018005001a017c0058c8d13da024a008c003000a003402f800b0022023c6468093002627b40104013800a000c1c590d3009e017417f802280230014006805f0002025400580030122006c0d9802106a2016c0e68bda801b0034007c0050022003c04940118eae002a007c0050106002c67c8021001e0c3406b808113fa00aa007c0050006002c67c8021234e023c1ab91c0801b052c002800b0006020c007802126720d4408a828b011e0944006400f800a000404a802700150016005800300120014274801d0022004c1b9800f002a13ec00b92fb063a27740a586190531005e0058005003a005400184fb002600a40044015803a004c005837300120064005800509d20074008801306e627bc4f68aef029a0e1c007800303b24bec18e8ae102960a6409291dd01e22014066818c801f0074005801306e600142748011001e000c00b89ef09de2c8400f92fb002a2b840a588a1131d007e00e800b00260dcc00f8017803a002c00980050012000c27d801700530ad40a3401780160014274801d00221e3400184fb00260dcc00792fb13ba00540a588a1053100568ef81b1036a427401492cb0dfd004e002801d001613a4008800f13da0024001828b0496004c60e888f17a20a640a581fb056a37a41e292fb15c213ec46c400f89d2002c000800313c613bc27d8b0b001e2c42009c2ff00160074145824b000a13a400889ed0012004c2e5899d052e0a6400a814b056a0f1497d800900064774404883d03b2176c03a8b3f0d5a04ea00ac00b0516092c4f688ab043e0f12009c01d0066002c00e828b04aa092c00284e9002600b436989650646083c06f401382960bfc005800509d2007400889ed000600243888299056a47741e2880925f61d5481b80bd1166056a008ccf9190a37cc1b880110dde43a41c68198801f1a6482e400580120054009800f005e002c4f68017002600144aa8027148a28d443e887f0006002488b88070eba07640a889c5014610e41ad80f9008900be00980090002062200bc00b00120adc84d80208027004c00492fb0029004e005800100262b6400b8ae1003a024460e8323005b0dcc85b81b51272043434a86350dfd007600a8008802f000c00491170026229c40388350eba20140ec800b0e2225ec00b814b056e00844f68ad50d22186c01689dd003a05fc9d8885b0c8a190c427402d8016000456c80279be63214377902f21d203d447640178012004c00b802713ba0d9c00a40278006002488b8013002e229c45288070eba076400582b7004227b44558ad506a210e407c802c802f002415a8a328027002400a800b002e004c00f80910646307200fc00900330ad452240138016005c2a7800900260ad44e24013802e002c4f680030012000400982b51469004e88b8807106a1d7440287a903b21c44348817f276210e442d8cf506b6215486480a301b63244163878b0f121d3441581090c46004c6f44017801627b40018009222e201c41a875d10121e8440281d90002005c00f814b0e3e22fc67c91df00aa0c740da802901b200643268b1913ca31545734019801627b400181d90012445c40288090f42201c3ae8835002e007c0a588bf19f222ac1a8800100aa0c748ef81b50e3e00a406c802705ca07a400c8b1913ca2b9c45e82c5005900660018009222e20243d08017001627b40ec8805100e1d7441a801f029622fc67c88ab06a2000402a831d23be06d438f802901b2009c09282e305ca0e243f6871120ca00bc00c89ee805f03840018009222e201c41a88090f9a20140008711005e277c35c819700ea0afc2dd85e300a20fa2017c00303b200243888018805b445c403875d03b2011407e8438804f000c0049117100e20d43ae88090fda0764388897d131e25144c286b902fe1a4421c90650b76028c659918a803f002c00186491bd221a44e680090cc2002c4f6889f0006236400e909b0da900763d4871102fe1a4467a93b1032e0d6c42d861b219217dc013401783f622ec0fd83890006002488b88050002052c3248013001645fc4f6800100060024388897d130626042e7819702f6263c349837312ca235c4c340138c920e2488b8807106a202441e87a10eaa2014388830b0cae4e2c9a2837f23a217dc06d80710b2e20643c187810e9a20ac3cd810b0c4a0b2c09b93b08017018c03f896700ea018c004807f00260ad450e800b00424bec2e4401380160084009835111560192009c01d00c62a3c00f8013139e19844b3800300fe002400b9117100e1d7440287a903b2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30560 : (runProg 6 (evenMask 217) (s30560,get4 s30560 0) p30560).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4389 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6185 := (m.poolC false [17, 27] [30] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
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
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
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
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h36 h44 h70 h76 h82 h87 h88 h90 h100 h102 h104 h112 h116 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u23 := (R u87 Z1129 87)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u87 (R u79 Z1599 79) 87) 127)
  have good : Claims4 f s30560 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3749,(R Z7836 u44 44),(R u1 Z4 1)⟩,⟨Z941,Z5175,Z941,Z941⟩,⟨Z1923,(R Z6100 u70 70),Z1923,Z1923⟩,⟨(R u49 Z2932 49),(R Z6981 u70 70),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z188 u76 76),(R (R Z4200 u26 26) u90 90),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1093,(R (R Z5332 u26 26) u90 90),Z1093,Z1093⟩,⟨Z2175,Z6411,Z2175,Z2175⟩,⟨(R Z3119 u116 116),(R Z7142 u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z477,Z4768,Z477,Z477⟩,⟨Z1399,(R (R Z5559 u26 26) u90 90),Z1399,Z1399⟩,⟨(R Z2370 u38 38),(R Z6667 u118 118),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3264,(R (R Z7281 u82 82) u118 118),Z3264,Z3264⟩⟩,⟨⟨Z696,(R (R (R Z4971 u26 26) u76 76) u90 90),Z696,Z696⟩,⟨(R Z1551 u90 90),Z5851,(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u49 Z2598 49),Z6831,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3503,(R Z7683 u118 118),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3810,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u24 Z977 24),Z5196,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R u104 (R u102 Z2060 102) 104),(R Z6163 u118 118),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R Z2987 u26 26),(R Z7026 u70 70),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z249,(R Z4300 u112 112),Z249,Z249⟩,⟨(R (R (R u87 Z1180 87) u88 88) u95 95),Z5351,(R (R (R u87 Z1180 87) u88 88) u95 95),(R (R (R u87 Z1180 87) u88 88) u95 95)⟩,⟨(R Z2212 u44 44),Z6495,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3166 127),(R Z7172 u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4815 u26 26) u90 90),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5580 u26 26) u90 90),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6708 u116 116),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3299 127),(R Z7359 u116 116),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z5000 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5934 u44 44),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u36 Z2667 36),Z6855,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3575,(R Z7721 u118 118),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3862,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R Z5232 u26 26) u90 90),(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨Z2113,(R Z6212 u82 82),Z2113,Z2113⟩,⟨Z3018,(R (R Z7050 u82 82) u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4404 u26 26) u90 90),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u24 Z1208 24),Z5407,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R (R Z2291 u76 76) u112 112),(R Z6563 u118 118),(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨Z3213,(R Z7228 u82 82),Z3213,Z3213⟩⟩,⟨⟨(R Z588 u44 44),(R Z4894 u112 112),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1482,Z5607,Z1482,Z1482⟩,⟨(R u113 Z2525 113),Z6738,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3376,(R Z7592 u44 44),Z3376,Z3376⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z5053 u76 76) u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u36 Z1770 36),Z6008,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2775,(R Z6889 u70 70),Z2775,Z2775⟩,⟨Z3635,(R Z7754 u44 44),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z3995 u26 26) u90 90),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1069,Z5265,Z1069,Z1069⟩,⟨Z2146,Z6263,Z2146,Z2146⟩,⟨Z3071,Z7117,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z426 1),Z4701,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1364,(R (R Z5520 u26 26) u90 90),Z1364,Z1364⟩,⟨Z2343,Z6607,Z2343,Z2343⟩,⟨(R u63 Z3239 63),(R Z7248 u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4934 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1516,Z5751,Z1516,Z1516⟩,⟨(R u49 Z2542 49),(R Z6763 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3456,(R Z7655 u44 44),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z792 79),(R (R Z5104 u26 26) u90 90),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u36 Z1822 36),(R Z6063 u70 70),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2859,(R (R (R Z6914 u70 70) u82 82) u116 116),Z2859,Z2859⟩,⟨Z3686,(R (R Z7788 u44 44) u116 116),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3760,(R (R Z7843 u44 44) u116 116),(R u1 Z8 1)⟩,⟨Z951,(R Z5179 u112 112),Z951,Z951⟩,⟨(R (R u102 (R Z1975 u70 70) 102) u118 118),Z6112,(R (R u102 (R Z1975 u70 70) 102) u118 118),(R (R u102 (R Z1975 u70 70) 102) u118 118)⟩,⟨(R u113 Z2947 113),(R (R Z6990 u70 70) u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R (R Z4257 u26 26) u90 90),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R (R (R Z1123 u70 70) u82 82) u88 88),(R (R (R Z5336 u26 26) u90 90) u112 112),(R (R (R Z1123 u70 70) u82 82) u88 88),(R (R (R Z1123 u70 70) u82 82) u88 88)⟩,⟨Z2179,(R Z6431 u44 44),Z2179,Z2179⟩,⟨(R Z3123 u116 116),(R Z7158 u44 44),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R Z483 u26 26),Z4781,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1403,(R (R Z5566 u26 26) u90 90),Z1403,Z1403⟩,⟨Z2381,(R (R Z6680 u44 44) u116 116),Z2381,Z2381⟩,⟨(R u63 Z3268 63),(R (R (R Z7285 u44 44) u82 82) u118 118),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z707,(R (R (R (R Z4975 u26 26) u76 76) u90 90) u112 112),Z707,Z707⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5861,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2634 113),(R Z6836 u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3522,(R Z7687 u118 118),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3817,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u24 Z981 24),Z5203,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z2084,(R Z6176 u82 82),Z2084,Z2084⟩,⟨Z2992,(R (R Z7030 u44 44) u70 70),Z2992,Z2992⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z4372 u26 26) u90 90),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u24 Z1195 24),Z5365,(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2219,Z6535,Z2219,Z2219⟩,⟨Z3183,(R Z7180 u82 82),Z3183,Z3183⟩⟩,⟨⟨(R u15 Z525 15),(R (R (R Z4822 u26 26) u90 90) u112 112),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1447,(R (R Z5584 u26 26) u90 90),Z1447,Z1447⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z6716 u70 70),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3320,(R (R Z7389 u44 44) u116 116),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z734 15),(R Z5010 u76 76),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5956 u70 70),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2707 49),Z6870,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3589,(R Z7726 u44 44),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3868,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),Z5240,(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨Z2125,(R Z6220 u82 82),Z2125,Z2125⟩,⟨(R u63 Z3025 63),Z7057,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z353,(R (R Z4412 u26 26) u90 90),Z353,Z353⟩,⟨(R Z1259 u26 26),(R Z5412 u112 112),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2295,Z6571,Z2295,Z2295⟩,⟨Z3222,(R (R Z7233 u44 44) u82 82),Z3222,Z3222⟩⟩,⟨⟨Z618,(R Z4910 u76 76),Z618,Z618⟩,⟨(R Z1495 u95 95),(R Z5647 u112 112),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u113 Z2529 113),(R Z6745 u116 116),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3412,Z7633,Z3412,Z3412⟩⟩,⟨⟨(R u15 Z759 15),(R Z5069 u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u36 Z1774 36),(R Z6020 u116 116),(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R Z2779 u38 38),(R (R Z6896 u44 44) u70 70),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3642,(R Z7759 u44 44),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4067 u26 26) u76 76) u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z1078 24),(R Z5299 u112 112),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2156,Z6280,Z2156,Z2156⟩,⟨(R Z3094 u44 44),Z7122,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4733 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1370,(R (R (R Z5528 u26 26) u90 90) u112 112),Z1370,Z1370⟩,⟨Z2348,Z6615,Z2348,Z2348⟩,⟨(R u63 Z3247 63),(R (R Z7255 u82 82) u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z676,(R Z4939 u76 76),Z676,Z676⟩,⟨Z1530,(R Z5824 u112 112),Z1530,Z1530⟩,⟨(R u49 Z2546 49),(R Z6790 u116 116),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3463,Z7663,Z3463,Z3463⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z5111 u26 26) u90 90) u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R (R u36 Z1844 36) u40 40) u44 44),(R Z6071 u70 70),(R (R (R u36 Z1844 36) u40 40) u44 44),(R (R (R u36 Z1844 36) u40 40) u44 44)⟩,⟨Z2870,(R (R Z6930 u70 70) u118 118),Z2870,Z2870⟩,⟨Z3704,(R (R Z7794 u116 116) u118 118),Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3764,(R (R Z7847 u44 44) u116 116),(R u1 Z18 1)⟩,⟨Z967,Z5186,Z967,Z967⟩,⟨(R Z2002 u40 40),Z6139,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2956 113),(R (R Z6999 u70 70) u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z201 1),Z4268,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R (R Z1127 u70 70) u82 82) u118 118),Z5340,(R (R (R Z1127 u70 70) u82 82) u118 118),(R (R (R Z1127 u70 70) u82 82) u118 118)⟩,⟨Z2183,Z6448,Z2183,Z2183⟩,⟨(R u63 Z3128 63),(R Z7163 u44 44),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z503,Z4787,Z503,Z503⟩,⟨Z1413,(R (R Z5571 u26 26) u90 90),Z1413,Z1413⟩,⟨(R u102 Z2392 102),(R Z6691 u116 116),(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨(R u63 Z3272 63),(R (R (R Z7290 u82 82) u116 116) u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z716,(R Z4979 u76 76),Z716,Z716⟩,⟨Z1644,Z5867,Z1644,Z1644⟩,⟨(R u36 Z2653 36),(R Z6843 u44 44),(R u36 Z2653 36),(R u36 Z2653 36)⟩,⟨Z3546,(R Z7700 u44 44),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z35,Z3830,Z35,Z35⟩,⟨Z985,Z5207,Z985,Z985⟩,⟨Z2096,(R Z6192 u82 82),Z2096,Z2096⟩,⟨Z3003,(R (R (R Z7034 u70 70) u116 116) u118 118),Z3003,Z3003⟩⟩,⟨⟨(R Z273 u38 38),(R (R Z4379 u26 26) u90 90),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R u24 Z1199 24),Z5371,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2236,Z6547,Z2236,Z2236⟩,⟨Z3196,(R (R Z7186 u82 82) u118 118),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z555 79),Z4827,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1469,Z5595,Z1469,Z1469⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6722 u70 70),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3324,(R Z7441 u116 116),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z742 79),(R Z5035 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1712,Z5968,Z1712,Z1712⟩,⟨(R u113 Z2743 113),(R (R Z6876 u44 44) u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3596,(R Z7731 u116 116),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3877,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u87 Z1051 87),Z5247,(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨Z2134,(R (R Z6228 u82 82) u118 118),Z2134,Z2134⟩,⟨(R u127 Z3049 127),Z7108,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z375 u40 40),(R (R Z4416 u26 26) u90 90),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R Z1283 u90 90),Z5416,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2321,(R Z6584 u44 44),Z2321,Z2321⟩,⟨(R Z3227 u118 118),(R Z7237 u82 82),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4920 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1500,(R Z5689 u112 112),Z1500,Z1500⟩,⟨(R u113 Z2533 113),(R Z6752 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3432,Z7643,Z3432,Z3432⟩⟩,⟨⟨(R u15 Z763 15),Z5075,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1808,Z6028,Z1808,Z1808⟩,⟨(R u127 Z2834 127),(R Z6900 u70 70),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3661,(R Z7763 u116 116),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z152,Z4164,Z152,Z152⟩,⟨Z1083,(R Z5307 u112 112),Z1083,Z1083⟩,⟨Z2166,Z6292,Z2166,Z2166⟩,⟨Z3100,(R Z7126 u118 118),Z3100,Z3100⟩⟩,⟨⟨(R u65 Z450 65),(R Z4738 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1381,(R (R Z5534 u26 26) u90 90),Z1381,Z1381⟩,⟨Z2354,(R Z6623 u118 118),Z2354,Z2354⟩,⟨(R u127 Z3251 127),(R (R Z7262 u82 82) u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z688,(R Z4946 u76 76),Z688,Z688⟩,⟨Z1540,(R Z5839 u112 112),Z1540,Z1540⟩,⟨(R u49 Z2550 49),Z6820,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3489,(R Z7675 u116 116),Z3489,Z3489⟩⟩,⟨⟨(R Z885 u26 26),Z5122,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R Z1892 u38 38),(R (R Z6084 u44 44) u70 70),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R Z6943 u70 70) u116 116),(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118)⟩,⟨Z3733,(R (R Z7809 u44 44) u116 116),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3773,(R (R Z7852 u116 116) u118 118),(R u65 Z22 65)⟩,⟨Z973,Z5191,Z973,Z973⟩,⟨(R u104 Z2010 104),(R Z6152 u44 44),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2966,(R (R Z7007 u70 70) u118 118),Z2966,Z2966⟩⟩,⟨⟨(R u65 Z237 65),Z4288,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u87 Z1174 87),Z5346,(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨Z2187,Z6472,Z2187,Z2187⟩,⟨(R u127 Z3153 127),(R Z7167 u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4797,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1427,(R (R Z5576 u26 26) u90 90),Z1427,Z1427⟩,⟨Z2401,Z6700,Z2401,Z2401⟩,⟨(R u127 Z3292 127),(R Z7340 u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R Z722 u70 70),(R Z4988 u76 76),(R Z722 u70 70),(R Z722 u70 70)⟩,⟨(R Z1655 u95 95),Z5872,(R Z1655 u95 95),(R Z1655 u95 95)⟩,⟨(R u36 Z2661 36),Z6847,(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3555,(R Z7709 u116 116),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3854,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u24 Z989 24),(R (R Z5228 u26 26) u90 90),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2108,(R Z6200 u82 82),Z2108,Z2108⟩,⟨(R Z3014 u90 90),(R Z7043 u82 82),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4395 u26 26) u90 90),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u24 (R Z1203 u23 23) 24),Z5400,(R u24 (R Z1203 u23 23) 24),(R u24 (R Z1203 u23 23) 24)⟩,⟨Z2241,Z6555,Z2241,Z2241⟩,⟨Z3201,(R (R Z7199 u82 82) u116 116),Z3201,Z3201⟩⟩,⟨⟨Z568,Z4857,Z568,Z568⟩,⟨Z1478,Z5602,Z1478,Z1478⟩,⟨(R u49 Z2514 49),(R (R Z6729 u70 70) u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3355,(R (R Z7481 u44 44) u118 118),Z3355,Z3355⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5047 u76 76) u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1756 102),Z5996,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2755,(R (R Z6881 u116 116) u118 118),Z2755,Z2755⟩,⟨Z3619,(R Z7739 u118 118),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3883,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1058,Z5261,Z1058,Z1058⟩,⟨Z2142,Z6248,Z2142,Z2142⟩,⟨(R u127 Z3057 127),(R Z7113 u44 44),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z406,Z4656,Z406,Z406⟩,⟨Z1343,(R (R Z5514 u26 26) u90 90),Z1343,Z1343⟩,⟨Z2338,(R Z6595 u118 118),Z2338,Z2338⟩,⟨(R u63 Z3233 63),(R Z7244 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4926 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1508,Z5741,Z1508,Z1508⟩,⟨(R u113 Z2537 113),(R (R Z6759 u44 44) u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3437,Z7648,Z3437,Z3437⟩⟩,⟨⟨(R u15 Z767 15),Z5085,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1814 u100 100),(R (R Z6036 u70 70) u82 82),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u127 (R u87 Z2847 87) 127),(R (R Z6906 u70 70) u82 82),(R u127 (R u87 Z2847 87) 127),(R u127 (R u87 Z2847 87) 127)⟩,⟨Z3670,(R Z7771 u44 44),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4190,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R u24 Z1089 24),Z5312,(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2171,Z6336,Z2171,Z2171⟩,⟨Z3110,Z7133,Z3110,Z3110⟩⟩,⟨⟨Z460,Z4752,Z460,Z460⟩,⟨(R Z1390 u95 95),(R (R (R Z5538 u26 26) u90 90) u112 112),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2361,(R Z6656 u44 44),Z2361,Z2361⟩,⟨(R u127 Z3257 127),(R (R Z7270 u82 82) u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z692,(R Z4951 u76 76),Z692,Z692⟩,⟨(R Z1547 u90 90),Z5846,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2594,(R Z6826 u116 116),Z2594,Z2594⟩,⟨Z3496,(R (R Z7679 u44 44) u116 116),Z3496,Z3496⟩⟩,⟨⟨(R Z889 u26 26),Z5167,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u102 Z1899 102),(R (R Z6092 u70 70) u116 116),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u49 Z2926 49),(R (R Z6977 u44 44) u70 70),(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3742,(R Z7816 u116 116),Z3742,Z3742⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3756,(R Z7837 u116 116),(R u1 Z5 1)⟩,⟨(R u87 Z948 87),Z5176,(R u87 Z948 87),(R u87 Z948 87)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z6103 u82 82),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u113 Z2940 113),(R (R Z6987 u44 44) u70 70),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z4208,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1094,(R (R Z5333 u26 26) u90 90),Z1094,Z1094⟩,⟨Z2176,Z6412,Z2176,Z2176⟩,⟨Z3120,(R Z7143 u118 118),Z3120,Z3120⟩⟩,⟨⟨(R Z480 u26 26),(R (R Z4770 u26 26) u90 90),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1400,(R (R (R Z5562 u26 26) u90 90) u112 112),Z1400,Z1400⟩,⟨(R Z2372 u38 38),Z6672,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u63 Z3265 63),(R Z7282 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z697,(R (R (R Z4972 u26 26) u76 76) u90 90),Z697,Z697⟩,⟨(R Z1552 u90 90),Z5852,(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u49 Z2610 49),Z6833,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3505,Z7684,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3813,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z978,Z5197,Z978,Z978⟩,⟨(R u104 (R u102 Z2072 102) 104),(R Z6164 u118 118),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R Z2989 u26 26),(R (R Z7027 u44 44) u70 70),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z258,Z4312,Z258,Z258⟩,⟨(R (R u87 Z1181 87) u95 95),Z5352,(R (R u87 Z1181 87) u95 95),(R (R u87 Z1181 87) u95 95)⟩,⟨(R Z2214 u44 44),Z6503,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3175,(R Z7176 u82 82),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4819 u26 26) u90 90),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R (R Z1444 u76 76) u90 90),(R (R (R Z5581 u26 26) u90 90) u112 112),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6711 u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R Z3316 u112 112),Z7361,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u15 Z730 15),(R Z5006 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5938,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2669,(R Z6858 u44 44),Z2669,Z2669⟩,⟨Z3578,(R Z7723 u44 44),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3863,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R Z5233 u26 26) u90 90),(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨Z2115,(R (R Z6215 u44 44) u82 82),Z2115,Z2115⟩,⟨(R u63 Z3019 63),(R (R Z7051 u82 82) u118 118),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u87 (R u79 Z340 79) 87),(R (R (R Z4405 u26 26) u90 90) u112 112),(R u87 (R u79 Z340 79) 87),(R u87 (R u79 Z340 79) 87)⟩,⟨Z1235,(R Z5408 u112 112),Z1235,Z1235⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z6564 u118 118),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3215,(R Z7229 u82 82),Z3215,Z3215⟩⟩,⟨⟨(R Z589 u44 44),Z4901,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1490,(R Z5628 u112 112),Z1490,Z1490⟩,⟨(R u113 Z2526 113),Z6739,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3378,(R Z7594 u116 116),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z755 79),Z5057,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u36 Z1771 36),(R Z6012 u44 44),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R Z2776 u38 38),(R Z6890 u70 70),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3637,Z7755,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z3996 u26 26) u90 90),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1074,Z5266,Z1074,Z1074⟩,⟨Z2153,Z6264,Z2153,Z2153⟩,⟨Z3082,Z7118,Z3082,Z3082⟩⟩,⟨⟨(R u65 Z434 65),(R Z4712 u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1366,(R (R Z5521 u26 26) u90 90),Z1366,Z1366⟩,⟨Z2344,Z6608,Z2344,Z2344⟩,⟨(R u63 Z3241 63),(R (R Z7252 u44 44) u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4935 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1520,Z5818,Z1520,Z1520⟩,⟨(R u49 Z2543 49),Z6767,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3458,(R Z7657 u116 116),Z3458,Z3458⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5108 u26 26) u90 90),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u36 Z1828 36),(R Z6064 u70 70),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2860,(R (R (R Z6915 u70 70) u82 82) u118 118),Z2860,Z2860⟩,⟨Z3697,(R (R Z7789 u44 44) u118 118),Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3761,(R (R Z7844 u44 44) u118 118),(R u1 Z9 1)⟩,⟨Z952,(R Z5183 u112 112),Z952,Z952⟩,⟨Z1977,Z6131,Z1977,Z1977⟩,⟨(R u113 Z2952 113),(R Z6992 u70 70),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R (R Z4259 u26 26) u90 90),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R (R (R Z1124 u82 82) u88 88) u118 118),(R (R Z5337 u26 26) u90 90),(R (R (R Z1124 u82 82) u88 88) u118 118),(R (R (R Z1124 u82 82) u88 88) u118 118)⟩,⟨Z2180,(R Z6432 u44 44),Z2180,Z2180⟩,⟨(R u63 Z3125 63),Z7159,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R Z484 u26 26),Z4782,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1404,(R (R Z5567 u26 26) u90 90),Z1404,Z1404⟩,⟨(R u102 Z2382 102),(R (R Z6683 u44 44) u118 118),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3269 63),(R (R Z7287 u82 82) u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z709,(R (R (R Z4976 u26 26) u76 76) u90 90),Z709,Z709⟩,⟨Z1606,(R Z5863 u112 112),Z1606,Z1606⟩,⟨(R u113 Z2635 113),(R Z6837 u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3524,Z7688,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3823,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u24 Z982 24),(R Z5204 u112 112),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2086,(R Z6184 u82 82),Z2086,Z2086⟩,⟨Z2994,(R (R Z7031 u70 70) u116 116),Z2994,Z2994⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z4376 u26 26) u90 90),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u24 Z1196 24),Z5367,(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2223,Z6536,Z2223,Z2223⟩,⟨Z3189,(R (R Z7183 u44 44) u82 82),Z3189,Z3189⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4823 u26 26) u90 90),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1452,(R (R Z5585 u26 26) u90 90),Z1452,Z1452⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z6719 u70 70),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨Z3321,(R (R Z7395 u116 116) u118 118),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z735 15),(R Z5011 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5960,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2719 49),Z6873,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3591,(R Z7727 u116 116),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z88,Z3873,Z88,Z88⟩,⟨Z1023,(R Z5243 u112 112),Z1023,Z1023⟩,⟨Z2130,(R (R Z6223 u82 82) u116 116),Z2130,Z2130⟩,⟨(R u63 Z3036 63),Z7058,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u24 Z356 24),(R (R Z4413 u26 26) u90 90),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R Z1260 u26 26),(R Z5413 u112 112),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2300,Z6572,Z2300,Z2300⟩,⟨(R Z3224 u118 118),(R Z7234 u82 82),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4916 u76 76),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1496 u95 95),(R Z5648 u112 112),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u113 Z2530 113),(R Z6746 u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3417,Z7634,Z3417,Z3417⟩⟩,⟨⟨(R u15 Z760 15),Z5070,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1783,(R Z6023 u118 118),Z1783,Z1783⟩,⟨Z2806,(R Z6897 u70 70),Z2806,Z2806⟩,⟨Z3649,(R (R Z7760 u44 44) u116 116),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z141,(R (R (R Z4068 u26 26) u76 76) u90 90),Z141,Z141⟩,⟨(R u24 Z1079 24),Z5300,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2163,(R Z6284 u116 116),Z2163,Z2163⟩,⟨(R Z3095 u44 44),(R Z7123 u44 44),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4734 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1371,(R (R Z5529 u26 26) u90 90),Z1371,Z1371⟩,⟨Z2349,Z6616,Z2349,Z2349⟩,⟨(R u127 Z3248 127),(R Z7256 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z677,(R Z4941 u76 76),Z677,Z677⟩,⟨Z1534,(R Z5828 u112 112),Z1534,Z1534⟩,⟨(R u49 Z2547 49),(R Z6791 u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3465,(R Z7665 u118 118),Z3465,Z3465⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5112 u26 26) u90 90),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1871,(R Z6079 u70 70),Z1871,Z1871⟩,⟨(R u24 Z2872 24),(R Z6935 u70 70),(R u24 Z2872 24),(R u24 Z2872 24)⟩,⟨Z3716,(R Z7795 u116 116),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3765,(R (R Z7848 u44 44) u118 118),(R u65 Z19 65)⟩,⟨Z970,(R Z5187 u112 112),Z970,Z970⟩,⟨(R u104 Z2004 104),Z6140,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u113 Z2958 113),(R (R Z7004 u44 44) u70 70),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z206 1),Z4272,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R (R (R Z1128 u70 70) u82 82) u88 88) u118 118),Z5341,(R (R (R (R Z1128 u70 70) u82 82) u88 88) u118 118),(R (R (R (R Z1128 u70 70) u82 82) u88 88) u118 118)⟩,⟨Z2184,Z6455,Z2184,Z2184⟩,⟨(R u63 Z3140 63),(R (R Z7164 u44 44) u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4791,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1414,(R (R (R Z5573 u26 26) u90 90) u112 112),Z1414,Z1414⟩,⟨Z2393,(R Z6692 u116 116),Z2393,Z2393⟩,⟨(R u63 Z3273 63),(R (R Z7291 u82 82) u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z718 u70 70),(R Z4980 u76 76),(R Z718 u70 70),(R Z718 u70 70)⟩,⟨Z1645,Z5868,Z1645,Z1645⟩,⟨(R u36 Z2655 36),Z6844,(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3547,Z7701,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3842,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z986,(R (R Z5222 u26 26) u90 90),Z986,Z986⟩,⟨Z2104,(R Z6195 u82 82),Z2104,Z2104⟩,⟨Z3005,(R (R Z7036 u70 70) u118 118),Z3005,Z3005⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4380 u26 26) u90 90),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u24 Z1200 24),Z5372,(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2237,Z6548,Z2237,Z2237⟩,⟨Z3197,(R Z7187 u82 82),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z556 79),Z4835,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1470,Z5596,Z1470,Z1470⟩,⟨(R u49 Z2509 49),(R (R Z6726 u44 44) u70 70),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3325,(R Z7442 u118 118),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z743 79),(R Z5039 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u36 Z1726 36),Z5984,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u113 Z2744 113),(R Z6878 u116 116),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3613,Z7735,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3878,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u87 Z1052 87),Z5255,(R u87 Z1052 87),(R u87 Z1052 87)⟩,⟨Z2135,(R Z6231 u82 82),Z2135,Z2135⟩,⟨(R u127 Z3050 127),Z7109,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u104 Z386 104),(R (R Z4420 u26 26) u90 90),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R Z1285 u90 90),Z5417,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2327,Z6587,Z2327,Z2327⟩,⟨(R Z3228 u118 118),(R Z7238 u82 82),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4921 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1502,(R Z5698 u112 112),Z1502,Z1502⟩,⟨(R u113 Z2534 113),(R Z6753 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3433,Z7644,Z3433,Z3433⟩⟩,⟨⟨(R u15 Z764 15),Z5077,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1811,(R Z6031 u70 70),Z1811,Z1811⟩,⟨(R u127 Z2837 127),(R (R Z6901 u70 70) u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3665,Z7765,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z158,Z4169,Z158,Z158⟩,⟨Z1086,(R Z5308 u112 112),Z1086,Z1086⟩,⟨Z2168,Z6311,Z2168,Z2168⟩,⟨Z3101,Z7128,Z3101,Z3101⟩⟩,⟨⟨(R u65 Z452 65),(R Z4740 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1382,(R (R Z5535 u26 26) u90 90),Z1382,Z1382⟩,⟨Z2355,Z6627,Z2355,Z2355⟩,⟨(R u127 Z3253 127),(R (R Z7263 u82 82) u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z689,(R (R Z4948 u76 76) u112 112),Z689,Z689⟩,⟨Z1541,Z5840,Z1541,Z1541⟩,⟨(R u49 Z2551 49),Z6821,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3491,(R Z7676 u118 118),Z3491,Z3491⟩⟩,⟨⟨(R Z886 u26 26),Z5124,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R Z1893 u38 38),(R Z6087 u70 70),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2912,(R (R Z6944 u70 70) u118 118),Z2912,Z2912⟩,⟨Z3735,(R Z7812 u116 116),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3774,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z974,Z5192,Z974,Z974⟩,⟨Z2015,Z6155,Z2015,Z2015⟩,⟨Z2976,(R (R Z7013 u70 70) u116 116),Z2976,Z2976⟩⟩,⟨⟨(R u65 Z238 65),Z4292,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R (R u87 Z1176 87) u88 88) u95 95),(R Z5348 u112 112),(R (R (R u87 Z1176 87) u88 88) u95 95),(R (R (R u87 Z1176 87) u88 88) u95 95)⟩,⟨Z2188,(R Z6476 u44 44),Z2188,Z2188⟩,⟨(R u127 Z3154 127),Z7169,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z510 u90 90),Z4798,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1429,(R (R (R Z5577 u26 26) u90 90) u112 112),Z1429,Z1429⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6703 u116 116) u118 118),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3294 127),(R Z7350 u116 116),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R Z723 u70 70),(R Z4989 u76 76),(R Z723 u70 70),(R Z723 u70 70)⟩,⟨(R (R Z1656 u88 88) u95 95),(R Z5886 u82 82),(R (R Z1656 u88 88) u95 95),(R (R Z1656 u88 88) u95 95)⟩,⟨(R u36 Z2664 36),(R Z6851 u44 44),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3559,(R Z7710 u118 118),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3858,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z990,(R (R Z5229 u26 26) u90 90),Z990,Z990⟩,⟨Z2109,(R Z6203 u82 82),Z2109,Z2109⟩,⟨(R Z3015 u90 90),(R Z7044 u82 82),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4396 u26 26) u90 90),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u24 (R Z1204 u23 23) 24),Z5402,(R u24 (R Z1204 u23 23) 24),(R u24 (R Z1204 u23 23) 24)⟩,⟨Z2271,Z6556,Z2271,Z2271⟩,⟨Z3203,(R (R Z7200 u82 82) u118 118),Z3203,Z3203⟩⟩,⟨⟨Z579,(R Z4879 u112 112),Z579,Z579⟩,⟨Z1479,(R Z5604 u112 112),Z1479,Z1479⟩,⟨(R u49 Z2515 49),(R Z6731 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3372,(R (R Z7486 u116 116) u118 118),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z748 79),(R Z5049 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 Z1757 102),Z5999,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2764,(R Z6882 u116 116),Z2764,Z2764⟩,⟨Z3620,Z7740,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3885,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u87 Z1063 87),Z5262,(R u87 Z1063 87),(R u87 Z1063 87)⟩,⟨Z2143,Z6255,Z2143,Z2143⟩,⟨(R u127 Z3061 127),Z7114,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4660 u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1344,(R (R (R Z5517 u26 26) u90 90) u112 112),Z1344,Z1344⟩,⟨Z2340,(R Z6596 u118 118),Z2340,Z2340⟩,⟨(R u63 Z3235 63),(R (R Z7245 u82 82) u116 116),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4930 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1510,(R Z5743 u112 112),Z1510,Z1510⟩,⟨(R u113 Z2538 113),(R Z6760 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3451,(R Z7649 u116 116),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z768 15),Z5087,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1815 u100 100),(R Z6040 u70 70),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u127 Z2849 127),(R (R Z6907 u70 70) u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3680,(R Z7773 u116 116),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z162,Z4192,Z162,Z162⟩,⟨(R u24 Z1090 24),(R (R Z5327 u26 26) u90 90),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2172,(R Z6340 u116 116),Z2172,Z2172⟩,⟨Z3113,(R Z7134 u116 116),Z3113,Z3113⟩⟩,⟨⟨Z463,(R (R Z4754 u26 26) u90 90),Z463,Z463⟩,⟨(R Z1392 u95 95),(R (R Z5539 u26 26) u90 90),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2364,Z6659,Z2364,Z2364⟩,⟨(R u127 Z3258 127),(R (R Z7278 u44 44) u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z693,(R (R (R Z4966 u26 26) u76 76) u90 90),Z693,Z693⟩,⟨(R Z1548 u90 90),(R Z5847 u112 112),(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u49 Z2595 49),(R Z6827 u118 118),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3498,(R (R Z7680 u44 44) u118 118),Z3498,Z3498⟩⟩,⟨⟨Z917,(R Z5168 u112 112),Z917,Z917⟩,⟨(R u102 Z1900 102),(R (R Z6095 u70 70) u118 118),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u49 Z2927 49),(R Z6978 u70 70),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3745,(R Z7833 u44 44),Z3745,Z3745⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3758,Z7839,(R u1 Z6 1)⟩,⟨(R u87 Z949 87),Z5177,(R u87 Z949 87),(R u87 Z949 87)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z6104 u82 82),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u113 Z2943 113),(R Z6988 u70 70),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z190 u100 100),Z4212,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1095,(R (R Z5334 u26 26) u90 90),Z1095,Z1095⟩,⟨Z2177,Z6416,Z2177,Z2177⟩,⟨(R Z3121 u116 116),Z7144,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z481,Z4773,Z481,Z481⟩,⟨Z1401,(R (R Z5563 u26 26) u90 90),Z1401,Z1401⟩,⟨(R u102 Z2379 102),(R Z6675 u44 44),(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R u63 Z3266 63),(R (R Z7283 u44 44) u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z703,(R (R (R Z4973 u26 26) u76 76) u90 90),Z703,Z703⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5853 u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2632 113),(R Z6834 u44 44),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3517,(R (R Z7685 u116 116) u118 118),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3814,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z979,Z5201,Z979,Z979⟩,⟨(R (R u104 (R Z2081 u100 100) 104) u112 112),Z6168,(R (R u104 (R Z2081 u100 100) 104) u112 112),(R (R u104 (R Z2081 u100 100) 104) u112 112)⟩,⟨(R Z2990 u26 26),(R (R (R Z7028 u44 44) u70 70) u116 116),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z261,(R (R Z4369 u26 26) u90 90),Z261,Z261⟩,⟨(R u24 Z1193 24),Z5360,(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2217,Z6520,Z2217,Z2217⟩,⟨Z3177,(R Z7177 u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4820 u26 26) u90 90),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1445 u76 76),(R (R (R Z5582 u26 26) u90 90) u112 112),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6713 u70 70),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3317,(R Z7374 u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5008 u76 76) u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5942 u116 116),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2700,(R Z6861 u118 118),Z2700,Z2700⟩,⟨Z3579,(R (R Z7724 u44 44) u116 116),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3864,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1020 u82 82) u116 116),(R (R Z5234 u26 26) u90 90),(R (R Z1020 u82 82) u116 116),(R (R Z1020 u82 82) u116 116)⟩,⟨Z2119,(R (R Z6216 u44 44) u82 82),Z2119,Z2119⟩,⟨(R u63 Z3023 63),(R Z7052 u82 82),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u87 (R u79 Z343 79) 87),(R (R (R Z4407 u26 26) u90 90) u112 112),(R u87 (R u79 Z343 79) 87),(R u87 (R u79 Z343 79) 87)⟩,⟨Z1247,Z5409,Z1247,Z1247⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),Z6567,(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,⟨Z3216,(R Z7230 u82 82),Z3216,Z3216⟩⟩,⟨⟨(R Z590 u44 44),(R (R (R Z4907 u26 26) u76 76) u90 90),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1493,Z5632,Z1493,Z1493⟩,⟨(R u113 Z2527 113),Z6742,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3380,(R Z7609 u116 116),Z3380,Z3380⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R (R Z5059 u26 26) u90 90),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u36 Z1772 36),Z6015,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R Z2777 u38 38),(R Z6891 u70 70),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3639,(R Z7756 u116 116),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4058 u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1076,Z5267,Z1076,Z1076⟩,⟨Z2154,Z6272,Z2154,Z2154⟩,⟨Z3086,Z7119,Z3086,Z3086⟩⟩,⟨⟨(R u65 Z437 65),(R Z4716 u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1367,(R (R Z5525 u26 26) u90 90),Z1367,Z1367⟩,⟨Z2345,(R Z6611 u44 44),Z2345,Z2345⟩,⟨(R u63 Z3242 63),(R Z7253 u82 82),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z669,(R Z4936 u76 76),Z669,Z669⟩,⟨Z1528,(R Z5819 u112 112),Z1528,Z1528⟩,⟨(R u49 Z2544 49),(R Z6776 u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3460,(R Z7658 u118 118),Z3460,Z3460⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5109 u26 26) u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u36 Z1834 36),(R Z6067 u70 70),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u24 Z2863 24),(R (R Z6916 u70 70) u82 82),(R u24 Z2863 24),(R u24 Z2863 24)⟩,⟨Z3701,(R Z7791 u116 116),Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3762,(R Z7845 u44 44),(R u1 Z12 1)⟩,⟨(R u87 Z960 87),Z5184,(R u87 Z960 87),(R u87 Z960 87)⟩,⟨(R Z1999 u40 40),Z6132,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u113 Z2953 113),(R (R Z6996 u44 44) u70 70),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z194,(R (R Z4260 u26 26) u90 90),Z194,Z194⟩,⟨(R (R (R (R Z1125 u70 70) u82 82) u88 88) u118 118),(R (R Z5338 u26 26) u90 90),(R (R (R (R Z1125 u70 70) u82 82) u88 88) u118 118),(R (R (R (R Z1125 u70 70) u82 82) u88 88) u118 118)⟩,⟨Z2181,Z6436,Z2181,Z2181⟩,⟨(R u63 Z3126 63),(R Z7160 u116 116),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R Z485 u26 26),(R (R Z4785 u26 26) u90 90),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1411,(R (R (R Z5568 u26 26) u90 90) u112 112),Z1411,Z1411⟩,⟨(R u102 Z2383 102),(R (R Z6684 u44 44) u118 118),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3270 63),(R (R Z7288 u82 82) u118 118),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z710,(R (R (R Z4977 u26 26) u76 76) u90 90),Z710,Z710⟩,⟨(R u24 Z1617 24),(R Z5864 u112 112),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2636 113),Z6838,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3525,(R Z7692 u44 44),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3827,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 Z983 24),Z5205,(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z2089,(R Z6185 u82 82),Z2089,Z2089⟩,⟨Z2997,(R (R Z7032 u70 70) u118 118),Z2997,Z2997⟩⟩,⟨⟨(R Z271 u38 38),(R (R Z4377 u26 26) u90 90),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u24 Z1197 24),(R Z5369 u112 112),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2224,Z6539,Z2224,Z2224⟩,⟨Z3194,(R Z7184 u82 82),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4824 u26 26) u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1454,(R (R Z5586 u26 26) u90 90),Z1454,Z1454⟩,⟨(R Z2477 u44 44),(R Z6720 u70 70),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3322,(R Z7429 u44 44),Z3322,Z3322⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z5032 u76 76) u112 112),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5963 u82 82),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2738 113),(R Z6874 u44 44),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3593,(R Z7728 u118 118),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3874,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1046 u23 23),Z5245,(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z2131,(R (R Z6224 u82 82) u116 116),Z2131,Z2131⟩,⟨(R u63 Z3037 63),Z7062,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u24 Z359 24),(R (R Z4414 u26 26) u90 90),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1274,(R Z5414 u112 112),Z1274,Z1274⟩,⟨Z2318,Z6579,Z2318,Z2318⟩,⟨(R Z3225 u118 118),(R (R Z7235 u82 82) u116 116),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4917 u76 76) u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1497 u95 95),Z5661,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u113 Z2531 113),Z6747,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3418,(R Z7638 u44 44),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z761 15),Z5071,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1785,(R Z6024 u118 118),Z1785,Z1785⟩,⟨(R u63 Z2811 63),(R (R Z6898 u70 70) u116 116),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3654,(R (R Z7761 u44 44) u118 118),Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z146,Z4128,Z146,Z146⟩,⟨(R u24 Z1080 24),(R Z5303 u112 112),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2164,(R Z6288 u118 118),Z2164,Z2164⟩,⟨(R Z3096 u44 44),Z7124,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4735 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1375,(R (R Z5530 u26 26) u90 90),Z1375,Z1375⟩,⟨Z2351,(R Z6619 u116 116),Z2351,Z2351⟩,⟨(R u127 Z3249 127),(R (R Z7260 u44 44) u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z678,(R Z4944 u76 76),Z678,Z678⟩,⟨Z1535,(R Z5834 u112 112),Z1535,Z1535⟩,⟨(R u49 Z2548 49),Z6818,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3467,Z7666,Z3467,Z3467⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5113 u26 26) u90 90),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1885,(R Z6080 u70 70),Z1885,Z1885⟩,⟨(R u24 Z2877 24),(R Z6937 u70 70),(R u24 Z2877 24),(R u24 Z2877 24)⟩,⟨Z3719,(R Z7796 u118 118),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3767,(R (R Z7849 u116 116) u118 118),(R u65 Z20 65)⟩,⟨(R u24 Z971 24),(R Z5188 u112 112),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R u104 Z2006 104),Z6147,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2961,(R Z7005 u70 70),Z2961,Z2961⟩⟩,⟨⟨(R u1 Z213 1),Z4282,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u87 Z1167 87),Z5344,(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z2185,Z6456,Z2185,Z2185⟩,⟨(R u127 Z3151 127),(R (R Z7165 u44 44) u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z507 u76 76),Z4793,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R Z1420 u26 26),(R (R Z5574 u26 26) u90 90),(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨(R u102 Z2394 102),(R Z6695 u118 118),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3274 63),(R (R Z7292 u82 82) u118 118),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R Z719 u70 70),(R Z4984 u76 76),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R (R Z1653 u88 88) u95 95),(R Z5870 u112 112),(R (R Z1653 u88 88) u95 95),(R (R Z1653 u88 88) u95 95)⟩,⟨(R u36 Z2657 36),(R Z6845 u116 116),(R u36 Z2657 36),(R u36 Z2657 36)⟩,⟨Z3550,(R Z7702 u116 116),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3847,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 Z987 24),(R (R Z5223 u26 26) u90 90),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2105,(R Z6196 u82 82),Z2105,Z2105⟩,⟨Z3008,(R Z7041 u82 82),Z3008,Z3008⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4389 u26 26) u90 90),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u24 Z1201 24),(R Z5393 u112 112),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2238,(R Z6551 u44 44),Z2238,Z2238⟩,⟨Z3198,(R Z7191 u82 82),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z557 79),Z4836,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1471,Z5600,Z1471,Z1471⟩,⟨(R u49 Z2510 49),(R Z6727 u70 70),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3326,(R Z7450 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5043 u76 76) u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1737 u38 38),Z5991,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2745 113),(R Z6879 u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3616,(R Z7736 u44 44),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3880,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u87 Z1053 87),Z5256,(R u87 Z1053 87),(R u87 Z1053 87)⟩,⟨Z2136,(R Z6232 u82 82),Z2136,Z2136⟩,⟨(R u127 Z3051 127),Z7110,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u104 Z397 104),Z4428,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R Z1286 u90 90),(R (R Z5509 u26 26) u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2328,Z6588,Z2328,Z2328⟩,⟨(R Z3229 u118 118),(R Z7239 u82 82),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u79 Z646 79),(R (R (R Z4923 u26 26) u76 76) u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1503,(R Z5728 u112 112),Z1503,Z1503⟩,⟨(R u113 Z2535 113),(R Z6754 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3434,Z7646,Z3434,Z3434⟩⟩,⟨⟨(R u15 Z765 15),Z5083,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1812 u100 100),(R Z6032 u70 70),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u127 (R u87 Z2841 87) 127),(R (R Z6902 u70 70) u82 82),(R u127 (R u87 Z2841 87) 127),(R u127 (R u87 Z2841 87) 127)⟩,⟨Z3666,(R (R Z7766 u116 116) u118 118),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z4176 u112 112),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R u24 Z1087 24),Z5310,(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2169,Z6312,Z2169,Z2169⟩,⟨Z3107,Z7131,Z3107,Z3107⟩⟩,⟨⟨Z455,(R (R Z4747 u76 76) u112 112),Z455,Z455⟩,⟨(R Z1388 u95 95),(R (R Z5536 u26 26) u90 90),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2358,Z6628,Z2358,Z2358⟩,⟨(R u127 Z3254 127),(R (R Z7267 u44 44) u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z690,(R Z4949 u76 76),Z690,Z690⟩,⟨Z1542,(R Z5843 u112 112),Z1542,Z1542⟩,⟨(R u113 Z2575 113),(R Z6824 u44 44),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3493,Z7677,Z3493,Z3493⟩⟩,⟨⟨Z887,Z5125,Z887,Z887⟩,⟨(R Z1894 u38 38),(R Z6088 u70 70),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2920 49),(R Z6972 u70 70),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3737,(R Z7813 u118 118),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3794,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 Z975 24),(R (R Z5194 u26 26) u90 90),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z2029,Z6156,Z2029,Z2029⟩,⟨Z2977,(R (R Z7022 u44 44) u70 70),Z2977,Z2977⟩⟩,⟨⟨(R u65 Z239 65),Z4296,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R (R u87 Z1177 87) u88 88) u95 95),Z5349,(R (R (R u87 Z1177 87) u88 88) u95 95),(R (R (R u87 Z1177 87) u88 88) u95 95)⟩,⟨Z2189,(R Z6488 u118 118),Z2189,Z2189⟩,⟨(R u127 Z3162 127),(R (R Z7170 u116 116) u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z4813 u26 26) u90 90),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1438,(R (R Z5578 u26 26) u90 90),Z1438,Z1438⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6704 u116 116) u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3295 127),Z7356,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4990 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z1657 u88 88) u95 95),Z5890,(R (R Z1657 u88 88) u95 95),(R (R Z1657 u88 88) u95 95)⟩,⟨Z2665,Z6852,Z2665,Z2665⟩,⟨Z3560,(R Z7718 u44 44),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3860,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1004,(R (R Z5230 u26 26) u90 90),Z1004,Z1004⟩,⟨Z2110,(R Z6204 u82 82),Z2110,Z2110⟩,⟨(R Z3016 u90 90),(R Z7047 u82 82),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4399 u26 26) u90 90),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u24 (R Z1205 u23 23) 24),(R Z5404 u112 112),(R u24 (R Z1205 u23 23) 24),(R u24 (R Z1205 u23 23) 24)⟩,⟨(R (R Z2289 u100 100) u112 112),(R Z6559 u116 116),(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,⟨Z3209,(R (R Z7225 u82 82) u118 118),Z3209,Z3209⟩⟩,⟨⟨Z586,(R Z4885 u112 112),Z586,Z586⟩,⟨Z1480,Z5605,Z1480,Z1480⟩,⟨(R u49 Z2518 49),Z6736,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3373,(R Z7573 u44 44),Z3373,Z3373⟩⟩,⟨⟨(R u79 Z750 79),(R Z5050 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1762 u100 100),Z6000,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2768,(R Z6883 u118 118),Z2768,Z2768⟩,⟨Z3632,(R Z7743 u44 44),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3886,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u87 Z1064 87),Z5263,(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨Z2144,Z6256,Z2144,Z2144⟩,⟨(R u127 Z3062 127),(R Z7115 u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4672,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1345,(R (R Z5518 u26 26) u90 90),Z1345,Z1345⟩,⟨Z2341,Z6599,Z2341,Z2341⟩,⟨(R u63 Z3237 63),(R (R Z7246 u82 82) u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4932 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1514,(R Z5748 u112 112),Z1514,Z1514⟩,⟨(R u113 Z2540 113),(R (R Z6761 u82 82) u116 116),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3452,(R Z7650 u118 118),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z5102 u26 26) u90 90),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1817,(R Z6056 u70 70),Z1817,Z1817⟩,⟨(R u127 (R u87 Z2850 87) 127),(R (R Z6908 u70 70) u82 82),(R u127 (R u87 Z2850 87) 127),(R u127 (R u87 Z2850 87) 127)⟩,⟨Z3683,(R Z7782 u44 44),Z3683,Z3683⟩⟩⟩,⟨⟨⟨Z173,(R (R Z4197 u26 26) u90 90),Z173,Z173⟩,⟨(R u24 Z1091 24),(R (R Z5328 u26 26) u90 90),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2173,Z6348,Z2173,Z2173⟩,⟨Z3116,Z7136,Z3116,Z3116⟩⟩,⟨⟨Z470,Z4757,Z470,Z470⟩,⟨(R Z1393 u95 95),(R (R Z5540 u26 26) u90 90),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2367,Z6660,Z2367,Z2367⟩,⟨(R u127 Z3260 127),(R Z7279 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z694,(R (R (R Z4967 u26 26) u76 76) u90 90),Z694,Z694⟩,⟨(R Z1549 u90 90),(R Z5848 u112 112),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2596 49),Z6829,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3500,(R Z7681 u44 44),Z3500,Z3500⟩⟩,⟨⟨(R Z938 u23 23),Z5173,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u102 Z1901 102),(R (R Z6096 u70 70) u118 118),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u49 Z2929 49),(R (R Z6979 u70 70) u116 116),(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3746,(R (R Z7834 u44 44) u116 116),Z3746,Z3746⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3759,(R Z7841 u116 116),(R u1 Z7 1)⟩,⟨(R u87 Z950 87),Z5178,(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z6108,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u113 Z2946 113),(R (R Z6989 u70 70) u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R Z4239 u112 112),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1096,(R (R Z5335 u26 26) u90 90),Z1096,Z1096⟩,⟨Z2178,Z6428,Z2178,Z2178⟩,⟨(R Z3122 u116 116),Z7151,(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R Z482 u26 26),(R Z4780 u112 112),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1402,(R (R Z5564 u26 26) u90 90),Z1402,Z1402⟩,⟨Z2380,(R Z6676 u44 44),Z2380,Z2380⟩,⟨(R u63 Z3267 63),(R (R (R Z7284 u44 44) u82 82) u116 116),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z704,(R (R (R Z4974 u26 26) u76 76) u90 90),Z704,Z704⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5859 u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2633 113),Z6835,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3519,(R Z7686 u116 116),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3816,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z980,Z5202,Z980,Z980⟩,⟨Z2083,(R Z6172 u82 82),Z2083,Z2083⟩,⟨(R Z2991 u26 26),(R (R (R Z7029 u44 44) u70 70) u118 118),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z268,(R (R Z4371 u26 26) u90 90),Z268,Z268⟩,⟨(R u24 Z1194 24),Z5361,(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2218,(R Z6527 u118 118),Z2218,Z2218⟩,⟨Z3182,(R Z7178 u82 82),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4821 u26 26) u90 90),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R Z1446 u76 76) u90 90),(R (R (R Z5583 u26 26) u90 90) u112 112),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6714 u70 70) u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3318,Z7387,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z732 15),(R Z5009 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5955 u70 70),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2706 49),(R Z6869 u44 44),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3581,(R (R Z7725 u44 44) u118 118),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3866,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1021 u88 88) u116 116),Z5236,(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2122,(R Z6219 u82 82),Z2122,Z2122⟩,⟨(R u63 Z3024 63),Z7056,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u87 (R u79 Z346 79) 87),(R (R (R Z4408 u26 26) u90 90) u112 112),(R u87 (R u79 Z346 79) 87),(R u87 (R u79 Z346 79) 87)⟩,⟨Z1248,Z5411,Z1248,Z1248⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),Z6568,(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,⟨Z3219,(R Z7232 u82 82),Z3219,Z3219⟩⟩,⟨⟨(R Z591 u44 44),(R Z4908 u76 76),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R Z1494 u95 95),(R Z5643 u112 112),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u113 Z2528 113),Z6744,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3395,(R (R Z7630 u116 116) u118 118),Z3395,Z3395⟩⟩,⟨⟨Z758,Z5062,Z758,Z758⟩,⟨(R u36 Z1773 36),Z6016,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R Z2778 u38 38),(R Z6895 u70 70),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3641,Z7758,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4060 u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 Z1077 24),(R Z5288 u112 112),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2155,(R Z6276 u44 44),Z2155,Z2155⟩,⟨(R Z3092 u44 44),Z7120,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u65 Z440 65),Z4724,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1369,(R (R Z5526 u26 26) u90 90),Z1369,Z1369⟩,⟨Z2347,(R Z6612 u44 44),Z2347,Z2347⟩,⟨(R u63 Z3244 63),(R (R Z7254 u82 82) u116 116),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z671,(R (R (R Z4938 u26 26) u76 76) u90 90),Z671,Z671⟩,⟨Z1529,Z5820,Z1529,Z1529⟩,⟨(R u49 Z2545 49),(R Z6777 u118 118),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3462,(R Z7662 u44 44),Z3462,Z3462⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5110 u26 26) u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R (R u36 Z1843 36) u40 40) u44 44),(R Z6068 u70 70),(R (R (R u36 Z1843 36) u40 40) u44 44),(R (R (R u36 Z1843 36) u40 40) u44 44)⟩,⟨(R u24 Z2866 24),(R (R Z6929 u70 70) u116 116),(R u24 Z2866 24),(R u24 Z2866 24)⟩,⟨Z3703,(R Z7792 u118 118),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3763,(R (R (R Z7846 u44 44) u116 116) u118 118),(R u1 Z15 1)⟩,⟨(R u87 Z961 87),Z5185,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R Z2001 u40 40),Z6136,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2955 113),(R (R Z6998 u70 70) u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4264,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R (R Z1126 u70 70) u88 88) u118 118),(R (R Z5339 u26 26) u90 90),(R (R (R Z1126 u70 70) u88 88) u118 118),(R (R (R Z1126 u70 70) u88 88) u118 118)⟩,⟨Z2182,(R Z6440 u116 116),Z2182,Z2182⟩,⟨(R u63 Z3127 63),Z7162,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z492,Z4786,Z492,Z492⟩,⟨Z1412,(R (R Z5569 u26 26) u90 90),Z1412,Z1412⟩,⟨(R u102 Z2391 102),(R Z6688 u44 44),(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R u63 Z3271 63),(R Z7289 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z713,(R (R (R Z4978 u26 26) u76 76) u90 90),Z713,Z713⟩,⟨Z1629,(R Z5865 u112 112),Z1629,Z1629⟩,⟨(R Z2645 u116 116),Z6842,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3545,(R Z7694 u116 116),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3829,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z984,Z5206,Z984,Z984⟩,⟨Z2095,(R Z6188 u82 82),Z2095,Z2095⟩,⟨Z3002,(R Z7033 u70 70),Z3002,Z3002⟩⟩,⟨⟨(R Z272 u38 38),(R (R Z4378 u26 26) u90 90),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u24 Z1198 24),Z5370,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2225,Z6540,Z2225,Z2225⟩,⟨Z3195,(R (R Z7185 u82 82) u116 116),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4825 u26 26) u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1468,Z5587,Z1468,Z1468⟩,⟨(R Z2478 u40 40),(R Z6721 u70 70),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3323,(R Z7431 u116 116),Z3323,Z3323⟩⟩,⟨⟨(R u15 Z741 15),(R Z5033 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5964 u82 82),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2739 113),(R (R Z6875 u44 44) u116 116),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3595,(R (R Z7730 u116 116) u118 118),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3875,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1048,Z5246,Z1048,Z1048⟩,⟨Z2133,(R (R Z6227 u82 82) u118 118),Z2133,Z2133⟩,⟨(R u127 Z3045 127),Z7067,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u24 Z365 24),(R (R Z4415 u26 26) u90 90),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R Z1282 u90 90),Z5415,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2319,Z6580,Z2319,Z2319⟩,⟨Z3226,(R (R Z7236 u82 82) u118 118),Z3226,Z3226⟩⟩,⟨⟨(R u15 Z622 15),(R Z4919 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1499 u95 95),(R Z5683 u112 112),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u113 Z2532 113),(R Z6748 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3420,(R Z7640 u116 116),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z5074 u26 26) u90 90),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1791,Z6027,Z1791,Z1791⟩,⟨(R u63 Z2814 63),(R (R Z6899 u70 70) u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3656,(R Z7762 u44 44),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),(R (R Z4136 u26 26) u90 90),(R u36 Z150 36),(R u36 Z150 36)⟩,⟨Z1082,Z5305,Z1082,Z1082⟩,⟨Z2165,Z6291,Z2165,Z2165⟩,⟨(R Z3097 u44 44),(R Z7125 u116 116),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4737 u26 26) u76 76) u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1376,(R (R Z5531 u26 26) u90 90),Z1376,Z1376⟩,⟨Z2352,(R Z6620 u116 116),Z2352,Z2352⟩,⟨(R u127 Z3250 127),(R Z7261 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z680,(R Z4945 u76 76),Z680,Z680⟩,⟨Z1536,Z5836,Z1536,Z1536⟩,⟨(R u49 Z2549 49),Z6819,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3488,(R Z7673 u44 44),Z3488,Z3488⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5114 u26 26) u90 90),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1891,(R (R Z6083 u44 44) u70 70),Z1891,Z1891⟩,⟨(R Z2880 u40 40),(R (R Z6941 u44 44) u70 70),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3722,(R Z7808 u44 44),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3771,(R Z7850 u116 116),(R u65 Z21 65)⟩,⟨Z972,(R Z5189 u112 112),Z972,Z972⟩,⟨(R u104 Z2009 104),Z6148,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2965,(R (R Z7006 u70 70) u116 116),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z232 65),Z4284,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1168 87),Z5345,(R u87 Z1168 87),(R u87 Z1168 87)⟩,⟨Z2186,Z6460,Z2186,Z2186⟩,⟨(R u127 Z3152 127),(R Z7166 u44 44),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4796,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1425,(R (R Z5575 u26 26) u90 90),Z1425,Z1425⟩,⟨(R Z2397 u112 112),Z6699,(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨(R u127 Z3291 127),(R Z7338 u44 44),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z721 u70 70),(R (R Z4987 u76 76) u112 112),(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R (R Z1654 u88 88) u95 95),(R Z5871 u112 112),(R (R Z1654 u88 88) u95 95),(R (R Z1654 u88 88) u95 95)⟩,⟨Z2658,(R Z6846 u118 118),Z2658,Z2658⟩,⟨Z3553,Z7708,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3848,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 Z988 24),(R (R Z5224 u26 26) u90 90),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2107,(R Z6199 u82 82),Z2107,Z2107⟩,⟨(R Z3013 u90 90),(R Z7042 u82 82),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4392 u26 26) u90 90),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u24 Z1202 24),(R Z5399 u112 112),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2240,(R Z6552 u44 44),Z2240,Z2240⟩,⟨Z3200,(R (R Z7197 u44 44) u82 82),Z3200,Z3200⟩⟩,⟨⟨(R Z562 u76 76),(R Z4855 u112 112),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1473,Z5601,Z1473,Z1473⟩,⟨(R u49 Z2513 49),(R (R Z6728 u70 70) u116 116),(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨Z3327,(R Z7459 u118 118),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z746 79),(R Z5046 u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 Z1755 102),Z5992,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R Z2750 u118 118),Z6880,(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3618,Z7737,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3881,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1057,Z5260,Z1057,Z1057⟩,⟨Z2141,Z6244,Z2141,Z2141⟩,⟨(R u127 Z3056 127),Z7112,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),Z4544,(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨Z1341,(R (R Z5510 u26 26) u90 90),Z1341,Z1341⟩,⟨Z2331,(R Z6592 u116 116),Z2331,Z2331⟩,⟨(R u63 Z3232 63),(R (R Z7243 u44 44) u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4924 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1504,Z5735,Z1504,Z1504⟩,⟨(R u113 Z2536 113),(R Z6755 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3436,(R Z7647 u44 44),Z3436,Z3436⟩⟩,⟨⟨(R u15 Z766 15),(R Z5084 u112 112),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1813 u100 100),(R (R Z6035 u70 70) u82 82),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u127 Z2846 127),(R (R Z6905 u70 70) u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3668,(R Z7767 u116 116),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4180,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R u24 Z1088 24),Z5311,(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2170,(R Z6332 u44 44),Z2170,Z2170⟩,⟨Z3109,(R Z7132 u44 44),Z3109,Z3109⟩⟩,⟨⟨Z459,(R Z4749 u76 76),Z459,Z459⟩,⟨(R Z1389 u95 95),(R (R Z5537 u26 26) u90 90),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2360,(R Z6655 u44 44),Z2360,Z2360⟩,⟨(R u127 Z3255 127),(R (R Z7269 u82 82) u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z691,(R Z4950 u76 76),Z691,Z691⟩,⟨Z1546,Z5845,Z1546,Z1546⟩,⟨(R (R (R Z2593 u82 82) u116 116) u118 118),Z6825,(R (R (R Z2593 u82 82) u116 116) u118 118),(R (R (R Z2593 u82 82) u116 116) u118 118)⟩,⟨Z3495,(R Z7678 u44 44),Z3495,Z3495⟩⟩,⟨⟨(R Z888 u26 26),(R Z5144 u112 112),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R Z1896 u38 38),(R (R Z6091 u70 70) u116 116),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2921 49),(R Z6974 u70 70),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3741,(R (R Z7815 u116 116) u118 118),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3797,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z976 24),Z5195,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R u104 (R u102 Z2059 102) 104),(R Z6160 u116 116),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨Z2986,(R Z7023 u70 70),Z2986,Z2986⟩⟩,⟨⟨(R Z244 u70 70),(R Z4298 u112 112),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R (R (R u87 Z1179 87) u88 88) u95 95),Z5350,(R (R (R u87 Z1179 87) u88 88) u95 95),(R (R (R u87 Z1179 87) u88 88) u95 95)⟩,⟨(R Z2211 u44 44),Z6492,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u127 Z3164 127),(R Z7171 u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z512,(R (R Z4814 u26 26) u90 90),Z512,Z512⟩,⟨(R (R Z1441 u76 76) u90 90),(R (R Z5579 u26 26) u90 90),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6707 u116 116),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3297 127),(R Z7357 u44 44),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4991 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1659,Z5918,Z1659,Z1659⟩,⟨(R u36 Z2666 36),(R Z6854 u118 118),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3572,(R Z7720 u116 116),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3861,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R (R Z5231 u26 26) u90 90) u112 112),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2112,(R Z6211 u82 82),Z2112,Z2112⟩,⟨(R Z3017 u90 90),(R Z7049 u82 82),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u87 (R u79 Z334 79) 87),(R (R Z4400 u26 26) u90 90),(R u87 (R u79 Z334 79) 87),(R u87 (R u79 Z334 79) 87)⟩,⟨(R u24 (R Z1207 u23 23) 24),Z5406,(R u24 (R Z1207 u23 23) 24),(R u24 (R Z1207 u23 23) 24)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),(R Z6560 u116 116),(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,⟨Z3210,(R Z7227 u82 82),Z3210,Z3210⟩⟩,⟨⟨(R Z587 u44 44),Z4891,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1481,Z5606,Z1481,Z1481⟩,⟨(R u49 Z2524 49),Z6737,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3375,(R Z7575 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5052 u76 76) u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1765,Z6007,Z1765,Z1765⟩,⟨(R Z2774 u38 38),(R (R Z6884 u70 70) u82 82),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3633,(R Z7745 u116 116),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z3993 u26 26) u90 90),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u87 Z1065 87),(R Z5264 u112 112),(R u87 Z1065 87),(R u87 Z1065 87)⟩,⟨Z2145,Z6260,Z2145,Z2145⟩,⟨(R u127 Z3063 127),(R Z7116 u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4694 u112 112),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1351,(R (R Z5519 u26 26) u90 90),Z1351,Z1351⟩,⟨Z2342,Z6600,Z2342,Z2342⟩,⟨(R u63 Z3238 63),(R Z7247 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4933 u76 76) u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1515,Z5750,Z1515,Z1515⟩,⟨Z2541,(R (R Z6762 u82 82) u118 118),Z2541,Z2541⟩,⟨Z3454,Z7651,Z3454,Z3454⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z5103 u26 26) u90 90),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u36 Z1821 36),(R Z6059 u70 70),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u127 (R u87 Z2852 87) 127),(R (R (R Z6912 u44 44) u70 70) u82 82),(R u127 (R u87 Z2852 87) 127),(R u127 (R u87 Z2852 87) 127)⟩,⟨Z3684,(R Z7787 u44 44),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z179,(R (R Z4199 u26 26) u90 90),Z179,Z179⟩,⟨(R u24 Z1092 24),(R (R Z5329 u26 26) u90 90),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2174,Z6404,Z2174,Z2174⟩,⟨(R Z3118 u116 116),(R Z7140 u44 44),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z472,(R Z4764 u112 112),Z472,Z472⟩,⟨Z1394,(R (R Z5541 u26 26) u90 90),Z1394,Z1394⟩,⟨(R Z2369 u38 38),(R Z6664 u116 116),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 (R Z3263 u95 95) 127),(R (R Z7280 u82 82) u116 116),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨Z695,(R (R (R Z4968 u26 26) u76 76) u90 90),Z695,Z695⟩,⟨Z1550,(R Z5849 u112 112),Z1550,Z1550⟩,⟨(R u49 Z2597 49),Z6830,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3501,(R Z7682 u116 116),Z3501,Z3501⟩⟩,⟨⟨(R Z940 u23 23),(R Z5174 u112 112),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u102 Z1906 102),(R Z6099 u70 70),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u49 Z2930 49),(R (R Z6980 u70 70) u118 118),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3747,(R (R Z7835 u44 44) u118 118),Z3747,Z3747⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30560 ok30560)
